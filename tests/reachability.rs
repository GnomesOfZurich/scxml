//! Reachability and deadlocks as `validate` reports them, against a
//! reference explorer of the standard's entry and exit rules
//! (`reachability/explorer.rs`).
//!
//! The property, on named charts and on generated ones: no state the
//! explorer enters is reported Unreachable, and no state that some move of
//! the explorer exits is reported Deadlock. Both rules over-approximate
//! (see the rustdoc of `validate_liveness`), so they may leave a state the
//! explorer never enters, or never exits, unreported; the sweep prints how
//! many states it never enters.

#![cfg(all(feature = "validate", feature = "xml"))]

#[path = "reachability/explorer.rs"]
mod explorer;

use std::collections::BTreeSet;

use explorer::Chart;
use scxml::{ScxmlError, Statechart, parse_xml, validate_all};

/// The most pairs of configuration and history record the explorer visits
/// for one chart; a generated chart that needs more is left out.
const EXPLORE_LIMIT: usize = 20_000;

fn doc(body: &str, initial: &str) -> String {
    format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="{initial}">{body}</scxml>"#
    )
}

/// The states `validate_all` reports Unreachable, in document order.
fn reported(chart: &Statechart) -> Vec<String> {
    validate_all(chart)
        .into_iter()
        .filter_map(|e| match e {
            ScxmlError::Unreachable(id) => Some(id),
            _ => None,
        })
        .collect()
}

/// The states `validate_all` reports Deadlock, in document order.
fn deadlocked(chart: &Statechart) -> Vec<String> {
    validate_all(chart)
        .into_iter()
        .filter_map(|e| match e {
            ScxmlError::Deadlock(id) => Some(id),
            _ => None,
        })
        .collect()
}

/// The states the explorer never enters, in document order.
fn never_entered(chart: &Chart) -> Option<Vec<String>> {
    let entered = chart.entered(EXPLORE_LIMIT)?;
    Some(
        chart
            .state_ids()
            .into_iter()
            .filter(|id| !entered.contains(id))
            .collect(),
    )
}

/// The property on one chart: `Ok` with the number of never-entered states
/// the rule leaves unreported, or `Err` naming the states reported
/// Unreachable that the explorer enters, or the states reported Deadlock
/// that it exits. `None` when the chart is too large to explore.
fn property(chart: &Statechart) -> Option<Result<usize, String>> {
    let explorer = Chart::new(chart);
    let explored = explorer.explore(EXPLORE_LIMIT)?;
    let exited: Vec<String> = deadlocked(chart)
        .into_iter()
        .filter(|id| explored.exited.contains(id))
        .collect();
    if !exited.is_empty() {
        return Some(Err(format!("reported Deadlock but exited: {exited:?}")));
    }
    let never: Vec<String> = explorer
        .state_ids()
        .into_iter()
        .filter(|id| !explored.entered.contains(id))
        .collect();
    let rule = reported(chart);
    let never_set: BTreeSet<&String> = never.iter().collect();
    let entered: Vec<&String> = rule.iter().filter(|id| !never_set.contains(id)).collect();
    if !entered.is_empty() {
        return Some(Err(format!(
            "reported Unreachable but entered: {entered:?} (rule {rule:?}, explorer never enters {never:?})"
        )));
    }
    Some(Ok(never.len() - rule.len()))
}

/// Parse `xml`, check the property, then that `validate_all` reports
/// exactly `unreachable`.
fn check(xml: &str, unreachable: &[&str]) {
    let chart = parse_xml(xml).unwrap();
    match property(&chart) {
        Some(Ok(_)) => {}
        Some(Err(e)) => panic!("{e}"),
        None => panic!("the chart is too large to explore"),
    }
    assert_eq!(reported(&chart), unreachable, "Unreachable reported");
}

/// What the explorer never enters on `xml`, for the tests that pin a state
/// the rule leaves unreported.
fn standard_never_enters(xml: &str) -> Vec<String> {
    let chart = parse_xml(xml).unwrap();
    never_entered(&Chart::new(&chart)).unwrap()
}

// ── Named charts ───────────────────────────────────────────────────────────────

/// The standard never enters a: p is entered only through b, and c to d stays
/// inside r2. The rule takes every reachable compound state to make its default
/// entry, so it leaves it unreported. The test asserts both verdicts.
#[test]
fn transition_inside_one_region_leaves_the_other_default_unreported() {
    let xml = doc(
        r#"<state id="s0"><transition event="go" target="b"/></state>
               <parallel id="p">
                 <state id="r1" initial="a">
                   <state id="a"><transition event="x" target="b"/></state>
                   <state id="b"><transition event="y" target="s0"/></state>
                 </state>
                 <state id="r2" initial="c">
                   <state id="c"><transition event="n" target="d"/></state>
                   <state id="d"><transition event="m" target="s0"/></state>
                 </state>
               </parallel>"#,
        "s0",
    );
    check(&xml, &[]);
    assert_eq!(standard_never_enters(&xml), ["a"]);
}

/// The standard never enters r1a: par is entered only through r1b, and the
/// self-loop stays inside r2. The rule takes every reachable compound state to
/// make its default entry, so it leaves it unreported. The test asserts both
/// verdicts.
#[test]
fn self_loop_in_one_region_leaves_the_other_default_unreported() {
    let xml = doc(
        r#"<state id="x"><transition event="go" target="r1b"/></state>
               <parallel id="par">
                 <state id="r1" initial="r1a">
                   <state id="r1a"><transition event="go" target="done"/></state>
                   <state id="r1b"><transition event="go" target="done"/></state>
                 </state>
                 <state id="r2">
                   <state id="r2a"><transition event="go" target="done"/><transition event="again" target="r2a"/></state>
                 </state>
               </parallel>
               <final id="done"/>"#,
        "x",
    );
    check(&xml, &[]);
    assert_eq!(standard_never_enters(&xml), ["r1a"]);
}

/// The standard never enters a and c: the one transition into p names a state
/// in each region. The rule takes every reachable compound state to make its
/// default entry, so it leaves them unreported. The test asserts both verdicts.
#[test]
fn two_targets_in_two_regions_leave_both_defaults_unreported() {
    let xml = doc(
        r#"<state id="s0"><transition event="go" target="b d"/></state>
               <parallel id="p">
                 <state id="r1" initial="a">
                   <state id="a"><transition event="x" target="s0"/></state>
                   <state id="b"><transition event="y" target="s0"/></state>
                 </state>
                 <state id="r2" initial="c">
                   <state id="c"><transition event="n" target="s0"/></state>
                   <state id="d"><transition event="m" target="s0"/></state>
                 </state>
               </parallel>"#,
        "s0",
    );
    check(&xml, &[]);
    assert_eq!(standard_never_enters(&xml), ["a", "c"]);
}

#[test]
fn parallel_entry_does_not_take_a_history_default() {
    check(
        &doc(
            r#"<parallel id="p">
                 <history id="h" type="deep"><transition target="b"/></history>
                 <state id="r1" initial="a">
                   <state id="a"><transition event="x" target="a"/></state>
                   <state id="b"><transition event="y" target="a"/></state>
                 </state>
                 <state id="r2" initial="c">
                   <state id="c"><transition event="n" target="c"/></state>
                 </state>
               </parallel>"#,
            "p",
        ),
        &["b"],
    );
}

/// The standard never enters a: the only entry into p is h, whose default b
/// lies in r1. The rule takes every reachable compound state to make its
/// default entry and a history state its default, so it leaves it unreported.
/// The test asserts both verdicts.
#[test]
fn history_default_in_one_region_leaves_the_other_default_unreported() {
    let xml = doc(
        r#"<state id="s0"><transition event="go" target="h"/></state>
               <parallel id="p">
                 <history id="h" type="deep"><transition target="b"/></history>
                 <state id="r1" initial="a">
                   <state id="a"><transition event="x" target="s0"/></state>
                   <state id="b"><transition event="y" target="s0"/></state>
                 </state>
                 <state id="r2" initial="c">
                   <state id="c"><transition event="n" target="s0"/></state>
                 </state>
               </parallel>"#,
        "s0",
    );
    check(&xml, &[]);
    assert_eq!(standard_never_enters(&xml), ["a"]);
}

/// The standard never enters m0, x0 and y0: p is entered only through h, whose
/// default names a state in r1 and in r2. The rule takes every reachable
/// compound state to make its default entry, so it leaves them unreported. The
/// test asserts both verdicts.
#[test]
fn history_default_in_two_regions_leaves_their_defaults_unreported() {
    let xml = doc(
        r#"<state id="a"><transition event="e" target="h"/></state>
               <state id="p" initial="m0">
                 <transition event="quit" target="end"/>
                 <history id="h" type="deep"><transition target="x1 y1"/></history>
                 <state id="m0"/>
                 <parallel id="q">
                   <state id="r1" initial="x0"><state id="x0"/><state id="x1"/></state>
                   <state id="r2" initial="y0"><state id="y0"/><state id="y1"/></state>
                   <state id="r3" initial="z0"><state id="z0"/><state id="z1"/></state>
                 </parallel>
               </state>
               <final id="end"/>"#,
        "a",
    );
    check(&xml, &["z1"]);
    assert_eq!(standard_never_enters(&xml), ["m0", "x0", "y0", "z1"]);
}

#[test]
fn shallow_history_restores_a_child_entered_only_as_an_ancestor() {
    let chart = |history: &str| {
        doc(
            &format!(
                r#"<state id="p" initial="b">
                     {history}
                     <state id="b"><transition event="deep" target="x"/></state>
                     <state id="c" initial="d">
                       <state id="d"><transition event="leave" target="out"/></state>
                       <state id="x"><transition event="leave" target="out"/></state>
                     </state>
                   </state>
                   <state id="out"><transition event="back" target="h"/></state>"#
            ),
            "p",
        )
    };
    check(
        &chart(r#"<history id="h" type="shallow"><transition target="b"/></history>"#),
        &[],
    );
    check(&chart(r#"<history id="h" type="shallow"/>"#), &[]);
    // A deep history restores x, never c's default d. The rule takes c,
    // which is reachable, to make its default entry, so it leaves d
    // unreported; the test pins both verdicts.
    let deep = chart(r#"<history id="h" type="deep"><transition target="b"/></history>"#);
    check(&deep, &[]);
    assert_eq!(standard_never_enters(&deep), vec!["d"]);
}

#[test]
fn shallow_history_restores_a_parallel_child() {
    check(
        &doc(
            r#"<state id="p" initial="b">
                 <history id="h" type="shallow"><transition target="b"/></history>
                 <state id="b"><transition event="deep" target="x"/></state>
                 <parallel id="q">
                   <transition event="leave" target="out"/>
                   <state id="r1" initial="d"><state id="d"/><state id="x"/></state>
                   <state id="r2"/>
                 </parallel>
               </state>
               <state id="out"><transition event="back" target="h"/></state>"#,
            "p",
        ),
        &[],
    );
}

#[test]
fn shallow_history_restores_the_default_child_of_a_compound_child() {
    check(
        &doc(
            r#"<state id="x"><transition event="in" target="c2"/><transition event="back" target="h"/></state>
               <state id="C" initial="d">
                 <history id="h" type="shallow"><transition target="d"/></history>
                 <state id="d"><transition event="out" target="x"/></state>
                 <state id="c" initial="c1">
                   <state id="c1"><transition event="out" target="x"/></state>
                   <state id="c2"><transition event="out" target="x"/></state>
                 </state>
               </state>"#,
            "x",
        ),
        &[],
    );
}

/// The restart through `s`'s deep initial enters `p` through `r1`, so `r2`
/// takes its default entry, whether `r1` was entered before or not.
#[test]
fn deep_initial_through_a_parallel_enters_the_other_regions() {
    let chart = |initial: &str, restart_on_a: bool| {
        doc(
            &format!(
                r#"<state id="a"><transition event="resume" target="y"/>{a_restart}</state>
                   <state id="s"{attr}>
                     {element}
                     <transition event="quit" target="end"/>
                     <parallel id="p">
                       <state id="r1" initial="d1">
                         <state id="d1">{d1_restart}</state>
                         <state id="d"/>
                       </state>
                       <state id="r2" initial="d0">
                         <state id="d0"/>
                         <state id="y"/>
                       </state>
                     </parallel>
                   </state>
                   <final id="end"/>"#,
                a_restart = if restart_on_a {
                    r#"<transition event="restart" target="s"/>"#
                } else {
                    ""
                },
                d1_restart = if restart_on_a {
                    ""
                } else {
                    r#"<transition event="restart" target="s"/>"#
                },
                attr = if initial == "attribute" {
                    r#" initial="d""#
                } else {
                    ""
                },
                element = if initial == "element" {
                    r#"<initial><transition target="d"/></initial>"#
                } else {
                    ""
                },
            ),
            "a",
        )
    };
    check(&chart("attribute", false), &[]);
    check(&chart("element", false), &[]);
    check(&chart("attribute", true), &[]);
}

#[test]
fn default_entry_into_a_region_already_entered() {
    check(
        &doc(
            r#"<state id="s0"><transition event="one" target="d"/></state>
               <state id="C" initial="x">
                 <parallel id="P">
                   <state id="R1" initial="a">
                     <state id="a"><transition event="again" target="C"/></state>
                     <state id="x"><transition event="o" target="s0"/></state>
                   </state>
                   <state id="R2" initial="c">
                     <state id="c"><transition event="o" target="s0"/></state>
                     <state id="d"><transition event="o" target="s0"/></state>
                   </state>
                 </parallel>
               </state>"#,
            "s0",
        ),
        &[],
    );
}

#[test]
fn restart_through_a_parallel_initial_from_outside() {
    for z in [
        r#"<state id="A"><transition event="resume" target="y"/></state>
           <state id="Z"><transition event="t1" target="Z2"/></state>
           <state id="Z2"><transition event="restart" target="S"/></state>"#,
        r#"<state id="A"><transition event="resume" target="y"/><transition event="restart" target="S"/></state>"#,
    ] {
        let back = if z.contains("Z2") { "Z" } else { "A" };
        check(
            &doc(
                &format!(
                    r#"{z}
                       <state id="S" initial="d">
                         <parallel id="P">
                           <state id="R1" initial="d1">
                             <state id="d1"><transition event="q" target="{back}"/></state>
                             <state id="d"><transition event="q" target="{back}"/></state>
                           </state>
                           <state id="R2" initial="d0">
                             <state id="d0"><transition event="q" target="{back}"/></state>
                             <state id="y"><transition event="stop" target="{back}"/></state>
                           </state>
                         </parallel>
                       </state>"#
                ),
                "A",
            ),
            &[],
        );
    }
}

#[test]
fn initial_names_a_history_state() {
    check(
        &doc(
            r#"<state id="p" initial="h">
                 <history id="h"><transition target="b"/></history>
                 <state id="a"><transition event="e" target="out"/></state>
                 <state id="b"><transition event="e" target="a"/></state>
               </state>
               <state id="out"><transition event="e" target="p"/></state>"#,
            "p",
        ),
        &[],
    );
}

/// The standard never enters m0 and y0: mid is entered only through its deep
/// history, whose default is y1. The rule takes every reachable compound state
/// to make its default entry, so it leaves them unreported. The test asserts
/// both verdicts.
#[test]
fn deep_initial_names_a_deep_history() {
    let xml = doc(
        r#"<state id="top" initial="h">
                 <transition event="quit" target="end"/>
                 <state id="mid">
                   <history id="h" type="deep"><transition target="y1"/></history>
                   <state id="m0"/>
                   <parallel id="q">
                     <state id="r1" initial="x0"><state id="x0"/><state id="x1"/></state>
                     <state id="r2" initial="y0"><state id="y0"/><state id="y1"/></state>
                   </parallel>
                 </state>
               </state>
               <final id="end"/>"#,
        "top",
    );
    check(&xml, &["x1"]);
    assert_eq!(standard_never_enters(&xml), ["m0", "x1", "y0"]);
}

/// The standard never enters a: p is entered only through h, whose default is
/// b. The rule takes every reachable compound state to make its default entry,
/// so it leaves it unreported. The test asserts both verdicts.
#[test]
fn chart_initial_is_a_history_state() {
    let xml = doc(
        r#"<state id="p" initial="a">
                 <history id="h"><transition target="b"/></history>
                 <state id="a"><transition event="e" target="b"/></state>
                 <state id="b"><transition event="e" target="c"/></state>
                 <state id="c" initial="c1"><transition event="e" target="b"/><state id="c1"/><state id="c2"/></state>
               </state>"#,
        "h",
    );
    check(&xml, &["c2"]);
    assert_eq!(standard_never_enters(&xml), ["a", "c2"]);
}

/// The standard never enters A0, C0 and k1: the only entry names k2, deep under
/// A. The rule takes every reachable compound state to make its default entry,
/// so it leaves them unreported. The test asserts both verdicts.
#[test]
fn nested_parallel_inside_a_compound_inside_a_parallel() {
    let xml = doc(
        r#"<state id="a"><transition event="e" target="k2"/></state>
               <parallel id="P">
                 <transition event="quit" target="end"/>
                 <state id="A" initial="A0">
                   <state id="A0"/>
                   <state id="C" initial="C0">
                     <state id="C0"/>
                     <parallel id="Q">
                       <state id="J" initial="j1"><state id="j1"/><state id="j2"/></state>
                       <state id="K" initial="k1"><state id="k1"/><state id="k2"/></state>
                     </parallel>
                   </state>
                 </state>
                 <state id="B" initial="B0"><state id="B0"/><state id="B1"/></state>
               </parallel>
               <final id="end"/>"#,
        "a",
    );
    check(&xml, &["j2", "B1"]);
    assert_eq!(standard_never_enters(&xml), ["A0", "C0", "j2", "k1", "B1"]);
}

/// The standard never enters c1: c is entered only through the internal
/// transition to c2. The rule takes every reachable compound state to make its
/// default entry, so it leaves it unreported. The test asserts both verdicts.
#[test]
fn internal_transition_leaves_the_default_unreported() {
    let xml = doc(
        r#"<state id="p" initial="a">
                 <transition event="i" type="internal" target="c2"/>
                 <transition event="quit" target="end"/>
                 <state id="a"/>
                 <state id="c" initial="c1"><state id="c1"/><state id="c2"/></state>
               </state>
               <final id="end"/>"#,
        "p",
    );
    check(&xml, &[]);
    assert_eq!(standard_never_enters(&xml), ["c1"]);
}

/// The accepted over-approximation: a history default counts as possible
/// whenever the history state is targeted. Under the standard, every
/// transition that targets `h` here exits `h`'s parent first, so a value is
/// recorded and the default `b` is never taken.
#[test]
fn history_default_counts_as_possible_whenever_targeted() {
    for (xml, never) in [
        (
            doc(
                r#"<state id="c" initial="a">
                     <transition event="again" target="h"/>
                     <history id="h"><transition target="b"/></history>
                     <state id="a"><transition event="t" target="a"/></state>
                     <state id="b"><transition event="t" target="a"/></state>
                   </state>"#,
                "c",
            ),
            "b",
        ),
        (
            doc(
                r#"<state id="A"><transition event="go" target="x"/></state>
                   <state id="P" initial="B">
                     <history id="h" type="shallow"><transition target="B"/></history>
                     <state id="B"><transition event="leave" target="Out"/></state>
                     <state id="C" initial="d">
                       <state id="d"><transition event="leave" target="Out"/></state>
                       <state id="x"><transition event="out" target="Out"/></state>
                     </state>
                   </state>
                   <state id="Out"><transition event="back" target="h"/></state>"#,
                "A",
            ),
            "B",
        ),
    ] {
        check(&xml, &[]);
        let chart = parse_xml(&xml).unwrap();
        assert_eq!(
            never_entered(&Chart::new(&chart)).unwrap(),
            vec![never.to_string()]
        );
    }
}

#[test]
fn initial_element_names_the_default_child() {
    check(
        &doc(
            r#"<state id="x"><transition event="go" target="p"/></state>
               <state id="p">
                 <initial><transition target="b"/></initial>
                 <state id="a"><transition event="x" target="done"/></state>
                 <state id="b"><transition event="y" target="done"/></state>
               </state>
               <final id="done"/>"#,
            "x",
        ),
        &["a"],
    );
}

// ── What the rule reports ──────────────────────────────────────────────────────

#[test]
fn a_child_nothing_targets_and_no_default_names_is_reported() {
    check(
        &doc(
            r#"<state id="p" initial="a">
                 <state id="a"><transition event="go" target="done"/></state>
                 <state id="b"><transition event="go" target="done"/></state>
               </state>
               <final id="done"/>"#,
            "p",
        ),
        &["b"],
    );
}

#[test]
fn everything_under_an_unreachable_child_is_reported() {
    check(
        &doc(
            r#"<state id="p" initial="a">
                 <state id="a"><transition event="go" target="done"/></state>
                 <state id="b" initial="b1">
                   <state id="b1"><transition event="go" target="b2"/></state>
                   <parallel id="b2">
                     <state id="r1"><transition event="go" target="done"/></state>
                     <state id="r2"><transition event="go" target="done"/></state>
                   </parallel>
                 </state>
               </state>
               <final id="done"/>"#,
            "p",
        ),
        &["b", "b1", "b2", "r1", "r2"],
    );
}

#[test]
fn states_only_unreachable_states_target_are_reported() {
    check(
        &doc(
            r#"<state id="x"><transition event="go" target="done"/></state>
               <state id="u1"><transition event="go" target="u2"/></state>
               <state id="u2"><transition event="go" target="u1"/><transition event="on" target="u3"/></state>
               <state id="u3"><transition event="go" target="done"/></state>
               <final id="done"/>"#,
            "x",
        ),
        &["u1", "u2", "u3"],
    );
}

#[test]
fn the_default_of_an_unreachable_history_is_reported() {
    check(
        &doc(
            r#"<state id="x"><transition event="go" target="done"/></state>
               <state id="q" initial="q1">
                 <history id="h" type="deep"><transition target="q2"/></history>
                 <state id="q1"><transition event="go" target="done"/></state>
                 <state id="q2"><transition event="go" target="done"/></state>
               </state>
               <final id="done"/>"#,
            "x",
        ),
        &["q", "q1", "q2"],
    );
}

/// `p` enters its history state `h0`, and no history child of `p` writes a
/// transition. The standard requires one, and the explorer, reading its
/// algorithm as written, enters nothing below `p`. `resolve` gives the chart
/// a meaning: the default of `h0` is the default entry of `p`, which names
/// `h0`, so the first child of `p` that is not a history state, `a`, takes
/// its place. The rule takes that default, so it reports nothing.
#[test]
fn a_history_default_that_writes_no_transition_enters_the_first_plain_child() {
    let p = r#"<state id="p" initial="h0">
                 <history id="h0"/>
                 <history id="h1" type="deep"/>
                 <parallel id="a">
                   <state id="r1"><final id="f1"/></state>
                   <state id="r2"><final id="f2"/></state>
                 </parallel>
               </state>"#;
    let xml = doc(p, "p");
    check(&xml, &[]);
    assert_eq!(standard_never_enters(&xml), ["a", "r1", "f1", "r2", "f2"]);
    // The crate's engine enters `a` and its regions when a transition from
    // `s` enters `p`.
    #[cfg(feature = "interpret")]
    {
        use scxml::interpret::{Env, Event, guards_by_text, initial, step};

        let entered = doc(
            &format!(r#"<state id="s"><transition event="go" target="p"/></state>{p}"#),
            "s",
        );
        let ir = scxml::resolve(&parse_xml(&entered).unwrap()).unwrap();
        let guards = guards_by_text(|_: &str| true, |_: u32| true);
        let env = Env::new(&guards);
        let first = initial(&ir, &env).expect("the chart settles");
        let next = step(&ir, &first.configuration, &Event::new("go"), &env).expect("go settles");
        let mut active: Vec<String> = next
            .configuration
            .active
            .iter()
            .map(|s| s.to_string())
            .collect();
        active.sort();
        assert_eq!(active, ["a", "f1", "f2", "p", "r1", "r2"]);
    }
}

/// The compound state `p`, whose initial names the first of its
/// `histories` history children, none of which writes a transition, beside
/// the parallel state `a` of 2,000 regions, each holding a final state: no
/// transition targets `a`, which only the history defaults enter.
fn history_entered_chart(histories: usize) -> String {
    let mut body = String::from(r#"<state id="p" initial="h0">"#);
    for i in 0..histories {
        body.push_str(&format!(r#"<history id="h{i}"/>"#));
    }
    body.push_str(r#"<parallel id="a">"#);
    for i in 0..2_000 {
        body.push_str(&format!(r#"<state id="r{i}"><final id="f{i}"/></state>"#));
    }
    body.push_str("</parallel></state>");
    doc(&body, "p")
}

#[test]
fn the_untrusted_reader_accepts_a_state_only_a_history_default_enters() {
    use scxml::parse::sanitize::{InputLimits, parse_untrusted};

    for histories in [3, 24, 3_000] {
        let xml = history_entered_chart(histories);
        let chart = parse_untrusted(&xml, &InputLimits::default())
            .unwrap_or_else(|e| panic!("{histories} history children: {e:?}"));
        assert_eq!(
            chart.iter_all_states().count(),
            histories + 4_002,
            "{histories} history children"
        );
        assert_eq!(
            validate_all(&chart),
            Vec::new(),
            "{histories} history children"
        );
    }
}

// ── Charts kept as files ───────────────────────────────────────────────────────

/// A named test on a chart kept under `reachability/charts/`: the rule's
/// verdict, and the standard's where the rule leaves a state unreported.
macro_rules! chart_file {
    ($name:ident, $file:literal, $reported:expr, standard never enters $never:expr) => {
        #[test]
        fn $name() {
            let xml = include_str!(concat!("reachability/charts/", $file));
            check(xml, $reported);
            assert_eq!(standard_never_enters(xml), $never);
        }
    };
    ($name:ident, $file:literal, $reported:expr) => {
        #[test]
        fn $name() {
            check(
                include_str!(concat!("reachability/charts/", $file)),
                $reported,
            );
        }
    };
}

// A transition names a deep history state from inside its parent. The
// pseudocode's history arm walks up to the history's parent, past the
// transition's domain, and would enter the other region of the parallel state
// by default; the explorer enters only below the domain, the subtree the
// transition exits, as computeEntrySet's prose reads ("Ancestors outside of the
// domain of the transition will not have been exited"), and as the
// interpreter does.
chart_file!(
    deep_history_default_from_inside_a_region,
    "deep_history_default_from_inside_a_region.scxml",
    &[]
);
chart_file!(
    deep_history_default_in_a_sibling_region,
    "deep_history_default_in_a_sibling_region.scxml",
    &[]
);
// A recorded deep history widens the transition's domain, which exits and
// re-enters more states than its default would.
chart_file!(
    deep_restore_widens_the_domain,
    "deep_restore_widens_domain.scxml",
    &[]
);
chart_file!(
    deep_restore_of_a_parallel_fills_a_sibling_region,
    "deep_restore_of_parallel_fills_sibling_region.scxml",
    &[]
);
chart_file!(
    shallow_history_with_a_deep_default,
    "shallow_history_with_a_deep_default.scxml",
    &[]
);
chart_file!(
    many_targets_in_many_regions,
    "many_targets_in_many_regions.scxml",
    &[]
);
chart_file!(history_chain, "history_chain.scxml", &[]);
// The rule's over-approximation, each pinned with the standard's verdict:
// a reachable compound state is taken to make its default entry, a
// reachable history state to take its default.
chart_file!(restore_of_a_child_never_recorded, "restore_of_a_child_never_recorded.scxml", &[], standard never enters vec!["c1"]);
chart_file!(chart_initial_names_a_shallow_history, "chart_initial_names_a_shallow_history.scxml", &[], standard never enters vec!["c1"]);
chart_file!(history_targeted_only_before_the_exit, "history_targeted_only_before_the_exit.scxml", &[], standard never enters vec!["c1"]);
chart_file!(exit_from_an_exclusive_sibling, "exit_from_an_exclusive_sibling.scxml", &[], standard never enters vec!["c1"]);
chart_file!(generated_17238, "generated_17238.scxml", &["s6"], standard never enters vec!["s4", "s6"]);
chart_file!(generated_17642, "generated_17642.scxml", &[], standard never enters vec!["s3"]);
chart_file!(generated_42500, "generated_42500.scxml", &["s7"], standard never enters vec!["s1", "s3", "s7"]);
chart_file!(generated_7223, "generated_7223.scxml", &["s0", "s9"], standard never enters vec!["s0", "s7", "s9"]);
chart_file!(generated_inner_2643, "generated_inner_2643.scxml", &["s7"], standard never enters vec!["s7", "s9"]);
// Charts of an earlier version of the generator that broke an earlier
// version of the rule, kept as files since a seed names a chart only for one
// version of the generator. The rule reports exactly what the standard never
// enters on each.
chart_file!(earlier_generator_23, "earlier_generator_23.scxml", &["s1", "s7", "s10"], standard never enters vec!["s1", "s7", "s10"]);
chart_file!(earlier_generator_25, "earlier_generator_25.scxml", &["s3"], standard never enters vec!["s3"]);
chart_file!(earlier_generator_37, "earlier_generator_37.scxml", &["s1", "s5"], standard never enters vec!["s1", "s5"]);
chart_file!(earlier_generator_53, "earlier_generator_53.scxml", &["s4"], standard never enters vec!["s4"]);
chart_file!(earlier_generator_966, "earlier_generator_966.scxml", &["s8", "s9"], standard never enters vec!["s8", "s9"]);
chart_file!(earlier_generator_1172, "earlier_generator_1172.scxml", &["s6"], standard never enters vec!["s6"]);
chart_file!(earlier_generator_1181, "earlier_generator_1181.scxml", &["s5", "s6"], standard never enters vec!["s5", "s6"]);
// A history state with two transitions (the standard allows one): the rule
// takes the targets of both, the explorer the first only.
chart_file!(history_with_two_transitions, "history_with_two_transitions.scxml", &[], standard never enters vec!["a", "d"]);
// A history state without a default (the standard requires one): the rule
// takes its parent's default entry; the explorer, reading the standard's
// algorithm as written, enters nothing.
chart_file!(
    history_without_default,
    "history_without_default.scxml",
    &["b"]
);

// ── Generated charts ───────────────────────────────────────────────────────────

/// A small deterministic generator (xorshift). A seed names one chart only
/// for one version of the generator; a chart worth keeping is kept as a file
/// under `reachability/charts/`.
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn chance(&mut self, percent: u64) -> bool {
        self.next() % 100 < percent
    }
    fn pick(&mut self, from: &[usize]) -> Option<usize> {
        (!from.is_empty()).then(|| from[self.below(from.len())])
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum GenKind {
    State,
    Parallel,
    Final,
    Shallow,
    Deep,
}

struct GenNode {
    kind: GenKind,
    parent: Option<usize>,
    children: Vec<usize>,
    transitions: Vec<(Vec<usize>, bool)>,
    initial: Vec<usize>,
    initial_element: bool,
}

struct Generator {
    rng: Rng,
    nodes: Vec<GenNode>,
    budget: usize,
    histories: usize,
}

impl Generator {
    fn add(&mut self, kind: GenKind, parent: Option<usize>) -> usize {
        let id = self.nodes.len();
        self.nodes.push(GenNode {
            kind,
            parent,
            children: Vec::new(),
            transitions: Vec::new(),
            initial: Vec::new(),
            initial_element: false,
        });
        if let Some(p) = parent {
            self.nodes[p].children.push(id);
        }
        id
    }

    /// A state under `parent`; a region of a parallel state is never final.
    /// Parallel states are favoured below the top, so that deep histories
    /// sit under nested parallel states.
    fn build(&mut self, parent: Option<usize>, depth: usize, region: bool) -> usize {
        let room = self.budget.saturating_sub(self.nodes.len());
        let mut kinds = vec![GenKind::State, GenKind::State];
        if depth < 4 && room >= 3 {
            kinds.extend([GenKind::State, GenKind::Parallel]);
            if depth >= 1 {
                kinds.push(GenKind::Parallel);
            }
        }
        if !region && parent.is_some() {
            kinds.push(GenKind::Final);
        }
        let kind = kinds[self.rng.below(kinds.len())];
        let id = self.add(kind, parent);
        let room = self.budget.saturating_sub(self.nodes.len());
        match kind {
            GenKind::Parallel => {
                let regions = 2 + self.rng.below(2).min(room.saturating_sub(2));
                for _ in 0..regions {
                    self.build(Some(id), depth + 1, true);
                }
                self.maybe_history(id);
            }
            GenKind::State if depth < 4 && room >= 2 && self.rng.chance(50) => {
                let children = 2 + self.rng.below(2).min(room.saturating_sub(2));
                for _ in 0..children {
                    if self.nodes.len() >= self.budget {
                        break;
                    }
                    self.build(Some(id), depth + 1, false);
                }
                self.maybe_history(id);
            }
            _ => {}
        }
        id
    }

    /// Sometimes add a history state under `parent`, when it has a child for
    /// the history's default to name.
    fn maybe_history(&mut self, parent: usize) {
        if self.nodes[parent].children.is_empty() {
            return;
        }
        if self.histories < 3 && self.rng.chance(40) {
            self.histories += 1;
            let kind = if self.rng.chance(50) {
                GenKind::Shallow
            } else {
                GenKind::Deep
            };
            let h = self.add(kind, Some(parent));
            // Put the history state at a random place among its siblings.
            let at = self.rng.below(self.nodes[parent].children.len());
            let siblings = &mut self.nodes[parent].children;
            siblings.pop();
            siblings.insert(at, h);
        }
    }

    fn is_history(&self, i: usize) -> bool {
        matches!(self.nodes[i].kind, GenKind::Shallow | GenKind::Deep)
    }

    fn is_compound(&self, i: usize) -> bool {
        self.nodes[i].kind == GenKind::State
            && self.nodes[i].children.iter().any(|&c| !self.is_history(c))
    }

    fn descendants(&self, i: usize) -> Vec<usize> {
        let mut out = Vec::new();
        let mut stack = self.nodes[i].children.clone();
        while let Some(c) = stack.pop() {
            out.push(c);
            stack.extend(self.nodes[c].children.iter().copied());
        }
        out
    }

    fn ancestors(&self, i: usize) -> Vec<usize> {
        let mut out = Vec::new();
        let mut at = self.nodes[i].parent;
        while let Some(p) = at {
            out.push(p);
            at = self.nodes[p].parent;
        }
        out
    }

    /// Whether `a` and `b` lie in two different children of a parallel
    /// state, so that one transition may target both.
    fn orthogonal(&self, a: usize, b: usize) -> bool {
        let up_a = self.ancestors(a);
        let up_b = self.ancestors(b);
        if a == b || up_a.contains(&b) || up_b.contains(&a) {
            return false;
        }
        match up_a.iter().find(|x| up_b.contains(x)) {
            Some(&lca) => self.nodes[lca].kind == GenKind::Parallel,
            None => false,
        }
    }

    /// Up to `max` targets: the first from `from`, then more from `from`
    /// when each lies in another region than every target so far.
    fn targets(&mut self, from: &[usize], max: usize) -> Vec<usize> {
        let mut out: Vec<usize> = self.pick(from).into_iter().collect();
        for _ in 1..max {
            if let Some(more) = self.pick(from)
                && out.iter().all(|&t| self.orthogonal(t, more))
            {
                out.push(more);
            }
        }
        out
    }

    fn pick(&mut self, from: &[usize]) -> Option<usize> {
        self.rng.pick(from)
    }

    fn finish(&mut self) {
        let all: Vec<usize> = (0..self.nodes.len()).collect();
        let plain: Vec<usize> = all
            .iter()
            .copied()
            .filter(|&i| !self.is_history(i))
            .collect();
        for i in all.clone() {
            if self.is_compound(i) && self.rng.chance(40) {
                let candidates: Vec<usize> = self
                    .descendants(i)
                    .into_iter()
                    .filter(|&d| !self.is_history(d) || self.nodes[d].parent == Some(i))
                    .collect();
                // Sometimes several ids, each in another region of a
                // parallel descendant than the ids before it.
                let max = if self.rng.chance(35) { 3 } else { 1 };
                let picks = self.targets(&candidates, max);
                if !picks.is_empty() {
                    self.nodes[i].initial = picks;
                    self.nodes[i].initial_element = self.rng.chance(30);
                }
            }
            if self.is_history(i) {
                // A history state's default names states inside its parent,
                // often deeper than a child; sometimes it has two
                // transitions (the standard allows one).
                let inside: Vec<usize> = self.nodes[i]
                    .parent
                    .map(|p| self.descendants(p))
                    .unwrap_or_default()
                    .into_iter()
                    .filter(|&d| !self.is_history(d))
                    .collect();
                let transitions = if self.rng.chance(10) { 2 } else { 1 };
                for _ in 0..transitions {
                    let targets = self.targets(&inside, 3);
                    if !targets.is_empty() {
                        self.nodes[i].transitions.push((targets, false));
                    }
                }
                continue;
            }
            if self.nodes[i].kind == GenKind::Final {
                continue;
            }
            // Sparse transitions; a third of them name a history state of an
            // enclosing state when there is one.
            let enclosing: Vec<usize> = self
                .ancestors(i)
                .into_iter()
                .flat_map(|a| self.nodes[a].children.clone())
                .filter(|&h| self.is_history(h))
                .collect();
            let count = self.rng.below(3);
            for _ in 0..count {
                let targets = if !enclosing.is_empty() && self.rng.chance(33) {
                    self.targets(&enclosing, 1)
                } else if self.rng.chance(25) {
                    self.targets(&plain, 3)
                } else {
                    self.targets(&all, 1)
                };
                let internal = self.rng.chance(15);
                self.nodes[i].transitions.push((targets, internal));
            }
        }
    }

    fn xml(&self, initial: usize) -> String {
        let mut out = String::new();
        let tops: Vec<usize> = (0..self.nodes.len())
            .filter(|&i| self.nodes[i].parent.is_none())
            .collect();
        for t in tops {
            self.write(t, &mut out);
        }
        doc(&out, &format!("s{initial}"))
    }

    fn write(&self, i: usize, out: &mut String) {
        let n = &self.nodes[i];
        let (tag, extra) = match n.kind {
            GenKind::State => ("state", String::new()),
            GenKind::Parallel => ("parallel", String::new()),
            GenKind::Final => ("final", String::new()),
            GenKind::Shallow => ("history", String::from(r#" type="shallow""#)),
            GenKind::Deep => ("history", String::from(r#" type="deep""#)),
        };
        let initial: Vec<String> = n.initial.iter().map(|x| format!("s{x}")).collect();
        let initial = initial.join(" ");
        let initial_attr = if initial.is_empty() || n.initial_element {
            String::new()
        } else {
            format!(r#" initial="{initial}""#)
        };
        out.push_str(&format!(r#"<{tag} id="s{i}"{extra}{initial_attr}>"#));
        if !initial.is_empty() && n.initial_element {
            out.push_str(&format!(
                r#"<initial><transition target="{initial}"/></initial>"#
            ));
        }
        for (k, (targets, internal)) in n.transitions.iter().enumerate() {
            let targets: Vec<String> = targets.iter().map(|t| format!("s{t}")).collect();
            let event = if self.is_history(i) {
                String::new()
            } else {
                format!(r#" event="e{i}_{k}""#)
            };
            let kind = if *internal { r#" type="internal""# } else { "" };
            out.push_str(&format!(
                r#"<transition{event}{kind} target="{}"/>"#,
                targets.join(" ")
            ));
        }
        for &c in &n.children {
            self.write(c, out);
        }
        out.push_str(&format!("</{tag}>"));
    }
}

/// The chart a seed names: up to 14 states nested up to five deep, at most
/// three history states (shallow or deep, often under nested parallel
/// states, with defaults that name deeper states or several regions, and
/// sometimes two transitions), compound and parallel states, deep initials
/// (attribute or `<initial>` element, sometimes naming a history state, and
/// sometimes listing up to three ids in as many regions),
/// internal transitions, transitions with up to three targets in as many
/// regions, and transitions that name a history state of an enclosing state.
fn generated(seed: u64) -> String {
    let mut g = Generator {
        rng: Rng::new(seed),
        nodes: Vec::new(),
        budget: 4 + (seed % 11) as usize,
        histories: 0,
    };
    let tops = 1 + g.rng.below(3);
    for _ in 0..tops {
        if g.nodes.len() < g.budget {
            g.build(None, 0, false);
        }
    }
    g.finish();
    let candidates: Vec<usize> = (0..g.nodes.len())
        .filter(|&i| g.nodes[i].kind != GenKind::Final)
        .collect();
    let initial = if g.rng.chance(80) || candidates.is_empty() {
        0
    } else {
        candidates[g.rng.below(candidates.len())]
    };
    g.xml(initial)
}

/// Seeds of the sweep.
const SWEEP: std::ops::Range<u64> = 0..3000;

/// Check the property on each seed's chart: the counts of charts checked,
/// skipped (too large to explore), the never-entered states the rule leaves
/// unreported, and the failures.
fn run_seeds(seeds: impl Iterator<Item = u64>) -> (usize, usize, usize, Vec<String>) {
    let (mut checked, mut skipped, mut unreported, mut failures) = (0, 0, 0, Vec::new());
    for seed in seeds {
        let xml = generated(seed);
        let chart = match parse_xml(&xml) {
            Ok(c) => c,
            Err(e) => {
                failures.push(format!("seed {seed}: does not parse: {e}\n{xml}"));
                continue;
            }
        };
        match property(&chart) {
            None => skipped += 1,
            Some(Ok(n)) => {
                checked += 1;
                unreported += n;
            }
            Some(Err(e)) => {
                checked += 1;
                failures.push(format!("seed {seed}: {e}\n{xml}"));
            }
        }
    }
    (checked, skipped, unreported, failures)
}

#[test]
fn property_holds_on_generated_charts() {
    let (checked, skipped, unreported, failures) = run_seeds(SWEEP);
    eprintln!(
        "generated charts: {checked} checked, {skipped} too large to explore, {} failed; \
         {unreported} never-entered states left unreported",
        failures.len()
    );
    let failed_seeds: Vec<&str> = failures
        .iter()
        .filter_map(|f| f.split(':').next())
        .collect();
    assert!(
        failures.is_empty(),
        "{} charts fail ({failed_seeds:?}); first:\n{}",
        failures.len(),
        failures[0]
    );
    assert!(
        checked >= SWEEP.count() * 9 / 10,
        "only {checked} charts checked"
    );
}

// ── Mutated charts ─────────────────────────────────────────────────────────────

/// The charts whose shapes random generation does not reach: a history
/// state named from inside its parent, with a parallel state between, whose
/// record or default reaches past the transition's domain.
const MUTATION_BASES: &[&str] = &[
    include_str!("reachability/charts/deep_history_default_from_inside_a_region.scxml"),
    include_str!("reachability/charts/deep_history_default_in_a_sibling_region.scxml"),
    include_str!("reachability/charts/deep_restore_widens_domain.scxml"),
    include_str!("reachability/charts/deep_restore_of_parallel_fills_sibling_region.scxml"),
    include_str!("reachability/charts/shallow_history_with_a_deep_default.scxml"),
];

/// Every state of `states` with the path of child indices that leads to it.
fn paths(states: &[scxml::State], prefix: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
    for (i, s) in states.iter().enumerate() {
        prefix.push(i);
        out.push(prefix.clone());
        paths(&s.children, prefix, out);
        prefix.pop();
    }
}

fn at<'c>(chart: &'c mut Statechart, path: &[usize]) -> &'c mut scxml::State {
    let mut state = &mut chart.states[path[0]];
    for &i in &path[1..] {
        state = &mut state.children[i];
    }
    state
}

/// The chart a mutation seed names: one of the bases with one to three
/// edits, each adding a transition (between any two states, a history state
/// included as the target), removing one, or retargeting one. A draw that
/// cannot apply (a history or final state as the source, or no transition
/// to remove or retarget) is drawn again, so every seed's chart differs
/// from its base.
fn mutated(seed: u64) -> Statechart {
    let mut rng = Rng::new(seed);
    let base_text = MUTATION_BASES[(seed % MUTATION_BASES.len() as u64) as usize];
    let base = parse_xml(base_text).unwrap();
    let mut chart = base.clone();
    let mut all = Vec::new();
    paths(&chart.states, &mut Vec::new(), &mut all);
    let ids: Vec<String> = chart.iter_all_states().map(|s| s.id.to_string()).collect();
    let mutations = 1 + rng.below(3);
    let mut applied = 0;
    for _ in 0..10_000 {
        if applied >= mutations && chart != base {
            break;
        }
        let path = all[rng.below(all.len())].clone();
        let target = ids[rng.below(ids.len())].clone();
        let event = format!("m{}", rng.below(1000));
        let op = rng.below(3);
        let state = at(&mut chart, &path);
        if matches!(
            state.kind,
            scxml::StateKind::History(_) | scxml::StateKind::Final
        ) {
            continue;
        }
        match op {
            0 => state
                .transitions
                .push(scxml::Transition::new(event.as_str(), target.as_str())),
            1 if !state.transitions.is_empty() => {
                let k = rng.below(state.transitions.len());
                state.transitions.remove(k);
            }
            2 if !state.transitions.is_empty() => {
                let k = rng.below(state.transitions.len());
                state.transitions[k].targets = vec![target.as_str().into()];
            }
            _ => continue,
        }
        applied += 1;
    }
    assert!(
        chart != base,
        "mutation seed {seed} left its base unchanged"
    );
    chart
}

/// Seeds of the mutation sweep.
const MUTATION_SWEEP: std::ops::Range<u64> = 0..2000;

/// Mutation seeds whose charts broke the property on an earlier version of
/// the rule.
const MUTATION_REGRESSION_SEEDS: &[u64] = &[2, 4, 9, 16, 23, 30, 35, 41, 43, 47];

fn run_mutations(seeds: impl Iterator<Item = u64>) -> (usize, usize, Vec<String>) {
    let (mut checked, mut skipped, mut failures) = (0, 0, Vec::new());
    for seed in seeds {
        match property(&mutated(seed)) {
            None => skipped += 1,
            Some(Ok(_)) => checked += 1,
            Some(Err(e)) => {
                checked += 1;
                failures.push(format!("mutation seed {seed}: {e}"));
            }
        }
    }
    (checked, skipped, failures)
}

#[test]
fn property_holds_on_mutated_charts() {
    let (checked, skipped, failures) = run_mutations(MUTATION_SWEEP);
    let failed: Vec<&str> = failures
        .iter()
        .filter_map(|f| f.split(':').next())
        .collect();
    eprintln!(
        "mutated charts: {checked} checked, {skipped} too large to explore, {} failed {failed:?}",
        failures.len()
    );
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn property_holds_on_mutation_regression_seeds() {
    let (_, skipped, failures) = run_mutations(MUTATION_REGRESSION_SEEDS.iter().copied());
    assert_eq!(skipped, 0);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

// ── Entry below the domain ─────────────────────────────────────────────────────

/// A row of `b` into the deep history state `h` of `P`, from inside the region
/// `R2`, takes `R2` as its domain: it exits `b` and enters `b` again, and the
/// other region keeps its active child. Read as the pseudocode is written, the
/// entry would walk up to `P` and enter `R1`'s default `d` beside `a`, two
/// active children of one region. `P`'s initial enters `a` and `b`, so nothing
/// else enters `d`.
#[test]
fn a_history_row_from_inside_a_region_enters_only_below_its_domain() {
    let xml = doc(
        r#"<state id="P" initial="a b">
               <history id="h" type="deep"><transition target="b"/></history>
               <parallel id="Q">
                 <state id="R1" initial="d"><state id="d"/><state id="a"/></state>
                 <state id="R2"><state id="b"><transition event="again" target="h"/></state></state>
               </parallel>
             </state>"#,
        "P",
    );
    check(&xml, &[]);
    assert_eq!(standard_never_enters(&xml), ["d"]);
}

// ── Deadlocks ──────────────────────────────────────────────────────────────────

/// Parse `xml`, check the property, then that `validate_all` reports
/// exactly `deadlocks` as Deadlock.
fn check_deadlocks(xml: &str, deadlocks: &[&str]) {
    let chart = parse_xml(xml).unwrap();
    match property(&chart) {
        Some(Ok(_)) => {}
        Some(Err(e)) => panic!("{e}"),
        None => panic!("the chart is too large to explore"),
    }
    assert_eq!(deadlocked(&chart), deadlocks, "Deadlock reported");
}

/// What the explorer never exits on `xml` of the states it enters, for the
/// tests that pin a state the rule leaves unreported.
fn standard_never_exits(xml: &str) -> Vec<String> {
    let chart = parse_xml(xml).unwrap();
    let explorer = Chart::new(&chart);
    let explored = explorer.explore(EXPLORE_LIMIT).unwrap();
    explorer
        .state_ids()
        .into_iter()
        .filter(|id| explored.entered.contains(id) && !explored.exited.contains(id))
        .collect()
}

/// `s1` is a region with no transition, which a condition of its sibling
/// region `s0` reads, and the machine leaves through `s0`.
#[test]
fn a_passive_region_read_by_a_condition_of_its_sibling_validates() {
    let xml = doc(
        r#"<parallel id="p">
             <state id="s0">
               <transition cond="In('s1')" target="pass"/>
               <transition target="fail"/>
             </state>
             <state id="s1"/>
           </parallel>
           <final id="pass"/>
           <final id="fail"/>"#,
        "p",
    );
    check_deadlocks(&xml, &[]);
    assert_eq!(validate_all(&parse_xml(&xml).unwrap()), Vec::new());
}

/// The passive region `ps1` is left through its sibling `ps0`. The
/// top-level `s1`, which a condition names, is never entered, so it is
/// reported Unreachable, and, with no transition, Deadlock; the region is
/// not.
#[test]
fn a_passive_region_left_through_its_sibling_is_no_deadlock() {
    let xml = doc(
        r#"<parallel id="p">
             <state id="ps0">
               <transition cond="In('s1')" target="fail"/>
               <transition cond="In('ps1')" target="pass"/>
               <transition target="fail"/>
             </state>
             <state id="ps1"/>
           </parallel>
           <state id="s1"/>
           <final id="pass"/>
           <final id="fail"/>"#,
        "p",
    );
    check_deadlocks(&xml, &["s1"]);
    assert_eq!(
        validate_all(&parse_xml(&xml).unwrap()),
        [
            ScxmlError::Unreachable("s1".into()),
            ScxmlError::Deadlock("s1".into())
        ]
    );
}

/// The region `s01p2`, of a parallel state inside a compound one, holds
/// data and no transition, and the machine leaves through its sibling
/// `s01p1`.
#[test]
fn a_passive_region_that_holds_data_validates() {
    let xml = doc(
        r#"<state id="s0">
             <transition cond="var1==1" target="s1"/>
             <transition target="fail"/>
             <state id="s01">
               <datamodel><data id="var1" expr="1"/></datamodel>
             </state>
           </state>
           <state id="s1" initial="s01p">
             <parallel id="s01p">
               <state id="s01p1">
                 <transition cond="var2==1" target="pass"/>
                 <transition target="fail"/>
               </state>
               <state id="s01p2">
                 <datamodel><data id="var2" expr="1"/></datamodel>
               </state>
             </parallel>
           </state>
           <final id="pass"/>
           <final id="fail"/>"#,
        "s0",
    );
    check_deadlocks(&xml, &[]);
    assert_eq!(validate_all(&parse_xml(&xml).unwrap()), Vec::new());
}

/// Two regions that no transition leaves, under a parallel state with none:
/// nothing exits `a` or `b`, and both are reported.
#[test]
fn regions_that_no_transition_leaves_are_reported() {
    check_deadlocks(
        &doc(
            r#"<parallel id="p">
                 <state id="r1"><state id="a"/></state>
                 <state id="r2"><state id="b"/></state>
               </parallel>"#,
            "p",
        ),
        &["a", "b"],
    );
}

/// The passive `s` lies two parallel states deep; the region `R2` of the
/// outer one leaves it, so neither `s` nor its passive sibling `y` is
/// reported.
#[test]
fn a_region_of_an_outer_parallel_state_leaves_a_nested_passive_region() {
    check_deadlocks(
        &doc(
            r#"<parallel id="P">
                 <parallel id="R1">
                   <state id="X"><state id="s"/></state>
                   <state id="Y"><state id="y"/></state>
                 </parallel>
                 <state id="R2"><state id="z"><transition event="go" target="out"/></state></state>
               </parallel>
               <final id="out"/>"#,
            "P",
        ),
        &[],
    );
}

/// The standard never exits `a`: the transitions of `r2` stay inside `r2`.
/// The rule takes a transition with a target in another region to leave
/// the parallel state, so it leaves `a` unreported. The test asserts both
/// verdicts.
#[test]
fn transitions_inside_another_region_leave_a_passive_region_unreported() {
    let xml = doc(
        r#"<parallel id="p">
             <state id="r1"><state id="a"/></state>
             <state id="r2">
               <state id="b1"><transition event="x" target="b2"/></state>
               <state id="b2"><transition event="y" target="b1"/></state>
             </state>
           </parallel>"#,
        "p",
    );
    check_deadlocks(&xml, &[]);
    assert_eq!(standard_never_exits(&xml), ["p", "r1", "a", "r2"]);
}
