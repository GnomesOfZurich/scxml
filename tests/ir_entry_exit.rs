//! Conformance tests for the precomputed domain and entry sets
//! (`ResolvedTransition::exit_entry`), relative to each transition's source.
//! The rule is stated on [`scxml::ExitEntry`]; each test pins one clause of
//! it.

#[path = "common/examples.rs"]
pub mod examples;

use scxml::{Domain, HistoryKind, ResolvedChart, ResolvedTransition, StateId, parse_xml, resolve};

fn chart(body: &str, initial: &str) -> ResolvedChart {
    let xml = format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="{initial}">{body}</scxml>"#
    );
    resolve(&parse_xml(&xml).expect("test document parses")).expect("test document resolves")
}

/// The position of the state `id`.
fn at(c: &ResolvedChart, id: &str) -> StateId {
    let index = c
        .states
        .iter()
        .position(|s| s.id == id)
        .unwrap_or_else(|| panic!("no state {id}"));
    StateId::new(u32::try_from(index).expect("a small chart"))
}

/// The transition `state` takes on `event` (its own or an ancestor's).
fn row<'a>(c: &'a ResolvedChart, state: &str, event: &str) -> &'a ResolvedTransition {
    c.effective_transitions(at(c, state))
        .map(|t| &c.transitions[t.index()])
        .find(|t| t.descriptors.iter().any(|d| d.name() == Some(event)))
        .unwrap_or_else(|| panic!("no row {event} in {state}"))
}

/// The ids of the states at `v`.
fn ids<'a>(c: &'a ResolvedChart, v: &[StateId]) -> Vec<&'a str> {
    v.iter().map(|s| c.states[s.index()].id.as_str()).collect()
}

/// The domain `Domain::State` of the state `id`.
fn domain_of(c: &ResolvedChart, id: &str) -> Domain {
    Domain::State(at(c, id))
}

#[test]
fn entry_exit_external_between_siblings() {
    let c = chart(
        r#"<state id="a"><transition event="go" target="b"/></state><state id="b"/>"#,
        "a",
    );
    let ee = &row(&c, "a", "go").exit_entry;
    assert_eq!(ee.domain, Domain::Root);
    assert_eq!(ids(&c, &ee.entry), ["b"]);
    assert!(ee.history.is_empty());
}

#[test]
fn entry_exit_targetless_exits_and_enters_nothing() {
    let c = chart(r#"<state id="a"><transition event="tick"/></state>"#, "a");
    let ee = &row(&c, "a", "tick").exit_entry;
    assert_eq!(ee.domain, Domain::Targetless);
    assert!(ee.entry.is_empty());
}

#[test]
fn entry_exit_an_unknown_target_is_refused() {
    let xml = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a"><state id="a"><transition event="go" target="nowhere"/></state></scxml>"#;
    assert_eq!(
        resolve(&parse_xml(xml).expect("test document parses")),
        Err(scxml::ScxmlError::UnknownTarget {
            state: "a".into(),
            transition: 0,
            target: "nowhere".into(),
        })
    );
}

#[test]
fn entry_exit_external_self_transition_exits_and_reenters() {
    let c = chart(
        r#"<state id="a"><transition event="again" target="a"/></state>"#,
        "a",
    );
    let ee = &row(&c, "a", "again").exit_entry;
    // The domain is the root, so `a` exits and is entered again.
    assert_eq!(ee.domain, Domain::Root);
    assert_eq!(ids(&c, &ee.entry), ["a"]);
}

#[test]
fn entry_exit_lcca_is_nearest_common_compound_ancestor() {
    let c = chart(
        r#"<state id="top" initial="mid">
             <state id="mid" initial="x">
               <state id="x"><transition event="go" target="y"/></state>
               <state id="y"/>
             </state>
             <state id="other" initial="o1"><state id="o1"/></state>
             <transition event="jump" target="o1"/>
           </state>"#,
        "top",
    );
    // x -> y: both under `mid`, so `mid` is the domain and stays.
    let ee = &row(&c, "x", "go").exit_entry;
    assert_eq!(ee.domain, domain_of(&c, "mid"));
    assert_eq!(ids(&c, &ee.entry), ["y"]);

    // The transition `jump` is defined in `top` and taken by `x` too: it is
    // stored once, with `top` as its source. The target `o1` is below
    // `other`; the domain is the root, so every active state exits, and the
    // entry is document order top, other, o1.
    let inherited = row(&c, "x", "jump");
    assert_eq!(inherited, row(&c, "top", "jump"));
    assert_eq!(inherited.source, at(&c, "top"));
    let own = &row(&c, "top", "jump").exit_entry;
    assert_eq!(own.domain, Domain::Root);
    assert_eq!(ids(&c, &own.entry), ["top", "other", "o1"]);
}

#[test]
fn entry_exit_compound_target_enters_declared_initial_child() {
    let c = chart(
        r#"<state id="a"><transition event="go" target="box"/></state>
           <state id="box" initial="second">
             <state id="first"/>
             <state id="second" initial="deep"><state id="deep"/></state>
           </state>"#,
        "a",
    );
    let ee = &row(&c, "a", "go").exit_entry;
    assert_eq!(ids(&c, &ee.entry), ["box", "second", "deep"]);
}

#[test]
fn entry_exit_internal_to_descendant_keeps_source() {
    let c = chart(
        r#"<state id="p" initial="a">
             <transition event="in" target="b" type="internal"/>
             <transition event="out" target="b"/>
             <state id="a"/><state id="b"/>
           </state>"#,
        "p",
    );
    let internal = &row(&c, "p", "in").exit_entry;
    assert_eq!(internal.domain, domain_of(&c, "p"));
    assert_eq!(ids(&c, &internal.entry), ["b"]);

    // Taken by the active child `a`, it is the one transition of `p`: its
    // sets are relative to `p`, and `a` exits as an active descendant of
    // the domain.
    let from_child = row(&c, "a", "in");
    assert_eq!(from_child, row(&c, "p", "in"));
    assert_eq!(from_child.source, at(&c, "p"));

    // The same transition, external, exits and re-enters the source.
    let external = &row(&c, "p", "out").exit_entry;
    assert_eq!(external.domain, Domain::Root);
    assert_eq!(ids(&c, &external.entry), ["p", "b"]);
}

#[test]
fn entry_exit_internal_to_non_descendant_behaves_as_external() {
    let c = chart(
        r#"<state id="p" initial="a">
             <transition event="go" target="z" type="internal"/>
             <state id="a"/>
           </state>
           <state id="z"/>"#,
        "p",
    );
    let ee = &row(&c, "p", "go").exit_entry;
    assert_eq!(ee.domain, Domain::Root);
    assert_eq!(ids(&c, &ee.entry), ["z"]);
}

#[test]
fn entry_exit_parallel_target_enters_every_region() {
    let c = chart(
        r#"<state id="a"><transition event="go" target="par"/></state>
           <parallel id="par">
             <state id="r1" initial="r1a"><state id="r1a"/><state id="r1b"/></state>
             <state id="r2" initial="r2b"><state id="r2a"/><state id="r2b"/></state>
           </parallel>"#,
        "a",
    );
    let ee = &row(&c, "a", "go").exit_entry;
    assert_eq!(ids(&c, &ee.entry), ["par", "r1", "r1a", "r2", "r2b"]);
}

#[test]
fn entry_exit_target_inside_one_region_enters_the_others_by_default() {
    let c = chart(
        r#"<state id="a"><transition event="go" target="r1b"/></state>
           <parallel id="par">
             <state id="r1" initial="r1a"><state id="r1a"/><state id="r1b"/></state>
             <state id="r2" initial="r2a"><state id="r2a"/><state id="r2b"/></state>
           </parallel>"#,
        "a",
    );
    let ee = &row(&c, "a", "go").exit_entry;
    assert_eq!(ids(&c, &ee.entry), ["par", "r1", "r1b", "r2", "r2a"]);
}

#[test]
fn entry_exit_multiple_targets_in_distinct_regions() {
    let c = chart(
        r#"<state id="a"><transition event="go" target="r2b r1b"/></state>
           <parallel id="par">
             <state id="r1" initial="r1a"><state id="r1a"/><state id="r1b"/></state>
             <state id="r2" initial="r2a"><state id="r2a"/><state id="r2b"/></state>
           </parallel>"#,
        "a",
    );
    let ee = &row(&c, "a", "go").exit_entry;
    assert_eq!(ids(&c, &ee.entry), ["par", "r1", "r1b", "r2", "r2b"]);
}

#[test]
fn entry_exit_leaving_a_region_names_the_domain_above_the_parallel() {
    let c = chart(
        r#"<parallel id="par">
             <state id="r1" initial="r1a"><state id="r1a"><transition event="stop" target="out"/></state></state>
             <state id="r2" initial="r2a"><state id="r2a"/></state>
           </parallel>
           <state id="out"/>"#,
        "par",
    );
    let ee = &row(&c, "r1a", "stop").exit_entry;
    // The domain is the root: `par` is parallel and never a domain, so every
    // active state of both regions exits, found through the domain.
    assert_eq!(ee.domain, Domain::Root);
    assert_eq!(ids(&c, &ee.entry), ["out"]);
}

#[test]
fn entry_exit_history_target_resolves_to_the_history_state() {
    let c = chart(
        r#"<state id="a"><transition event="back" target="hs"/><transition event="deep" target="hd"/></state>
           <state id="box" initial="one">
             <history id="hs" type="shallow"><transition target="one"/></history>
             <history id="hd" type="deep"><transition target="one"/></history>
             <state id="one"/><state id="two"/>
           </state>"#,
        "a",
    );
    let shallow = &row(&c, "a", "back").exit_entry;
    assert_eq!(ids(&c, &shallow.entry), ["box", "hs"]);
    assert_eq!(shallow.history.len(), 1);
    assert_eq!(shallow.history[0].state, at(&c, "hs"));
    assert_eq!(shallow.history[0].kind, HistoryKind::Shallow);

    let deep = &row(&c, "a", "deep").exit_entry;
    assert_eq!(ids(&c, &deep.entry), ["box", "hd"]);
    assert_eq!(deep.history[0].kind, HistoryKind::Deep);
}

#[test]
fn entry_exit_every_example_row_is_consistent() {
    for (name, c) in examples::all_resolved() {
        let mut rows = 0;
        for t in &c.transitions {
            rows += 1;
            let ee = &t.exit_entry;
            assert!(
                ee.entry.windows(2).all(|w| w[0] < w[1]),
                "{name}: entry order"
            );
            if ee.domain == Domain::Targetless {
                assert!(ee.entry.is_empty());
            }
        }
        assert!(rows > 0, "{name}: population is empty");
    }
}

#[test]
fn entry_exit_inherited_rows_hold_no_entry_set() {
    // Every region inherits `go`, whose entry set is `p` and every region:
    // it is stored once, on `p`'s own row, however many regions there are.
    let regions: String = (0..500).map(|i| format!(r#"<state id="r{i}"/>"#)).collect();
    let c = chart(
        &format!(r#"<parallel id="p"><transition event="go" target="p"/>{regions}</parallel>"#),
        "p",
    );
    let own = &row(&c, "p", "go").exit_entry;
    assert_eq!(own.domain, Domain::Root);
    assert_eq!(own.entry.len(), 501);
    assert_eq!(own.entry[0], at(&c, "p"));
    assert_eq!(c.transitions.len(), 1);
    let stored: usize = c.transitions.iter().map(|t| t.exit_entry.entry.len()).sum();
    assert_eq!(stored, 501);
    // Every region takes it as the one transition of `p`.
    let inherited = row(&c, "r7", "go");
    assert_eq!(inherited, row(&c, "p", "go"));
    assert!(c.states[at(&c, "r7").index()].transitions.is_empty());
}

/// The parallel state `par` of the regions `r1` (`r1a` entered by default,
/// `r1b`) and `r2` (`r2a` entered by default, `r2b`).
const PAR: &str = r#"<parallel id="par">
      <state id="r1" initial="r1a"><state id="r1a"/><state id="r1b"/></state>
      <state id="r2" initial="r2a"><state id="r2a"/><state id="r2b"/></state>
    </parallel>"#;

#[test]
fn entry_exit_the_chart_initial_under_a_parallel_state_enters_every_region() {
    let c = chart(PAR, "r2b");
    assert_eq!(c.initial_entry.domain, Domain::Root);
    assert_eq!(
        ids(&c, &c.initial_entry.entry),
        ["par", "r1", "r1a", "r2", "r2b"]
    );
    assert!(c.initial_entry.history.is_empty());
}

#[test]
fn entry_exit_two_initial_targets_in_two_regions_enter_one_child_each() {
    let c = chart(PAR, "r1b r2b");
    assert_eq!(c.initial_entry.domain, Domain::Root);
    assert_eq!(
        ids(&c, &c.initial_entry.entry),
        ["par", "r1", "r1b", "r2", "r2b"]
    );
}

#[test]
fn entry_exit_default_entry_of_compound_and_parallel_states() {
    let c = chart(
        &format!(
            r#"<state id="c" initial="d">
                 <state id="m" initial="d"><state id="d"/><state id="e"/></state>
               </state>
               <state id="k">
                 <history id="kh"/>
                 <state id="k1"/><state id="k2"/>
               </state>
               {PAR}
               <final id="f"/>"#
        ),
        "c",
    );
    let default = |id: &str| c.states[at(&c, id).index()].default_entry.clone();

    // A compound state with a declared initial two levels down: its domain
    // is the state, which its entry does not hold.
    let of_c = default("c").expect("a compound state has a default entry");
    assert_eq!(of_c.domain, domain_of(&c, "c"));
    assert_eq!(ids(&c, &of_c.entry), ["m", "d"]);
    assert!(of_c.history.is_empty());
    let of_m = default("m").expect("a compound state has a default entry");
    assert_eq!(of_m.domain, domain_of(&c, "m"));
    assert_eq!(ids(&c, &of_m.entry), ["d"]);

    // Without an initial, the first child that is not a history state.
    let of_k = default("k").expect("a compound state has a default entry");
    assert_eq!(of_k.domain, domain_of(&c, "k"));
    assert_eq!(ids(&c, &of_k.entry), ["k1"]);

    // A parallel state enters every region, each by its own default.
    let of_par = default("par").expect("a parallel state has a default entry");
    assert_eq!(of_par.domain, domain_of(&c, "par"));
    assert_eq!(ids(&c, &of_par.entry), ["r1", "r1a", "r2", "r2a"]);

    // Every other kind has none.
    for id in ["d", "e", "kh", "k1", "r1a", "f"] {
        assert_eq!(default(id), None, "{id}");
    }
}

#[test]
fn entry_exit_a_history_child_of_a_parallel_state_enters_only_the_parallel_state() {
    // The history state's record, or its default, decides every region, so
    // the static set enters the parallel state and the history state only.
    let c = chart(
        r#"<state id="a"><transition event="go" target="h"/></state>
           <parallel id="par">
             <history id="h" type="deep"/>
             <state id="r1" initial="r1a"><state id="r1a"/><state id="r1b"/></state>
             <state id="r2" initial="r2a"><state id="r2a"/><state id="r2b"/></state>
           </parallel>"#,
        "a",
    );
    let ee = &row(&c, "a", "go").exit_entry;
    assert_eq!(ee.domain, Domain::Root);
    assert_eq!(ids(&c, &ee.entry), ["par", "h"]);
    assert_eq!(ee.history.len(), 1);
    assert_eq!(ee.history[0].state, at(&c, "h"));
    assert_eq!(ee.history[0].kind, HistoryKind::Deep);

    // A history state of a compound region covers that region only: the
    // parallel state enters its other region by default.
    let c = chart(
        r#"<state id="a"><transition event="go" target="h"/></state>
           <parallel id="par">
             <state id="r1" initial="r1a"><history id="h" type="deep"/><state id="r1a"/><state id="r1b"/></state>
             <state id="r2" initial="r2a"><state id="r2a"/><state id="r2b"/></state>
           </parallel>"#,
        "a",
    );
    let ee = &row(&c, "a", "go").exit_entry;
    assert_eq!(ids(&c, &ee.entry), ["par", "r1", "h", "r2", "r2a"]);
    assert_eq!(ee.history.len(), 1);
    assert_eq!(ee.history[0].state, at(&c, "h"));
}

#[test]
fn entry_exit_an_initial_that_names_a_history_child_holds_back_its_parallel_parent() {
    // `c`'s initial names `ph`, the history child of the parallel `q`. Every
    // set that enters `c` by its default enters `q` and `ph` only: `ph`'s
    // record or default decides the regions, and the regions it leaves out
    // are completed once it is substituted, as for `ph` as a target.
    let c = chart(
        r#"<state id="s"><transition event="go" target="c"/></state>
           <state id="p" initial="c">
             <state id="c" initial="ph">
               <parallel id="q">
                 <history id="ph"/>
                 <state id="r1"/>
                 <state id="r2"/>
               </parallel>
             </state>
           </state>"#,
        "p",
    );
    // A transition into `c`, from outside `p`.
    let ee = &row(&c, "s", "go").exit_entry;
    assert_eq!(ee.domain, Domain::Root);
    assert_eq!(ids(&c, &ee.entry), ["p", "c", "q", "ph"]);
    assert_eq!(ee.history.len(), 1);
    assert_eq!(ee.history[0].state, at(&c, "ph"));
    // The chart's initial entry, through `p`'s initial `c`.
    assert_eq!(c.initial_entry.domain, Domain::Root);
    assert_eq!(ids(&c, &c.initial_entry.entry), ["p", "c", "q", "ph"]);
    assert_eq!(c.initial_entry.history.len(), 1);
    // `p`'s default entry enters `c` by its initial, and `c`'s enters `ph`
    // as a target: both hold `q` back.
    let default = |id: &str| {
        c.states[at(&c, id).index()]
            .default_entry
            .clone()
            .expect("a compound state has a default entry")
    };
    assert_eq!(ids(&c, &default("p").entry), ["c", "q", "ph"]);
    assert_eq!(ids(&c, &default("c").entry), ["q", "ph"]);
    assert_eq!(c.check(), Ok(()));
}

#[test]
fn entry_exit_a_transition_into_its_own_history_is_marked() {
    // From inside `C` into `C`'s history: the domain the targets as written
    // give is `C`, and the states the record restores may lie anywhere below
    // it.
    let c = chart(
        r#"<state id="C" initial="m">
             <history id="h" type="deep"/>
             <state id="m" initial="x">
               <state id="x"><transition event="e" target="h"/></state>
               <state id="y"/>
             </state>
           </state>"#,
        "C",
    );
    let ee = &row(&c, "x", "e").exit_entry;
    assert_eq!(
        ee.domain,
        Domain::ThroughHistory {
            upper: Some(at(&c, "C"))
        }
    );
    assert_eq!(ids(&c, &ee.entry), ["h"]);
    assert_eq!(ee.history.len(), 1);

    // An internal transition of `S` into the history of its parent `Q`.
    let c = chart(
        r#"<state id="Q" initial="S">
             <history id="qh"/>
             <state id="S" initial="s1">
               <transition event="i" target="qh" type="internal"/>
               <state id="s1"/>
             </state>
           </state>"#,
        "Q",
    );
    let ee = &row(&c, "S", "i").exit_entry;
    assert_eq!(
        ee.domain,
        Domain::ThroughHistory {
            upper: Some(at(&c, "Q"))
        }
    );

    // From outside the history state's parent the domain is fixed by the
    // targets as written.
    let c = examples::resolved("history_modes");
    let ee = &row(&c, "paused", "resume_shallow").exit_entry;
    assert_eq!(ee.domain, Domain::Root);
}

#[test]
fn entry_exit_a_history_state_beside_a_region_holds_back_every_parallel_state_below_its_parent() {
    // Every record and every default of `h1` enters `r1` and a state below
    // it, so the set holds `a` back, at or below `h1`'s parent `P`, and the
    // engine completes the regions once `h1` is replaced: `r1` takes no
    // default of its own beside the state `h1` restores. The same holds
    // for `X`, a parallel state below `P` above the target `s2`.
    let c = chart(
        r#"<state id="o"><transition event="go" target="h1 r2"/><transition event="far" target="h1 s2"/></state>
           <state id="P">
             <history id="h1" type="deep"><transition target="x2"/></history>
             <parallel id="a">
               <state id="r1" initial="x1"><state id="x1"/><state id="x2"/></state>
               <state id="r2"/>
               <parallel id="X">
                 <state id="s1" initial="t1"><state id="t1"/><state id="t2"/></state>
                 <state id="s2"/>
               </parallel>
             </parallel>
           </state>"#,
        "o",
    );
    let ee = &row(&c, "o", "go").exit_entry;
    assert_eq!(ee.domain, Domain::Root);
    assert_eq!(ids(&c, &ee.entry), ["P", "h1", "a", "r2"]);
    let ee = &row(&c, "o", "far").exit_entry;
    assert_eq!(ids(&c, &ee.entry), ["P", "h1", "a", "X", "s2"]);
    assert_eq!(c.check(), Ok(()));
}
