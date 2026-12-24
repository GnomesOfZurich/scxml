//! Lists that name history states, and history defaults that name one
//! another (W3C SCXML 3.10.2, 3.11 and 3.13).
//!
//! A transition into a history state behaves as if it had taken the
//! history state's record, or its default, as its target, so a list that
//! names a history state is refused when some records the history states
//! can hold make the list, each history state replaced, no legal state
//! specification. Every exit of a state records all of its history children
//! at once, from one configuration, and the records below an inactive state
//! follow its own. A history state from which a cycle of defaults can be
//! reached is refused: replacing it never ends. The exhaustive tests hold
//! the rule to a transcription of the standard's entry procedure over every
//! record state, from outside the parent, from inside it, as its initial
//! list and as the chart's, and to an enumeration of the cycles.

#![cfg(all(feature = "validate", feature = "xml"))]

#[path = "common/oracle.rs"]
pub mod oracle;

use std::collections::BTreeMap;

use oracle::{Holds, Oracle};
use scxml::model::{HistoryKind, State, StateKind, Statechart, Transition};
use scxml::{ScxmlError, parse_xml, resolve, validate, validate_all};

fn wrap(body: &str, initial: &str) -> String {
    format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="{initial}">{body}</scxml>"#
    )
}

/// `validate`, `validate_all`, `resolve` and the untrusted readers refuse
/// `xml` with `expected`, the first error of each.
fn refused_by_every_reader(xml: &str, expected: &ScxmlError) {
    let chart = parse_xml(xml).expect("the chart reads");
    assert_eq!(validate(&chart).err().as_ref(), Some(expected), "validate");
    assert!(validate_all(&chart).contains(expected), "validate_all");
    assert_eq!(resolve(&chart).err().as_ref(), Some(expected), "resolve");
    let limits = scxml::sanitize::InputLimits::default();
    assert_eq!(
        scxml::sanitize::parse_untrusted(xml, &limits)
            .err()
            .as_ref(),
        Some(expected),
        "parse_untrusted"
    );
    #[cfg(feature = "json")]
    {
        let json = serde_json::to_string(&chart).expect("the chart writes");
        assert_eq!(
            scxml::sanitize::parse_json_untrusted(&json, &limits)
                .err()
                .as_ref(),
            Some(expected),
            "parse_json_untrusted"
        );
    }
}

/// `resolve` accepts `xml`, and `validate_all` reports no structural error:
/// at most the liveness lints of a chart written short.
fn admitted(xml: &str) {
    let chart = parse_xml(xml).expect("the chart reads");
    if let Err(e) = resolve(&chart) {
        panic!("resolve refused: {e}\n{xml}");
    }
    for e in validate_all(&chart) {
        assert!(
            matches!(e, ScxmlError::Unreachable(_) | ScxmlError::Deadlock(_)),
            "{e}\n{xml}"
        );
    }
}

/// Two shallow history states of the compound state `P` whose defaults
/// enter `a` and `b`, two of its children, named by one transition: with
/// nothing recorded, the transition entered `P`, `a` and `b`.
#[test]
fn two_history_states_of_a_compound_state_whose_defaults_enter_two_children_are_refused() {
    let xml = wrap(
        r#"<state id="o"><transition event="go" target="h1 h2"/></state>
<state id="P">
  <history id="h1" type="shallow"><transition target="a"/></history>
  <history id="h2" type="shallow"><transition target="b"/></history>
  <state id="a"/>
  <state id="b"/>
</state>"#,
        "o",
    );
    refused_by_every_reader(
        &xml,
        &ScxmlError::IllegalTargetSet {
            state: "o".into(),
            transition: 0,
            first: "h1".into(),
            second: "h2".into(),
        },
    );
    // The same two named by the initial list of `P`, which the chart
    // enters first.
    let xml = wrap(
        r#"<state id="P" initial="h1 h2">
  <history id="h1" type="shallow"><transition target="a"/></history>
  <history id="h2" type="shallow"><transition target="b"/></history>
  <state id="a"/>
  <state id="b"/>
</state>"#,
        "P",
    );
    refused_by_every_reader(
        &xml,
        &ScxmlError::IllegalInitialSet {
            state: Some("P".into()),
            first: "h1".into(),
            second: "h2".into(),
        },
    );
}

/// Two deep history states whose defaults name each other: entering `P`
/// substituted each once and entered no child of it.
#[test]
fn history_defaults_that_name_each_other_are_refused() {
    let xml = wrap(
        r#"<state id="o"><transition event="go" target="P"/></state>
<state id="P" initial="h1">
  <history id="h1" type="deep"><transition target="h2"/></history>
  <history id="h2" type="deep"><transition target="h1"/></history>
  <state id="p1"/>
</state>"#,
        "o",
    );
    refused_by_every_reader(&xml, &ScxmlError::HistoryDefaultCycle("h1".into()));
    let chart = parse_xml(&xml).expect("the chart reads");
    assert!(validate_all(&chart).contains(&ScxmlError::HistoryDefaultCycle("h2".into())));
    // A default that leads into the cycle without being part of it enters
    // nothing either; a default naming itself is a cycle of one.
    let xml = wrap(
        r#"<state id="o"><transition event="go" target="h0"/><transition event="self" target="h4"/></state>
<state id="P" initial="p1">
  <history id="h0"><transition target="h1"/></history>
  <history id="h1"><transition target="h2"/></history>
  <history id="h2"><transition target="h3"/></history>
  <history id="h3"><transition target="h1"/></history>
  <history id="h4"><transition target="h4"/></history>
  <state id="p1"><transition event="back" target="o"/></state>
</state>"#,
        "o",
    );
    let chart = parse_xml(&xml).expect("the chart reads");
    let cycles: Vec<ScxmlError> = validate_all(&chart)
        .into_iter()
        .filter(|e| matches!(e, ScxmlError::HistoryDefaultCycle(_)))
        .collect();
    let expected: Vec<ScxmlError> = ["h0", "h1", "h2", "h3", "h4"]
        .into_iter()
        .map(|h| ScxmlError::HistoryDefaultCycle(h.into()))
        .collect();
    assert_eq!(cycles, expected);
}

/// The neighbours of the refused lists, each of which every run enters into
/// a legal configuration, stay accepted.
#[test]
fn history_states_of_one_parent_that_agree_stay_accepted() {
    let cases = [
        // Shallow history states of a parallel state: each record holds
        // every region, and each default enters regions of its own.
        r#"<state id="o"><transition event="go" target="h1 h2"/></state>
<parallel id="P">
  <history id="h1" type="shallow"><transition target="a"/></history>
  <history id="h2" type="shallow"><transition target="b"/></history>
  <state id="a" initial="a1"><state id="a1"/><state id="a2"/></state>
  <state id="b"/>
</parallel>"#,
        // Deep history states of a parallel state whose defaults enter
        // states of different regions, or the same configuration of one.
        r#"<state id="o"><transition event="go" target="h1 h2"/><transition event="again" target="h1 h3"/></state>
<parallel id="P">
  <history id="h1" type="deep"><transition target="a2"/></history>
  <history id="h2" type="deep"><transition target="b2"/></history>
  <history id="h3" type="deep"><transition target="a2"/></history>
  <state id="a" initial="a1"><state id="a1"/><state id="a2"/></state>
  <state id="b" initial="b1"><state id="b1"/><state id="b2"/></state>
</parallel>"#,
        // A shallow and a deep history state of a parallel state with
        // atomic regions: every record and default holds each region.
        r#"<state id="o"><transition event="go" target="h1 h2"/></state>
<parallel id="P">
  <history id="h1" type="shallow"/>
  <history id="h2" type="deep"><transition target="b"/></history>
  <state id="a"/>
  <state id="b"/>
</parallel>"#,
        // Two history states of a compound state whose defaults enter the
        // same child.
        r#"<state id="o"><transition event="go" target="h1 h2"/></state>
<state id="P">
  <history id="h1" type="shallow"><transition target="a"/></history>
  <history id="h2" type="deep"><transition target="a"/></history>
  <state id="a"/>
  <state id="b"/>
</state>"#,
        // A default that names another history state, which enters `a`.
        r#"<state id="o"><transition event="go" target="h1"/><transition event="both" target="h1 h2"/></state>
<state id="P">
  <history id="h1" type="shallow"><transition target="h2"/></history>
  <history id="h2" type="shallow"><transition target="a"/></history>
  <state id="a"/>
  <state id="b"/>
</state>"#,
    ];
    for body in cases {
        admitted(&wrap(body, "o"));
    }
}

/// A shallow and a deep history state of a compound state whose child `a`
/// is not atomic: the records, or the defaults, stand for `a` and for `a1`
/// below it, which is no legal state specification (W3C SCXML 3.11), even
/// though `a` has one child only.
#[test]
fn a_shallow_and_a_deep_history_state_beside_a_child_that_is_not_atomic_are_refused() {
    let body = |initial: &str| {
        format!(
            r#"<state id="o"><transition event="go" target="h1 h2"/></state>
<state id="P"{initial}>
  <history id="h1" type="shallow"><transition target="a"/></history>
  <history id="h2" type="deep"><transition target="a1"/></history>
  <state id="a"><state id="a1"/></state>
  <state id="b"/>
</state>"#
        )
    };
    refused_by_every_reader(
        &wrap(&body(""), "o"),
        &ScxmlError::IllegalTargetSet {
            state: "o".into(),
            transition: 0,
            first: "h1".into(),
            second: "h2".into(),
        },
    );
    let chart = parse_xml(&wrap(&body(r#" initial="h1 h2""#), "o")).expect("the chart reads");
    assert_eq!(
        validate(&chart),
        Err(ScxmlError::IllegalInitialSet {
            state: Some("P".into()),
            first: "h1".into(),
            second: "h2".into(),
        })
    );
}

/// Defaults that name each other where one also names a state: replacing
/// `h1` by its default replaces `h2` by `h1` again, which never ends, so
/// both are refused as a cycle of defaults.
#[test]
fn a_cycle_of_defaults_that_also_name_a_state_is_refused() {
    let xml = wrap(
        r#"<state id="o"><transition event="go" target="h1"/><transition event="other" target="h2"/></state>
<state id="P">
  <history id="h1" type="shallow"><transition target="h2 a"/></history>
  <history id="h2" type="shallow"><transition target="h1"/></history>
  <state id="a"/>
</state>"#,
        "o",
    );
    refused_by_every_reader(&xml, &ScxmlError::HistoryDefaultCycle("h1".into()));
    let chart = parse_xml(&xml).expect("the chart reads");
    let cycles: Vec<ScxmlError> = validate_all(&chart)
        .into_iter()
        .filter(|e| matches!(e, ScxmlError::HistoryDefaultCycle(_)))
        .collect();
    assert_eq!(
        cycles,
        [
            ScxmlError::HistoryDefaultCycle("h1".into()),
            ScxmlError::HistoryDefaultCycle("h2".into()),
        ]
    );
}

/// More refusals: deep defaults that disagree inside one region of a
/// parallel state; a shallow and a deep history state of a compound state
/// whose child holds a choice, which records disagree on whatever the
/// defaults say; and defaults reached through a history state they name.
#[test]
fn history_states_of_one_parent_that_disagree_are_refused() {
    let set = |first: &str, second: &str| ScxmlError::IllegalTargetSet {
        state: "o".into(),
        transition: 0,
        first: first.into(),
        second: second.into(),
    };
    for (body, expected) in [
        (
            r#"<state id="o"><transition event="go" target="h1 h2"/></state>
<parallel id="P">
  <history id="h1" type="deep"><transition target="a2"/></history>
  <history id="h2" type="deep"><transition target="a"/></history>
  <state id="a" initial="a1"><state id="a1"/><state id="a2"/></state>
  <state id="b"/>
</parallel>"#,
            set("h1", "h2"),
        ),
        (
            r#"<state id="o"><transition event="go" target="h2 h1"/></state>
<state id="P">
  <history id="h1" type="shallow"><transition target="a"/></history>
  <history id="h2" type="deep"><transition target="a1"/></history>
  <state id="a" initial="a1"><state id="a1"/><state id="a2"/></state>
  <state id="b"/>
</state>"#,
            set("h2", "h1"),
        ),
        (
            r#"<state id="o"><transition event="go" target="h1 h3"/></state>
<state id="P">
  <history id="h1" type="shallow"><transition target="h2"/></history>
  <history id="h2" type="shallow"><transition target="a"/></history>
  <history id="h3" type="shallow"><transition target="b"/></history>
  <state id="a"/>
  <state id="b"/>
</state>"#,
            set("h1", "h3"),
        ),
    ] {
        refused_by_every_reader(&wrap(body, "o"), &expected);
    }
}

/// A history state of a parent that a default of the list also reaches does
/// not hide a listed history state above it. `p` was left with `b` active and
/// entered again, so `outer` holds `b`; `inner` holds nothing, and its default
/// enters `a` through `q`: `p` would get two children. The parent of `middle`,
/// which only the default of `outer` names, lies between the two.
#[test]
fn a_parent_that_only_a_default_names_does_not_hide_the_one_above_it() {
    let chart = |default: &str| {
        wrap(
            &format!(
                r#"<state id="p" initial="b">
  <transition event="go" target="inner outer" type="internal"/>
  <transition event="out" target="z"/>
  <state id="a">
    <history id="middle" type="deep"><transition target="inner"/></history>
    <parallel id="q"><history id="inner" type="deep"/><state id="r"/></parallel>
  </state>
  <history id="outer" type="deep"><transition target="{default}"/></history>
  <state id="b"/>
</state>
<state id="z"><transition event="back" target="p"/></state>"#
            ),
            "p",
        )
    };
    let expected = ScxmlError::IllegalTargetSet {
        state: "p".into(),
        transition: 0,
        first: "inner".into(),
        second: "outer".into(),
    };
    // The default that names `inner` itself reaches no parent in between.
    refused_by_every_reader(&chart("inner"), &expected);
    refused_by_every_reader(&chart("middle"), &expected);
}
// ── The exhaustive comparison with the transcription ───────────────────────────

/// An atomic state with a row back to `o`.
fn leaf(id: &str) -> State {
    let mut s = State::atomic(id);
    s.transitions.push(Transition::new("back", "o"));
    s
}

/// The children of `P` that are not history states, in six shapes: two
/// atomic states; a compound state of two children beside an atomic one; a
/// compound state of one child beside an atomic one; one atomic state; a
/// parallel state, one of whose regions holds a choice, beside an atomic
/// one; and that parallel state with a compound second region `Q` that
/// holds the history state `hq` of `kind`, defaulting to `q2`.
fn shape(n: usize, kind: HistoryKind) -> Vec<State> {
    match n {
        0 => vec![leaf("a"), leaf("b")],
        1 => vec![
            State::compound("a", "a1", vec![leaf("a1"), leaf("a2")]),
            leaf("b"),
        ],
        2 => vec![State::compound("a", "a1", vec![leaf("a1")]), leaf("b")],
        3 => vec![leaf("a")],
        4 => vec![
            State::parallel(
                "a",
                vec![
                    State::compound("r1", "x1", vec![leaf("x1"), leaf("x2")]),
                    leaf("r2"),
                ],
            ),
            leaf("b"),
        ],
        _ => {
            let mut hq = State::history("hq", kind);
            hq.transitions.push(Transition::eventless("q2"));
            vec![
                State::parallel(
                    "a",
                    vec![
                        State::compound("r1", "x1", vec![leaf("x1"), leaf("x2")]),
                        State::compound("Q", "q1", vec![hq, leaf("q1"), leaf("q2")]),
                    ],
                ),
                leaf("b"),
            ]
        }
    }
}

/// The states of `states` and below them that are not history states, in
/// document order, each with whether it is a child of the parent the list
/// starts at and whether it is atomic.
fn below(states: &[State], top: bool, out: &mut Vec<(String, bool, bool)>) {
    for s in states {
        if matches!(s.kind, StateKind::History(_)) {
            continue;
        }
        let atomic = matches!(s.kind, StateKind::Atomic | StateKind::Final);
        out.push((s.id.to_string(), top, atomic));
        below(&s.children, false, out);
    }
}

/// Every legal configuration of the subtree of `state`, the state included:
/// one child of a compound state, every region of a parallel one.
fn configurations(state: &State) -> Vec<Vec<String>> {
    let kids: Vec<&State> = state
        .children
        .iter()
        .filter(|c| !matches!(c.kind, StateKind::History(_)))
        .collect();
    let mut out: Vec<Vec<String>> = Vec::new();
    match state.kind {
        StateKind::Compound => {
            for c in kids {
                for below in configurations(c) {
                    let mut one = vec![state.id.to_string()];
                    one.extend(below);
                    out.push(one);
                }
            }
        }
        StateKind::Parallel => {
            out.push(vec![state.id.to_string()]);
            for c in kids {
                let mut next = Vec::new();
                for done in &out {
                    for below in configurations(c) {
                        let mut one = done.clone();
                        one.extend(below);
                        next.push(one);
                    }
                }
                out = next;
            }
        }
        _ => out.push(vec![state.id.to_string()]),
    }
    out
}

/// The state with the id `id` in `chart`.
fn find<'c>(states: &'c [State], id: &str) -> Option<&'c State> {
    states.iter().find_map(|s| {
        if s.id == id {
            Some(s)
        } else {
            find(&s.children, id)
        }
    })
}

/// The records the history children of `parent` take from the
/// configuration `taken` of its subtree.
fn records_of(parent: &State, taken: &[String], records: &mut BTreeMap<String, Vec<String>>) {
    let atomic = |id: &str| {
        find(std::slice::from_ref(parent), id).is_some_and(|s| {
            s.children
                .iter()
                .all(|c| matches!(c.kind, StateKind::History(_)))
        })
    };
    let child = |id: &str| parent.children.iter().any(|c| c.id == id);
    for h in &parent.children {
        let StateKind::History(kind) = h.kind else {
            continue;
        };
        let record = taken
            .iter()
            .filter(|id| id.as_str() != parent.id.as_str())
            .filter(|id| match kind {
                HistoryKind::Shallow => child(id),
                HistoryKind::Deep => atomic(id),
            })
            .cloned()
            .collect();
        records.insert(h.id.to_string(), record);
    }
}

/// Where a list of the family stands: the row on `go` of `o`, the row on `w`
/// of the state `source` inside `P`, `P`'s initial list, or the chart's.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Place {
    Outside,
    Inside(&'static str),
    Initial,
    Chart,
}

/// The chart of the family: `o`, whose row on `go` names `list` when
/// `place` is [`Place::Outside`]; `P` (parallel when `parallel`), holding
/// `h1` and `h2` of the kinds `kinds` with the defaults `defaults` (none
/// for `None`) and the children of shape `n`, with `hq` of `inner` in shape
/// 5; and the row on `w` of `source`, `P`'s initial list or the chart's,
/// naming `list`.
fn chart(
    parallel: bool,
    n: usize,
    kinds: [HistoryKind; 3],
    defaults: [Option<&str>; 2],
    list: &[&str],
    place: Place,
) -> Statechart {
    let targets: Vec<compact_str::CompactString> = list.iter().map(|&t| t.into()).collect();
    let mut o = State::atomic("o");
    o.transitions.push(Transition::new("go", "P"));
    if place == Place::Outside {
        o.transitions[0].targets = targets.clone();
    }
    let mut children = Vec::new();
    for ((id, kind), default) in ["h1", "h2"].into_iter().zip(kinds).zip(defaults) {
        let mut h = State::history(id, kind);
        if let Some(target) = default {
            h.transitions.push(Transition::eventless(target));
        }
        children.push(h);
    }
    children.extend(shape(n, kinds[2]));
    let mut p = if parallel {
        State::parallel("P", children)
    } else {
        State::compound("P", "a", children)
    };
    if place == Place::Initial {
        p.initial = targets.clone();
    }
    let mut chart = Statechart::new("o", vec![o, p]);
    if place == Place::Chart {
        chart.initial = targets.clone();
    }
    fn walk<'s>(s: &'s mut State, id: &str) -> Option<&'s mut State> {
        if s.id == id {
            return Some(s);
        }
        s.children.iter_mut().find_map(|c| walk(c, id))
    }
    if let Place::Inside(source) = place
        && let Some(s) = walk(&mut chart.states[1], source)
    {
        let mut w = Transition::new("w", "P");
        w.targets = targets;
        s.transitions.insert(0, w);
    }
    chart
}

/// What the gate answers for the list of `place` in `chart`: refused as an
/// illegal list, admitted, or refused for another rule or another list
/// (`None`).
fn verdict(chart: &Statechart, place: Place) -> Option<bool> {
    match resolve(chart) {
        Ok(_) => Some(false),
        Err(ScxmlError::IllegalTargetSet { state, .. }) => match place {
            Place::Outside if state == "o" => Some(true),
            Place::Inside(source) if state == source => Some(true),
            _ => None,
        },
        Err(ScxmlError::IllegalInitialSet { state, .. })
            if (place == Place::Initial && state.as_deref() == Some("P"))
                || (place == Place::Chart && state.is_none()) =>
        {
            Some(true)
        }
        Err(_) => None,
    }
}

/// Whether some record state the history states of `chart` can hold, with
/// a configuration that holds the list's source, makes the list, each
/// history state replaced by the record its microstep leaves or by its
/// default, no legal state specification (W3C SCXML 3.10.2 and 3.11). The
/// records are those of the tree: `P` holds none or those of one
/// configuration of its subtree, `Q` too, and while `P` is inactive `Q`
/// holds none when `P` holds none and the part of `P`'s configuration below
/// it when that holds `Q`. A row is taken by the transcription's microstep
/// from each configuration that holds its source; an initial list is read
/// with the records as they are, `P` being inactive. The chart's initial
/// list is taken only by the first entry, before any record is written.
fn illegal_in_some_record_state(chart: &Statechart, list: &[&str], place: Place) -> bool {
    let text = Oracle::new(chart);
    if place == Place::Chart {
        return !text.is_legal_specification_under(list, &BTreeMap::new());
    }
    let p = &chart.states[1];
    let q = find(&p.children, "Q");
    let mut outer: Vec<Option<Vec<String>>> = vec![None];
    outer.extend(configurations(p).into_iter().map(Some));
    let mut inner: Vec<Option<Vec<String>>> = vec![None];
    if let Some(q) = q {
        inner.extend(configurations(q).into_iter().map(Some));
    }
    let actives: Vec<Vec<String>> = match place {
        Place::Outside | Place::Initial | Place::Chart => vec![vec!["o".to_owned()]],
        Place::Inside(source) => configurations(p)
            .into_iter()
            .filter(|c| c.iter().any(|s| s == source))
            .collect(),
    };
    for active in &actives {
        for cp in &outer {
            for cq in &inner {
                let p_active = active.iter().any(|s| s == "P");
                let q_active = active.iter().any(|s| s == "Q");
                if !p_active && let Some(q) = q {
                    // Below the inactive `P`, `Q`'s record follows `P`'s.
                    let follows = match cp {
                        None => cq.is_none(),
                        Some(c) if c.iter().any(|s| s == "Q") => {
                            let part: Vec<String> = c
                                .iter()
                                .filter(|s| find(std::slice::from_ref(q), s).is_some())
                                .cloned()
                                .collect();
                            cq.as_ref() == Some(&part)
                        }
                        Some(_) => true,
                    };
                    if !follows {
                        continue;
                    }
                }
                let _ = q_active;
                let mut records = BTreeMap::new();
                if let Some(c) = cp {
                    records_of(p, c, &mut records);
                }
                if let (Some(q), Some(c)) = (q, cq) {
                    records_of(q, c, &mut records);
                }
                let after = match place {
                    Place::Initial | Place::Chart => records,
                    Place::Outside => text.step(active, &records, "go", &Holds).history,
                    Place::Inside(_) => text.step(active, &records, "w", &Holds).history,
                };
                if !text.is_legal_specification_under(list, &after) {
                    return true;
                }
            }
        }
    }
    false
}

/// Whether the rule is exact for the list of `place` in `chart`: an initial
/// list (`P`'s or the chart's), a row from outside every history parent of the list that forces
/// none of them active, or a row from inside a compound `P` that keeps it
/// and names no history state of a parent the source lies in or forces.
fn exact_for(parallel: bool, n: usize, list: &[&str], place: Place) -> bool {
    match place {
        Place::Initial | Place::Chart | Place::Outside => true,
        Place::Inside(source) => {
            let inner = list.contains(&"hq");
            // `Q` holds `q1` and `q2`; a source in `r1` forces `Q` active.
            let forces_q = inner && n == 5 && source.starts_with('x');
            !parallel && !forces_q && !(inner && source.starts_with('q'))
        }
    }
}

/// For every chart of the family (a compound or a parallel `P`, six shapes
/// of children, every kind of each history state, the defaults each kind may
/// write, and a default that names another history state), every list of
/// two that names a history state, taken from outside `P`, from inside it,
/// as `P`'s initial list and as the chart's: `resolve` refuses the list only when some
/// record state makes it, with each history state replaced, no legal state
/// specification, and refuses every such list that is an initial list or a
/// row that pins no parent and forces none active. Its answer does not
/// depend on the order the list is written in.
#[test]
fn history_lists_are_refused_exactly_when_some_record_state_makes_the_substituted_list_illegal() {
    let kinds = [HistoryKind::Shallow, HistoryKind::Deep];
    let (mut refused, mut admitted, mut left) = (0, 0, 0);
    let mut exact_refused = 0;
    for parallel in [false, true] {
        for n in 0..6 {
            let mut states = Vec::new();
            below(&shape(n, HistoryKind::Shallow), true, &mut states);
            let leaves: Vec<&str> = states
                .iter()
                .filter(|(_, _, atomic)| *atomic)
                .map(|(id, _, _)| id.as_str())
                .collect();
            let options = |kind: HistoryKind| -> Vec<Option<String>> {
                let mut out = vec![None, Some("a".to_owned())];
                if kind == HistoryKind::Deep
                    && let Some(deep) = states.iter().rev().find(|(_, top, _)| !top)
                {
                    out.push(Some(deep.0.clone()));
                }
                out
            };
            for k1 in kinds {
                for k2 in kinds {
                    let inner_kinds: &[HistoryKind] = if n == 5 { &kinds } else { &kinds[..1] };
                    for &k3 in inner_kinds {
                        let mut first = options(k1);
                        first.push(Some("h2".to_owned()));
                        if k1 == HistoryKind::Deep && n == 5 {
                            first.push(Some("hq".to_owned()));
                        }
                        for to1 in &first {
                            for to2 in &options(k2) {
                                let defaults = [to1.as_deref(), to2.as_deref()];
                                let mut lists: Vec<Vec<&str>> =
                                    vec![vec!["h1", "h2"], vec!["h2", "h1"]];
                                for w in states.iter().map(|(id, _, _)| id.as_str()).take(4) {
                                    lists.push(vec!["h1", w]);
                                }
                                if n == 5 {
                                    lists.push(vec!["h1", "hq"]);
                                    lists.push(vec!["hq", "h1"]);
                                }
                                let mut places = vec![Place::Outside];
                                let source = *leaves.last().expect("a leaf");
                                let inside: &'static str = match source {
                                    "b" => "b",
                                    "a" => "a",
                                    "a1" => "a1",
                                    "a2" => "a2",
                                    "x2" => "x2",
                                    "q2" => "q2",
                                    _ => "x1",
                                };
                                places.push(Place::Inside(inside));
                                if n >= 4 {
                                    places.push(Place::Inside("x1"));
                                }
                                if !parallel {
                                    places.push(Place::Initial);
                                }
                                places.push(Place::Chart);
                                for list in &lists {
                                    for &place in &places {
                                        let c =
                                            chart(parallel, n, [k1, k2, k3], defaults, list, place);
                                        let Some(gate) = verdict(&c, place) else {
                                            continue;
                                        };
                                        let illegal = illegal_in_some_record_state(&c, list, place);
                                        let what = format!(
                                            "parallel {parallel}, shape {n}, kinds {k1:?} {k2:?} {k3:?}, \
                                             defaults {defaults:?}, list {list:?}, {place:?}"
                                        );
                                        assert!(!gate || illegal, "refused, yet legal: {what}");
                                        if exact_for(parallel, n, list, place) {
                                            assert_eq!(gate, illegal, "{what}");
                                            exact_refused += usize::from(gate);
                                        }
                                        match (gate, illegal) {
                                            (true, _) => refused += 1,
                                            (false, false) => admitted += 1,
                                            (false, true) => left += 1,
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    eprintln!(
        "{refused} refused ({exact_refused} where exact), {admitted} admitted, {left} left to the run"
    );
    assert!(
        refused >= 200 && admitted >= 200 && exact_refused >= 100,
        "{refused} refused, {admitted} admitted, {exact_refused} refused where exact"
    );
}

/// The two orders of every list of two history states of `P` get one
/// answer.
#[test]
fn the_answer_for_two_history_states_does_not_depend_on_the_written_order() {
    let kinds = [HistoryKind::Shallow, HistoryKind::Deep];
    let mut compared = 0;
    for parallel in [false, true] {
        for n in 0..6 {
            for k1 in kinds {
                for k2 in kinds {
                    for to1 in [None, Some("a"), Some("h2")] {
                        for to2 in [None, Some("a")] {
                            let answers: Vec<Option<bool>> = [["h1", "h2"], ["h2", "h1"]]
                                .iter()
                                .map(|list| {
                                    let c = chart(
                                        parallel,
                                        n,
                                        [k1, k2, HistoryKind::Shallow],
                                        [to1, to2],
                                        list,
                                        Place::Outside,
                                    );
                                    verdict(&c, Place::Outside)
                                })
                                .collect();
                            assert_eq!(
                                answers[0], answers[1],
                                "{parallel} {n} {k1:?} {k2:?} {to1:?} {to2:?}"
                            );
                            compared += 1;
                        }
                    }
                }
            }
        }
    }
    assert!(compared >= 250, "{compared}");
}

/// For every choice of defaults of three history states of one compound
/// state (none, its child `a`, one of the three, or one of them beside
/// `a`), the history states `validate_all` reports as `HistoryDefaultCycle`
/// are those from which a cycle of defaults can be reached: replacing them
/// by their defaults, each history state a default names in turn, never
/// ends, whether or not a default on the way also names `a`.
#[test]
fn a_history_default_is_refused_exactly_when_a_cycle_of_defaults_can_be_reached_from_it() {
    let names = ["h1", "h2", "h3"];
    let options: [&[&str]; 7] = [
        &[],
        &["a"],
        &["h1"],
        &["h2"],
        &["h3"],
        &["h2", "a"],
        &["h3", "a"],
    ];
    let (mut cycles, mut open) = (0, 0);
    for to1 in options {
        for to2 in options {
            for to3 in options {
                let defaults = [to1, to2, to3];
                let mut children: Vec<State> = names
                    .iter()
                    .zip(defaults)
                    .map(|(&id, default)| {
                        let mut h = State::history(id, HistoryKind::Shallow);
                        if let Some((&first, rest)) = default.split_first() {
                            let mut t = Transition::eventless(first);
                            t.targets.extend(rest.iter().map(|&r| r.into()));
                            h.transitions.push(t);
                        }
                        h
                    })
                    .collect();
                children.push(leaf("a"));
                let mut o = State::atomic("o");
                o.transitions.push(Transition::new("go", "P"));
                let c = Statechart::new("o", vec![o, State::compound("P", "a", children)]);
                let reported: Vec<String> = validate_all(&c)
                    .into_iter()
                    .filter_map(|e| match e {
                        ScxmlError::HistoryDefaultCycle(h) => Some(h),
                        _ => None,
                    })
                    .collect();
                // A cycle can be reached from `start` when some path of
                // defaults from it comes back to a history state it passed.
                fn reaches(
                    defaults: &[&[&str]; 3],
                    names: &[&str; 3],
                    at: usize,
                    path: &mut Vec<usize>,
                ) -> bool {
                    if path.contains(&at) {
                        return true;
                    }
                    path.push(at);
                    let found = defaults[at].iter().any(|t| {
                        names
                            .iter()
                            .position(|n| n == t)
                            .is_some_and(|next| reaches(defaults, names, next, path))
                    });
                    path.pop();
                    found
                }
                let expected: Vec<String> = (0..3)
                    .filter(|&start| reaches(&defaults, &names, start, &mut Vec::new()))
                    .map(|i| names[i].to_owned())
                    .collect();
                assert_eq!(reported, expected, "defaults {defaults:?}");
                cycles += usize::from(!expected.is_empty());
                open +=
                    usize::from(!expected.is_empty() && defaults.iter().any(|d| d.contains(&"a")));
            }
        }
    }
    assert!(
        cycles >= 100 && open >= 40,
        "{cycles} charts with a cycle, {open} open"
    );
}
