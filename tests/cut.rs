//! `cut`: one state of a chart as a chart of its own, what crosses the cut,
//! and what a finding or a run of the part says of the whole chart; and
//! `narrow`, the smallest part that shows a finding.
//!
//! The properties run over the generated charts, among them charts full of
//! history states, as they are and with a few random faults put in, and over
//! what a nearly valid document reads as. The case count comes from
//! `PROPTEST_CASES` (256 when unset).

#[path = "common/chart_gen.rs"]
pub mod chart_gen;
#[path = "common/history_gen.rs"]
pub mod history_gen;
#[path = "common/near_xml.rs"]
pub mod near_xml;

use std::collections::BTreeMap;

use compact_str::CompactString;
use proptest::prelude::*;
use proptest::sample::Index;
use scxml::compose::compose;
use scxml::cut::{Crossing, CutError, Narrowed, Part, cut, narrow};
use scxml::interpret::{Env, Event, Machine, Phase, StepResult, guards_by_text};
use scxml::model::{Action, ActionKind, SendMessage, TransitionType, ValueOrExpr};
use scxml::model::{DataItem, HistoryKind, State, StateKind, Statechart, Transition};
use scxml::resolve::EventDescriptor;
use scxml::validate::warnings;
use scxml::{
    ResolvedChart, ScxmlError, XmlOptions, diagnose, parse_xml, resolve, validate, validate_all,
};

fn chart(body: &str) -> Statechart {
    parse_xml(&format!(
        "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" version=\"1.0\">{body}</scxml>"
    ))
    .expect("the chart reads")
}

fn crossing(state: &str, transition: Option<usize>, targets: &[&str]) -> Crossing {
    Crossing {
        state: Some(state.into()),
        transition,
        targets: targets.iter().map(|&id| id.into()).collect(),
    }
}

fn state<'c>(chart: &'c Statechart, id: &str) -> &'c State {
    chart.find_state(id).expect("the state is there")
}

// ── What crosses ───────────────────────────────────────────────────────────

/// A chart in which everything the module lists crosses the cut at `s`.
fn crossed() -> Statechart {
    chart(
        r##"<datamodel><data id="top"/></datamodel>
        <state id="start"><transition event="deep" target="s2"/><transition event="go" target="p"/></state>
        <parallel id="p">
          <transition event="stop" target="end"/>
          <state id="s" initial="s1">
            <datamodel><data id="own"/></datamodel>
            <state id="s1">
              <transition event="next" target="s2"/>
              <transition event="out" target="end"/>
              <transition event="both" target="s2 r2"/>
              <transition event="tick.of done.state.r" target="s2"/>
            </state>
            <state id="s2"><transition event="back" target="h"/><transition event="again" target="s"/></state>
            <history id="h"><transition target="s1"/></history>
          </state>
          <state id="r">
            <datamodel><data id="other"/></datamodel>
            <state id="r1">
              <onentry><raise event="tick.of.clock"/><raise event="ticking"/>
                <if cond="c"><send event="next" target="#_internal"/><send event="out"/></if></onentry>
              <transition event="r" target="r2"/>
            </state>
            <state id="r2"/>
          </state>
        </parallel>
        <final id="end"/>"##,
    )
}

#[test]
fn everything_that_crosses_the_cut_is_recorded() {
    let whole = crossed();
    validate(&whole).expect("the whole chart is valid");
    let part = cut(&whole, "s").expect("s is a state");
    assert_eq!(part.state.index(), 2);
    assert_eq!(part.outside.as_deref(), Some("outside"));
    assert_eq!(
        part.leaving,
        [
            crossing("s1", Some(1), &["end"]),
            crossing("s1", Some(2), &["r2"]),
        ]
    );
    assert_eq!(
        part.entering,
        [
            crossing("start", Some(0), &["s2"]),
            crossing("s1", Some(2), &["s2"]),
        ]
    );
    assert_eq!(
        part.surrounding,
        [
            crossing("p", Some(0), &["end"]),
            crossing("r1", Some(0), &["r2"]),
        ]
    );
    assert_eq!(part.raised, ["done.state.r", "next", "tick.of.clock"]);
    assert_eq!(part.data, ["top", "other"]);
}

#[test]
fn the_part_is_the_state_with_its_way_out() {
    let whole = crossed();
    let part = cut(&whole, "s").expect("s is a state");
    assert_eq!(part.chart.initial, ["s"]);
    let tops: Vec<_> = part.chart.states.iter().map(|s| s.id.as_str()).collect();
    assert_eq!(tops, ["s", "outside"]);
    assert_eq!(part.chart.states[1].kind, StateKind::Final);
    let targets: Vec<_> = state(&part.chart, "s1")
        .transitions
        .iter()
        .map(|t| t.targets.join(" "))
        .collect();
    assert_eq!(targets, ["s2", "outside", "outside", "s2"]);
    // The rest is as written, the history state with its default among it.
    for id in ["s2", "h"] {
        assert_eq!(state(&part.chart, id), state(&whole, id));
    }
    assert!(part.chart.datamodel.items.is_empty());
    validate(&part.chart).expect("the part is valid");
}

/// A list that enters the part at its state crosses nothing: the part starts
/// there too.
#[test]
fn a_list_that_names_the_state_itself_does_not_cross() {
    let mut whole = chart(
        r#"<state id="s"><state id="a"><transition event="e" target="a"/></state></state>
           <state id="t"><transition event="e" target="s"/></state>"#,
    );
    whole.initial = vec!["s".into()];
    let part = cut(&whole, "s").expect("s is a state");
    assert_eq!(part.entering, []);
}

/// Only what goes to the internal queue is raised in the chart.
#[test]
fn an_event_sent_elsewhere_is_not_raised_outside() {
    let whole = chart(
        r##"<state id="s"><transition event="here there" target="t"/></state>
           <state id="t"><onentry><send event="here" target="#_internal"/>
             <send event="there" target="#_parent"/></onentry></state>"##,
    );
    let part = cut(&whole, "s").expect("s is a state");
    assert_eq!(part.raised, ["here"]);
}

#[test]
fn a_part_nothing_leaves_has_no_state_added() {
    let part = cut(&crossed(), "r").expect("r is a state");
    assert_eq!(part.outside, None);
    assert_eq!(part.chart.states.len(), 1);
    assert_eq!(part.leaving, []);
}

#[test]
fn the_new_state_has_an_id_nothing_names() {
    let mut whole = crossed();
    whole.states[0].id = "outside".into();
    whole.states[0].transitions[0].targets = vec!["outside2".into()];
    let part = cut(&whole, "s").expect("s is a state");
    assert_eq!(part.outside.as_deref(), Some("outside3"));
}

#[test]
fn a_history_state_and_an_unknown_one_are_refused() {
    let refused = |id: &str| cut(&crossed(), id).expect_err("no part");
    assert_eq!(refused("h"), CutError::History { id: "h".into() });
    assert_eq!(refused("x"), CutError::UnknownState { id: "x".into() });
}

#[test]
fn a_region_of_a_composed_chart_is_cut_out_again() {
    let one = crossed();
    let mut two = crossed();
    two.datamodel.items.clear();
    two.states[1].children[0].datamodel.items.clear();
    two.states[1].children[1].datamodel.items.clear();
    let both = compose("both", &[("one", &one), ("two", &two)]).expect("composes");
    let part = cut(&both, "one").expect("the region is a state");
    assert_eq!(part.chart.states, [both.states[0].children[0].clone()]);
    assert_eq!((part.leaving, part.entering), (vec![], vec![]));
    let alone = resolve(&part.chart).expect("resolves");
    assert_eq!(
        alone.states.len(),
        resolve(&one).expect("resolves").states.len() + 1
    );
}

// ── Narrowing ──────────────────────────────────────────────────────────────

/// The state whose part `narrow` returns for the one finding of `whole` that
/// `is` takes.
fn narrowed(whole: &Statechart, is: impl Fn(&ScxmlError) -> bool) -> String {
    let found = validate_all(whole);
    let finding = found.iter().find(|e| is(e)).expect("the finding is there");
    match narrow(whole, finding) {
        Narrowed::Part(part) => part.chart.states[0].id.to_string(),
        other => format!("{other:?}"),
    }
}

#[test]
fn a_fault_of_one_state_is_narrowed_to_it() {
    let mut whole = crossed();
    whole.states[1].children[0].children[1].transitions[0].delay = Some("soon".into());
    let is = |e: &ScxmlError| matches!(e, ScxmlError::InvalidDelay { .. });
    assert_eq!(narrowed(&whole, is), "s2");
}

#[test]
fn an_unreachable_state_is_narrowed_to_the_state_that_never_enters_it() {
    // `x` is entered by nothing, so the smallest part that shows it, or the
    // state below it, unreachable is that of the state around it.
    let whole = chart(
        r#"<state id="a"><state id="b"><state id="c"><transition event="e" target="c"/></state>
           <state id="x"><state id="y"><transition event="e" target="x"/></state></state></state></state>"#,
    );
    let unreachable =
        |id: &'static str| move |e: &ScxmlError| *e == ScxmlError::Unreachable(id.into());
    assert_eq!(narrowed(&whole, unreachable("x")), "b");
    assert_eq!(narrowed(&whole, unreachable("y")), "b");
}

#[test]
fn a_finding_of_the_context_is_blamed_on_no_part() {
    // A state no other enters, at the top.
    let whole = chart(
        r#"<state id="a"><transition event="e" target="a"/></state>
           <state id="x"><transition event="e" target="a"/></state>"#,
    );
    let is = |e: &ScxmlError| matches!(e, ScxmlError::Unreachable(_));
    assert_eq!(narrowed(&whole, is), "OnlyInContext");

    // One data id declared by two states: neither is at fault alone, and
    // the state around both is the smallest that shows it.
    let mut whole = chart(
        r#"<state id="o"><state id="a"><datamodel><data id="d"/></datamodel><transition event="e" target="b"/></state>
           <state id="b"><transition event="e" target="a"/></state></state>"#,
    );
    let again = whole.states[0].children[0].datamodel.items[0].clone();
    whole.states[0].children[1]
        .datamodel
        .items
        .push(again.clone());
    let is = |e: &ScxmlError| matches!(e, ScxmlError::DuplicateId { .. });
    assert_eq!(narrowed(&whole, is), "o");
    // Declared by the chart and by a state, it is in no part.
    whole.states[0].children[0].datamodel.items.clear();
    whole.datamodel.items.push(again);
    assert_eq!(narrowed(&whole, is), "OnlyInContext");
}

/// `x` is unreachable only because `q`, which targets it, is. The part `p`
/// shows `x` unreachable, but would show it with `q` reachable too.
#[test]
fn a_part_that_shows_a_finding_for_another_reason_is_passed_over() {
    let whole = chart(
        r#"<state id="top"><state id="p"><state id="a"><transition event="e" target="a"/></state>
             <state id="x"><transition event="e" target="a"/></state></state>
           <state id="q"><transition event="e" target="x"/></state></state>"#,
    );
    let finding = ScxmlError::Unreachable("x".into());
    let small = cut(&whole, "p").expect("p is a state");
    assert!(small.shows(&finding));
    assert!(!small.carries_over(&finding));
    assert_eq!(narrowed(&whole, |e| *e == finding), "top");
}

/// The default of `h` names a state outside, an error by itself. In the part
/// it names the new state, which makes the list of `a` illegal there.
#[test]
fn a_list_made_illegal_by_the_cut_does_not_carry_over() {
    let mut whole = chart(
        r#"<state id="s"><state id="a"><transition event="e" target="b h"/></state><state id="b"/>
             <history id="h"><transition target="b"/></history></state>
           <state id="t"><transition event="e" target="s"/></state>"#,
    );
    whole.states[0].children[2].transitions[0].targets = vec!["t".into()];
    let part = cut(&whole, "s").expect("s is a state");
    let found = validate_all(&part.chart);
    let is = |e: &&ScxmlError| matches!(e, ScxmlError::IllegalTargetSet { .. });
    let made = found.iter().find(is).expect("the part has the list");
    assert!(!part.carries_over(made));
}

/// The `initial` of `e` names a state outside, an error by itself, and `h`,
/// which has no default and so stands for `k`. In the part the list names the
/// new state alone.
#[test]
fn a_state_a_dropped_history_stands_for_is_not_unreachable() {
    let inside = vec![
        State::atomic("k"),
        State::history("h", HistoryKind::Deep),
        State::atomic("a"),
    ];
    let mut e = State::compound("e", "s", inside);
    e.initial.push("h".into());
    let whole = Statechart::new("s", vec![State::compound("s", "a", vec![e])]);
    let unreachable = ScxmlError::Unreachable("k".into());
    assert!(!validate_all(&whole).contains(&unreachable));
    let part = cut(&whole, "e").expect("a state");
    assert!(validate_all(&part.chart).contains(&unreachable));
    assert!(!part.carries_over(&unreachable));
}

/// The `initial` of `a` names `h`, a history state outside, an error by
/// itself. A default that names a history state makes `g`, which has no
/// default of its own, stand for `x`. In the part the list names the new
/// state, which is no history state.
#[test]
fn a_state_an_outside_history_makes_another_stand_for_is_not_unreachable() {
    let a = State::compound(
        "a",
        "h",
        vec![
            State::history("g", HistoryKind::Shallow),
            State::atomic("x"),
        ],
    );
    let h = State::history("h", HistoryKind::Shallow);
    let b = State::compound("b", "y", vec![h, State::atomic("y")]);
    let whole = Statechart::new("p", vec![State::parallel("p", vec![a, b])]);
    let unreachable = ScxmlError::Unreachable("x".into());
    assert!(!validate_all(&whole).contains(&unreachable));
    let part = cut(&whole, "a").expect("a state");
    assert!(validate_all(&part.chart).contains(&unreachable));
    assert!(!part.carries_over(&unreachable));
}

#[test]
fn a_transition_around_the_part_undoes_a_deadlock_there() {
    let whole = crossed();
    let part = cut(&whole, "r").expect("r is a state");
    let finding = ScxmlError::Deadlock("r2".into());
    assert_eq!(validate_all(&part.chart), std::slice::from_ref(&finding));
    assert!(!part.carries_over(&finding));
    assert_eq!(narrow(&whole, &finding), Narrowed::NotFound);
}

#[test]
fn a_finding_that_names_no_state_is_the_charts() {
    let mut whole = crossed();
    whole.initial = vec!["nowhere".into()];
    let finding = ScxmlError::InvalidInitial("nowhere".into());
    assert_eq!(narrow(&whole, &finding), Narrowed::NoState);
}

/// Two states with one id, and two with an empty one, are told apart by
/// their place, which the cut changes.
#[test]
fn a_finding_that_names_a_place_is_narrowed_to_the_state_around_it() {
    for id in ["a", ""] {
        let mut whole = chart(
            r#"<state id="x"><transition event="e" target="p"/></state>
               <state id="p"><state id="a"/><state id="b"/></state>"#,
        );
        for child in &mut whole.states[1].children {
            child.id = id.into();
        }
        let is = |e: &ScxmlError| {
            matches!(
                e,
                ScxmlError::DuplicateStateId { .. } | ScxmlError::EmptyStateId { .. }
            )
        };
        let found = validate_all(&whole);
        assert!(found.iter().any(is), "{found:?}");
        let expected = if id.is_empty() { "" } else { "p" };
        assert_eq!(narrowed(&whole, is), expected, "{id:?}");
    }
}

/// A default that names a state outside names the added state in the part.
#[test]
fn a_default_that_leaves_its_state_is_narrowed_to_the_state() {
    let mut whole = chart(
        r#"<state id="s"><state id="a"/></state>
           <state id="t"><transition event="e" target="s"/></state>"#,
    );
    whole.states[0].initial = vec!["t".into()];
    let is = |e: &ScxmlError| matches!(e, ScxmlError::InitialNotDescendant { .. });
    assert_eq!(narrowed(&whole, is), "s");
}

/// A transition that leaves the part does not excuse a list that is illegal
/// inside it.
#[test]
fn an_illegal_list_beside_a_transition_out_carries_over() {
    let whole = chart(
        r#"<state id="s"><state id="a"><transition event="e" target="b c"/>
               <transition event="out" target="t"/></state><state id="b"/><state id="c"/></state>
           <state id="t"><transition event="e" target="s"/></state>"#,
    );
    let is = |e: &ScxmlError| matches!(e, ScxmlError::IllegalTargetSet { .. });
    assert_eq!(narrowed(&whole, is), "s");
}

/// A state nothing enters, in a part that is entered at another state.
#[test]
fn an_unreachable_state_in_a_part_entered_inside_carries_over() {
    let whole = chart(
        r#"<state id="t"><transition event="e" target="b"/></state>
           <state id="s"><state id="a"/><state id="b"><transition event="e" target="t"/></state>
             <state id="x"><transition event="e" target="a"/></state></state>"#,
    );
    let part = cut(&whole, "s").expect("s is a state");
    assert_eq!(part.entering, [crossing("t", Some(0), &["b"])]);
    let finding = ScxmlError::Unreachable("x".into());
    assert_eq!(narrowed(&whole, |e| *e == finding), "s");
}

/// The mark that a list of errors was cut short is no error of the chart.
#[test]
fn the_end_of_a_long_list_of_errors_does_not_carry_over() {
    let part = cut(&crossed(), "s").expect("s is a state");
    assert!(!part.carries_over(&ScxmlError::ErrorsOmitted {
        listed: 1_000,
        omitted: 1,
    }));
}

/// `l0` to `l70`, each the only child of the one before.
fn chain() -> Statechart {
    let mut inner = State::atomic("l70");
    inner.transitions.push(Transition::new("e", "l0"));
    for level in (0..70).rev() {
        let child = inner.id.clone();
        inner = State::compound(format!("l{level}"), child, vec![inner]);
    }
    Statechart::new("l0", vec![inner])
}

/// Validation stops at the first state past the depth limit, and the cut
/// brings the states below it nearer to the top.
#[test]
fn a_finding_past_the_depth_validation_checks_does_not_carry_over() {
    let too_deep = |state: &str| ScxmlError::DepthLimitExceeded {
        state: state.into(),
        limit: 64,
    };
    let mut whole = chain();
    assert_eq!(validate_all(&whole), [too_deep("l65")]);
    let part = cut(&whole, "l1").expect("l1 is a state");
    assert_eq!(part.depth, 1);
    assert_eq!(validate_all(&part.chart), [too_deep("l66")]);
    assert!(!part.carries_over(&too_deep("l66")));
    assert_eq!(narrowed(&whole, |_| true), "l0");

    // A fault of a state the whole chart's list leaves out, and one of a
    // state it checks.
    fn at(chart: &mut Statechart, level: usize) -> &mut State {
        let mut state = &mut chart.states[0];
        for _ in 0..level {
            state = &mut state.children[0];
        }
        state
    }
    let blank = |state: &str| ScxmlError::BlankIfCondition {
        state: state.into(),
        transition: None,
    };
    for level in [68, 12] {
        let condition = Action {
            kind: ActionKind::If {
                cond: " ".into(),
                actions: Vec::new(),
                else_ifs: Vec::new(),
                else_actions: None,
            },
        };
        at(&mut whole, level).on_entry.push(condition);
    }
    assert_eq!(validate_all(&whole), [blank("l12"), too_deep("l65")]);
    let part = cut(&whole, "l10").expect("l10 is a state");
    assert_eq!(validate_all(&part.chart), [blank("l12"), blank("l68")]);
    assert!(part.carries_over(&blank("l12")));
    assert!(!part.carries_over(&blank("l68")));

    // A rule that reads every state is blamed on the state itself.
    let mut whole = chain();
    at(&mut whole, 70).transitions[0].delay = Some("soon".into());
    let is = |e: &ScxmlError| matches!(e, ScxmlError::InvalidDelay { .. });
    assert_eq!(narrowed(&whole, is), "l70");
}

#[test]
fn an_attribute_its_state_cannot_carry_is_narrowed_to_the_state() {
    let mut whole = crossed();
    let twice = scxml::Extension {
        name: "x".into(),
        value: "1".into(),
    };
    whole.states[1].children[0].children[1].extensions = vec![twice.clone(), twice];
    let is = |e: &ScxmlError| matches!(e, ScxmlError::UnexpectedAttribute { .. });
    assert_eq!(narrowed(&whole, is), "s2");
}

// ── Properties ─────────────────────────────────────────────────────────────

/// One fault put in a chart: which, in which state, and with which other.
type Fault = (u8, Index, Index);

/// The faults, each of which can make a chart that was valid invalid.
const FAULTS: u8 = 12;

fn put(chart: &mut Statechart, (which, at, other): &Fault) {
    let ids: Vec<_> = chart.iter_all_states().map(|s| s.id.clone()).collect();
    let other = ids[other.index(ids.len())].clone();
    let mut open: Vec<&mut State> = chart.states.iter_mut().collect();
    let mut at = at.index(ids.len());
    while let Some(state) = open.pop() {
        if at > 0 {
            at -= 1;
            open.extend(&mut state.children);
            continue;
        }
        let internal = |id: &str| {
            let mut transition = Transition::new("i", id);
            transition.transition_type = TransitionType::Internal;
            transition
        };
        match which {
            0 => state.transitions.push(Transition::new("next", "nowhere")),
            1 => state.transitions.clear(),
            2 => state.transitions.push(internal(&other)),
            3 => state.initial = vec![other],
            4 => state.initial.push("nowhere".into()),
            5 => state.id = other,
            6 => state.kind = StateKind::Final,
            7 => state.kind = StateKind::History(HistoryKind::Deep),
            8 => {
                state.datamodel.items.push(DataItem::new("twice"));
            }
            9 => {
                for t in &mut state.transitions {
                    t.targets.push(other.clone());
                }
            }
            10 => state.children.push(State::atomic("added")),
            _ => state.kind = StateKind::Parallel,
        }
        return;
    }
}

fn arb_any_chart() -> impl Strategy<Value = Statechart> {
    prop_oneof![3 => arb_faulty_chart(), 1 => arb_read_chart(), 1 => arb_faulty_history()]
}

fn arb_faulty_history() -> impl Strategy<Value = Statechart> {
    let faults = prop::collection::vec((0..FAULTS, any::<Index>(), any::<Index>()), 0..3);
    (history_gen::arb_history_chart(3), faults).prop_map(|(mut chart, faults)| {
        faults.iter().for_each(|fault| put(&mut chart, fault));
        chart
    })
}

/// A valid chart, one in four full of history states. Of those, `out` leads
/// to every state, and every state at the top leads to `out`.
fn arb_valid_chart() -> impl Strategy<Value = Statechart> {
    let live = |mut chart: Statechart| {
        let ids = history_gen::Ids::of(chart.iter_all_states()).other;
        for state in &mut chart.states {
            if state.id != "out" {
                state.transitions.push(Transition::new("leave", "out"));
                continue;
            }
            let enter =
                |(i, id): (usize, &CompactString)| Transition::new(format!("go{i}"), id.clone());
            state.transitions.extend(ids.iter().enumerate().map(enter));
        }
        // Each row by an event of its own, so that all are taken, and
        // external where it may not be internal.
        let external: Vec<(String, usize)> = validate_all(&chart)
            .into_iter()
            .filter_map(|e| match e {
                ScxmlError::InternalTargetNotDescendant {
                    state, transition, ..
                } => Some((state, transition)),
                _ => None,
            })
            .collect();
        let mut event = 0..;
        history_gen::each(&mut chart.states, &mut |state| {
            for (at, row) in state.transitions.iter_mut().enumerate() {
                if row.event.as_deref() == Some("row") {
                    row.event = Some(format!("row{}", event.next().unwrap_or(0)).into());
                }
                if external.iter().any(|(id, i)| state.id == *id && *i == at) {
                    row.transition_type = TransitionType::External;
                }
            }
        });
        chart
    };
    let history = history_gen::arb_history_chart(3)
        .prop_map(live)
        .prop_filter("a valid chart", |chart| validate(chart).is_ok());
    prop_oneof![3 => chart_gen::arb_chart(), 1 => history]
}

/// The chart a nearly valid document reads as, whole or not.
fn arb_read_chart() -> impl Strategy<Value = Statechart> {
    near_xml::arb_near_xml(3).prop_filter_map("no state is read", |xml| {
        let chart = diagnose(&xml, &XmlOptions::default()).chart?;
        (!chart.states.is_empty()).then_some(chart)
    })
}

fn arb_faulty_chart() -> impl Strategy<Value = Statechart> {
    let faults = prop::collection::vec((0..FAULTS, any::<Index>(), any::<Index>()), 0..4);
    let around = prop_oneof![15 => Just(0usize), 1 => 58..=66usize];
    (chart_gen::arb_chart(), faults, around).prop_map(|(mut chart, faults, around)| {
        faults.iter().for_each(|fault| put(&mut chart, fault));
        // Some charts pass the depth limit: their states stand in a chain.
        for level in 0..around {
            let mut outer = State::compound(format!("around{level}"), "", chart.states);
            outer.initial = chart.initial;
            chart.initial = vec![outer.id.clone()];
            chart.states = vec![outer];
        }
        chart
    })
}

/// The parts of a chart, one per state that has one and whose id no earlier
/// state has.
fn parts(chart: &Statechart) -> BTreeMap<String, Part> {
    let states = chart.iter_all_states();
    states
        .filter_map(|s| Some((s.id.to_string(), cut(chart, &s.id).ok()?)))
        .collect()
}

/// A state where it stands: the positions around it, from the top, and its own.
type Node<'c> = (Vec<usize>, &'c State);

/// The states in document order.
fn nodes(chart: &Statechart) -> Vec<Node<'_>> {
    fn walk<'c>(states: &'c [State], around: &[usize], nodes: &mut Vec<Node<'c>>) {
        for state in states {
            let mut path = around.to_vec();
            path.push(nodes.len());
            nodes.push((path.clone(), state));
            walk(&state.children, &path, nodes);
        }
    }
    let mut found = Vec::new();
    walk(&chart.states, &[], &mut found);
    found
}

/// The names of the events the actions put on the internal queue.
fn raised<'c>(actions: impl IntoIterator<Item = &'c Action>, names: &mut Vec<String>) {
    for action in actions {
        match &action.kind {
            ActionKind::Raise { event } => names.push(event.to_string()),
            ActionKind::Send {
                message:
                    SendMessage::Event {
                        event: ValueOrExpr::Value(event),
                        ..
                    },
                target: Some(ValueOrExpr::Value(target)),
                ..
            } if target == "#_internal" => names.push(event.to_string()),
            ActionKind::If {
                actions,
                else_ifs,
                else_actions,
                ..
            } => {
                raised(actions, names);
                else_ifs
                    .iter()
                    .for_each(|branch| raised(&branch.actions, names));
                raised(else_actions.iter().flatten(), names);
            }
            ActionKind::Foreach { actions, .. } => raised(actions, names),
            _ => {}
        }
    }
}

/// What [`cut`] must say of the state at `at`, by what the fields of
/// [`Part`] are documented to hold and without a care for the time it takes.
fn is_the_cut(chart: &Statechart, nodes: &[Node<'_>], at: usize) -> Result<(), TestCaseError> {
    let state = nodes[at].1;
    let part = cut(chart, &state.id).expect("a state that is no history state");
    let inside = |i: usize| nodes[i].0.contains(&at);
    let first = |id: &str| nodes.iter().position(|(_, state)| state.id == id);
    let within = |id: &str| first(id).is_some_and(inside);
    let beyond = |id: &str| first(id).is_some_and(|i| !inside(i));
    let below = |id: &str| within(id) && first(id) != Some(at);

    // Each list of ids, by who writes it.
    let mut lists = vec![(None, None, &chart.initial)];
    for (i, (_, state)) in nodes.iter().enumerate() {
        lists.push((Some(i), None, &state.initial));
        let rows = state.transitions.iter().enumerate();
        lists.extend(rows.map(|(row, t)| (Some(i), Some(row), &t.targets)));
    }
    let (mut leaving, mut entering) = (Vec::new(), Vec::new());
    for (by, transition, list) in lists {
        let of = |takes: &dyn Fn(&str) -> bool| Crossing {
            state: by.map(|i| nodes[i].1.id.clone()),
            transition,
            targets: list.iter().filter(|id| takes(id)).cloned().collect(),
        };
        let own = by.is_some_and(inside);
        let (out, into) = (of(&beyond), of(&below));
        let leaves = own && !out.targets.is_empty();
        if (!own || leaves) && !into.targets.is_empty() {
            entering.push(into);
        }
        if leaves {
            leaving.push(out);
        }
    }
    prop_assert_eq!(&part.leaving, &leaving);
    prop_assert_eq!(&part.entering, &entering);
    prop_assert_eq!(part.state.index(), at);
    prop_assert_eq!(part.depth, nodes[at].0.len() - 1);

    // Two states are active together when one is around the other, or when
    // the innermost state around both is parallel.
    let together = |i: usize| {
        let (one, other) = (&nodes[i].0, &nodes[at].0);
        let shared = one.iter().zip(other).take_while(|(a, b)| a == b).count();
        let around = shared.checked_sub(1).map(|last| nodes[one[last]].1);
        shared == one.len() || around.is_some_and(|state| state.kind == StateKind::Parallel)
    };
    let is_history = |state: &State| matches!(state.kind, StateKind::History(_));
    let (mut surrounding, mut data, mut names) = (Vec::new(), Vec::new(), Vec::new());
    data.extend(chart.datamodel.items.iter().map(|item| item.id.clone()));
    for (i, (_, state)) in nodes.iter().enumerate().filter(|(i, _)| !inside(*i)) {
        data.extend(state.datamodel.items.iter().map(|item| item.id.clone()));
        // A history state is around another only in a chart validation refuses,
        // and validation takes its default for a way out there.
        if together(i) && (nodes[at].0.contains(&i) || !is_history(state)) {
            surrounding.extend(
                state
                    .transitions
                    .iter()
                    .enumerate()
                    .map(|(row, t)| Crossing {
                        state: Some(state.id.clone()),
                        transition: Some(row),
                        targets: t.targets.clone(),
                    }),
            );
        }
        raised(&state.on_entry, &mut names);
        raised(&state.on_exit, &mut names);
        raised(&state.initial_actions, &mut names);
        state
            .transitions
            .iter()
            .for_each(|t| raised(&t.actions, &mut names));
        state
            .invokes
            .iter()
            .for_each(|i| raised(&i.finalize, &mut names));
        if matches!(state.kind, StateKind::Compound | StateKind::Parallel) {
            names.push(format!("done.state.{}", state.id));
        }
    }
    prop_assert_eq!(&part.surrounding, &surrounding);
    prop_assert_eq!(&part.data, &data);

    let own = || {
        nodes
            .iter()
            .enumerate()
            .filter(|(i, _)| inside(*i))
            .map(|(_, node)| node.1)
    };
    let events = own()
        .flat_map(|s| &s.transitions)
        .filter_map(|t| t.event.as_deref());
    let taken: Vec<_> = events
        .filter_map(EventDescriptor::parse_list)
        .flatten()
        .collect();
    names.retain(|name| {
        taken.iter().any(|descriptor| match descriptor {
            EventDescriptor::Any => true,
            EventDescriptor::Prefix(prefix) => {
                name == prefix.as_str() || name.starts_with(&format!("{prefix}."))
            }
        })
    });
    names.sort();
    names.dedup();
    prop_assert_eq!(&part.raised, &names);

    let mut repeated: Vec<_> = Vec::new();
    for state in own() {
        let others = nodes.iter().enumerate().filter(|(i, _)| !inside(*i));
        if others.into_iter().any(|(_, node)| node.1.id == state.id)
            && !repeated.contains(&state.id)
        {
            repeated.push(state.id.clone());
        }
    }
    prop_assert_eq!(&part.repeated, &repeated);

    // The part is the state with its lists led out, and the way out.
    prop_assert_eq!(part.outside.is_some(), !leaving.is_empty());
    let mut expected = state.clone();
    if let Some(outside) = &part.outside {
        let lists = nodes
            .iter()
            .flat_map(|(_, s)| s.transitions.iter().map(|t| &t.targets).chain([&s.initial]));
        let mut named = lists.chain([&chart.initial]).flatten();
        prop_assert!(first(outside).is_none() && !named.any(|id| id == outside));
        let led_out = |list: &mut Vec<_>| {
            if list.iter().any(|id: &CompactString| beyond(id)) {
                list.retain(|id| first(id).is_none());
                list.insert(0, outside.clone());
            }
        };
        let mut open = vec![&mut expected];
        while let Some(state) = open.pop() {
            led_out(&mut state.initial);
            state
                .transitions
                .iter_mut()
                .for_each(|t| led_out(&mut t.targets));
            open.extend(&mut state.children);
        }
    }
    let ends = part.outside.iter().map(|id| State::final_state(id.clone()));
    let mut whole = Statechart::new(
        state.id.clone(),
        [expected].into_iter().chain(ends).collect(),
    );
    whole.binding = chart.binding;
    whole
        .datamodel_language
        .clone_from(&chart.datamodel_language);
    prop_assert_eq!(&part.chart, &whole);
    Ok(())
}

/// What a chart holds of what the cut reads, short enough for a message.
fn outline(states: &[State]) -> String {
    let each = states.iter().map(|s| {
        let to: Vec<_> = s.transitions.iter().map(|t| t.targets.join("+")).collect();
        let below = outline(&s.children);
        format!(
            "{} {:?} ={} >{to:?} [{below}]",
            s.id,
            s.kind,
            s.initial.join("+")
        )
    });
    each.collect::<Vec<_>>().join("; ")
}

/// A finding of the whole chart as the part writes it.
fn as_in(part: &Part, finding: &ScxmlError) -> ScxmlError {
    let mut finding = finding.clone();
    let out = |id: &str| {
        part.leaving
            .iter()
            .flat_map(|l| &l.targets)
            .any(|t| t == id)
    };
    match &mut finding {
        ScxmlError::DuplicateStateId { index, .. } | ScxmlError::EmptyStateId { index } => {
            *index = index.wrapping_sub(part.state.index());
        }
        ScxmlError::InternalTargetNotDescendant { target: id, .. }
        | ScxmlError::HistoryTargetOutsideParent { target: id, .. }
        | ScxmlError::InitialNotDescendant { initial: id, .. }
            if out(id) =>
        {
            *id = part.outside.as_deref().expect("something leaves").into();
        }
        _ => {}
    }
    finding
}

fn config() -> ProptestConfig {
    ProptestConfig {
        max_global_rejects: 100_000,
        ..ProptestConfig::default()
    }
}

proptest! {
    #![proptest_config(config())]

    /// A part and its record of what crosses the cut are what the fields of
    /// `Part` are documented to hold, for every state of a chart.
    #[test]
    fn a_part_records_what_crosses_the_cut(whole in arb_any_chart()) {
        let nodes = nodes(&whole);
        for (at, (_, state)) in nodes.iter().enumerate() {
            let first = nodes.iter().position(|(_, other)| other.id == state.id) == Some(at);
            match (&state.kind, cut(&whole, &state.id)) {
                _ if !first => {}
                (StateKind::History(_), refused) => {
                    prop_assert_eq!(refused, Err(CutError::History { id: state.id.clone() }));
                }
                _ => is_the_cut(&whole, &nodes, at)?,
            }
        }
    }

    /// A finding of a part that carries over is one of the whole chart.
    #[test]
    fn a_finding_that_carries_over_is_one_of_the_whole_chart(whole in arb_any_chart()) {
        let found = validate_all(&whole);
        for (id, part) in parts(&whole) {
            for finding in validate_all(&part.chart) {
                if part.carries_over(&finding) {
                    prop_assert!(
                        found.iter().any(|f| as_in(&part, f) == finding),
                        "part {id}: {finding}\nwhole: {}", outline(&whole.states)
                    );
                }
            }
        }
    }

    /// `narrow` returns a part that shows the finding, and no smaller one
    /// has it in itself; where it returns none, no part has it.
    #[test]
    fn the_part_narrowed_to_is_the_smallest(whole in arb_any_chart()) {
        let parts = parts(&whole);
        for finding in validate_all(&whole) {
            let has = |part: &Part| {
                part.shows(&finding) && part.carries_over(&as_in(part, &finding))
            };
            match narrow(&whole, &finding) {
                Narrowed::Part(part) => {
                    prop_assert!(has(&part), "{finding}\n{}", outline(&whole.states));
                    let inside = part.chart.states[0].children.iter();
                    // An id written twice gives the part of its first state.
                    let own = |c: &&State| {
                        let below = parts.get(c.id.as_str());
                        below.is_some_and(|below| below.state > part.state)
                    };
                    for child in inside.filter(own) {
                        prop_assert!(!has(&parts[child.id.as_str()]), "{finding}: {}\n{}", child.id, outline(&whole.states));
                    }
                }
                Narrowed::OnlyInContext => {
                    for (id, part) in &parts {
                        prop_assert!(!has(part), "{finding}: {id}\n{}", outline(&whole.states));
                    }
                }
                Narrowed::NoState => {}
                Narrowed::NotFound => prop_assert!(false, "{finding}"),
            }
        }
    }

    /// A part of a valid chart is valid but for what the cut made, and it
    /// has the warnings the whole chart has for its states.
    #[test]
    fn a_part_of_a_valid_chart_has_only_findings_of_the_cut(whole in arb_valid_chart()) {
        let all = warnings(&whole);
        for (id, part) in parts(&whole) {
            let found = validate_all(&part.chart);
            prop_assert!(!found.iter().any(|f| part.carries_over(f)), "{id}: {found:?}");
            let within = |w: &&scxml::Warning| {
                let text = w.to_string();
                part.chart.iter_all_states().any(|s| text.contains(&format!("'{}'", s.id)))
            };
            let kept: Vec<_> = all.iter().filter(within).cloned().collect();
            prop_assert_eq!(warnings(&part.chart), kept);
        }
    }

    /// While no transition crosses the cut, a run of the part is the whole
    /// chart's run seen in the part.
    #[test]
    fn a_run_of_a_part_is_the_run_of_the_whole_chart_there(
        whole in arb_valid_chart(),
        seed in any::<u64>(),
        events in prop::collection::vec(any::<Index>(), 1..24),
    ) {
        let ids: Vec<_> = parts(&whole).into_keys().collect();
        for id in ids {
            // Entered at the state, so that its default is what enters it.
            let mut whole = whole.clone();
            whole.initial = vec![id.as_str().into()];
            let part = cut(&whole, &id).expect("the state has a part");
            let names = events_of(&part.chart);
            let events: Vec<_> = events.iter().map(|e| names[e.index(names.len())].clone()).collect();
            if let Err(why) = same_run(&whole, &part, seed, &events) {
                prop_assert!(false, "part {id}: {why}\n{}", outline(&whole.states));
            }
        }
    }
}

// ── A run of the whole chart beside one of a part ──────────────────────────

fn events_of(chart: &Statechart) -> Vec<String> {
    let transitions = chart.iter_all_states().flat_map(|s| &s.transitions);
    let words = transitions
        .filter_map(|t| t.event.as_deref())
        .flat_map(str::split_whitespace);
    let mut names: Vec<_> = words
        .map(|word| {
            word.trim_end_matches(".*")
                .trim_end_matches('.')
                .to_string()
        })
        .filter(|name| !name.is_empty() && name != "*")
        .collect();
    names.push("no.row.takes.this".into());
    names
}

/// Three times in four, by the text and the seed.
fn answers(seed: u64, text: &str) -> bool {
    let mix = |h: u64, b: u8| (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3);
    !text
        .bytes()
        .fold(seed, mix)
        .wrapping_mul(31)
        .rotate_left(17)
        .is_multiple_of(4)
}

/// What a step shows of the states `of` takes: the states it leaves active,
/// what history recorded, and the actions run.
type Seen<'r> = (
    Vec<&'r str>,
    Vec<(&'r str, &'r Vec<compact_str::CompactString>)>,
    Vec<(Phase, &'r str)>,
);

fn seen<'r>(step: &'r StepResult, of: impl Fn(&str) -> bool) -> Seen<'r> {
    let active = step.configuration.active.iter().map(|s| s.as_str());
    let history = step
        .configuration
        .history
        .iter()
        .map(|(id, s)| (id.as_str(), s));
    let actions = step.actions.iter().map(|a| (a.phase, a.state.as_str()));
    (
        active.filter(|id| of(id)).collect(),
        history.filter(|(id, _)| of(id)).collect(),
        actions.filter(|(_, id)| of(id)).collect(),
    )
}

/// Runs both charts on those of `events` that make nothing cross the cut. The
/// quorums hold, the guards are answered by their text. Returns the number of
/// steps compared.
fn same_run(
    whole: &Statechart,
    part: &Part,
    seed: u64,
    events: &[String],
) -> Result<usize, String> {
    let mut compared = 0;
    // The whole chart enters the cut state by its default, and nothing
    // outside raises an event the part takes. A final state halts its part.
    let history = |id: &str| matches!(state(whole, id).kind, StateKind::History(_));
    let by_initial =
        |c: &Crossing| c.transition.is_none() || c.state.as_deref().is_some_and(history);
    let halts = part.chart.states[0].kind == StateKind::Final;
    if halts || part.entering.iter().any(by_initial) || !part.raised.is_empty() {
        return Ok(compared);
    }
    let (Ok(all), Ok(own)) = (resolve(whole), resolve(&part.chart)) else {
        return Err("a chart does not resolve".into());
    };
    let guards = guards_by_text(|text| answers(seed, text), |_| true);
    let env = Env::new(&guards);
    let (all, own) = (
        Machine::try_new(all).map_err(|e| e.to_string())?,
        Machine::try_new(own).map_err(|e| e.to_string())?,
    );
    let cut = own.ir().states[0].id.clone();
    let of_part = |id: &str| own.ir().state_id(id).is_some() && Some(id) != part.outside.as_deref();
    let crosses = |step: &StepResult| {
        let mut taken = step.microsteps.iter().flat_map(|m| &m.transitions);
        taken.any(|&t| {
            let ir: &ResolvedChart = all.ir();
            let row = &ir.transitions[t.index()];
            !of_part(&ir.states[row.source.index()].id)
                || row
                    .targets
                    .iter()
                    .any(|&s| !of_part(&ir.states[s.index()].id))
        })
    };
    let (Ok(mut there), Ok(mut here)) = (all.initial(&env), own.initial(&env)) else {
        return Ok(compared);
    };
    if !there.configuration.is_active(&cut) || crosses(&there) {
        return Ok(compared);
    }
    for event in std::iter::once(None).chain(events.iter().map(Some)) {
        if let Some(event) = event {
            let event = Event::new(event.as_str());
            let next = all.step(&there.configuration, &event, &env);
            // A livelock of the whole chart may be one of its other parts.
            let Ok(next) = next else { continue };
            // An event that crosses is not sent, and the run goes on.
            if crosses(&next) {
                continue;
            }
            there = next;
            here = own
                .step(&here.configuration, &event, &env)
                .map_err(|e| format!("on {event:?}: {e}"))?;
        }
        compared += 1;
        let (one, other) = (seen(&there, of_part), seen(&here, of_part));
        if one != other {
            return Err(format!("on {event:?}\nwhole {one:?}\npart {other:?}"));
        }
    }
    Ok(compared)
}

#[test]
fn an_id_repeated_outside_is_recorded() {
    let mut whole = crossed();
    whole.states[0].id = "s2".into();
    assert_eq!(cut(&whole, "s").expect("s is a state").repeated, ["s2"]);
    assert!(
        cut(&crossed(), "s")
            .expect("s is a state")
            .repeated
            .is_empty()
    );
}

/// The run property has something to compare on a chart that goes on.
#[test]
fn a_run_is_compared_where_nothing_crosses() {
    let mut whole = crossed();
    // Without the region that raises what the part takes.
    whole.states[1].children[1] = {
        let mut r = State::atomic("r");
        r.transitions.push(Transition::new("r", "r"));
        r
    };
    let s = &mut whole.states[1].children[0];
    s.children[0].transitions.truncate(2);
    s.children[0].on_exit.push(Action {
        kind: ActionKind::Raise { event: "x".into() },
    });
    whole.initial = vec!["p".into()];
    let part = cut(&whole, "s").expect("s is a state");
    let events = ["next", "back", "next", "again", "out"].map(String::from);
    // The start and every event but the one that leaves.
    assert_eq!(same_run(&whole, &part, 0, &events), Ok(5));
    // With a target of the part changed, they do not.
    let mut wrong = part;
    wrong.chart.states[0].children[1].transitions[0].targets = vec!["s2".into()];
    same_run(&whole, &wrong, 0, &events).expect_err("the runs differ");
}
