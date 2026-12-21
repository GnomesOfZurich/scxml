//! What a host reads from a resolved chart beside the IR itself: the written
//! transition behind a row, the moves between states and the rows each state
//! offers an event, charts placed side by side as regions, and the names of
//! the extension attributes a chart carries.

use std::collections::{BTreeMap, BTreeSet};

use scxml::compose::{ComposeError, compose};
use scxml::model::StateKind;
use scxml::resolve::{EventDescriptor, SourceMap};
use scxml::{
    Binding, ResolvedChart, State, StateId, Statechart, Transition, TransitionId, parse_xml,
    resolve, validate,
};

/// The examples that ship with the crate, read from the package.
const EXAMPLES: [&str; 6] = [
    "document_lifecycle.scxml",
    "history_modes.scxml",
    "new_product_approval.scxml",
    "onboarding_approval.scxml",
    "parallel_checks.scxml",
    "settlement.scxml",
];

fn example(file: &str) -> Statechart {
    let path = format!("{}/examples/{file}", env!("CARGO_MANIFEST_DIR"));
    parse_xml(&std::fs::read_to_string(&path).expect("example readable")).expect("example parses")
}

fn doc(body: &str, initial: &str) -> Statechart {
    parse_xml(&format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:gnomes="http://gnomes.dev/scxml" version="1.0" initial="{initial}">{body}</scxml>"#
    ))
    .expect("the chart parses")
}

fn sid(ir: &ResolvedChart, id: &str) -> StateId {
    ir.state_id(id).unwrap_or_else(|| panic!("no state {id}"))
}

fn tid(i: u32) -> TransitionId {
    TransitionId::new(i)
}

// ── The written transition behind a row ────────────────────────────────────

/// A chart with a history state between two states that write rows, so a
/// row's position in the table and its position in its state differ.
fn annotated() -> Statechart {
    doc(
        r#"<state id="p" initial="a" gnomes:owner="desk">
               <history id="h"><transition target="a" gnomes:step="ignored"/></history>
               <state id="a">
                   <transition event="go" target="b" gnomes:step="submit"/>
                   <transition event="skip" target="b" gnomes:step="skip" gnomes:role="lead"/>
               </state>
               <state id="b">
                   <transition event="back" target="h"/>
               </state>
               <transition event="reset" target="a" gnomes:step="reset"/>
           </state>"#,
        "p",
    )
}

#[test]
fn a_row_leads_to_its_written_transition_and_its_annotations() {
    let chart = annotated();
    let ir = resolve(&chart).expect("resolves");
    let map = SourceMap::new(&chart);
    // Rows in document order of the transitions: a's, then b's, then p's own,
    // which is written after its children.
    let expected = [
        ("a", 0, Some("submit"), None),
        ("a", 1, Some("skip"), Some("lead")),
        ("b", 0, None, None),
        ("p", 0, Some("reset"), None),
    ];
    assert_eq!(ir.transitions.len(), expected.len());
    for (row, (state, index, step, role)) in expected.into_iter().enumerate() {
        let id = tid(row as u32);
        assert_eq!(
            ir.transition_origin(id),
            Some((sid(&ir, state), index)),
            "row {row}"
        );
        let written = map.transition(&ir, id).expect("a written transition");
        assert_eq!(written.state(), sid(&ir, state));
        assert_eq!(written.index(), index);
        assert_eq!(written.source().id, state);
        assert!(std::ptr::eq(
            written.transition(),
            &written.source().transitions[index]
        ));
        assert_eq!(written.extension("step"), step, "row {row}");
        assert_eq!(written.extension("role"), role, "row {row}");
        assert_eq!(written.extension("absent"), None);
    }
    assert_eq!(
        map.state(sid(&ir, "p"))
            .map(|s| s.extensions[0].value.as_str()),
        Some("desk")
    );
    // The history state's transition is its default, not a row.
    assert_eq!(
        map.state(sid(&ir, "h")).map(|s| s.transitions.len()),
        Some(1)
    );
    assert_eq!(ir.transition_origin(tid(4)), None);
    assert!(map.transition(&ir, tid(4)).is_none());
}

#[test]
fn every_row_of_every_example_is_its_written_transition() {
    let mut rows = 0;
    for file in EXAMPLES {
        let chart = example(file);
        let ir = resolve(&chart).expect("resolves");
        let map = SourceMap::new(&chart);
        for (i, row) in ir.transitions.iter().enumerate() {
            let id = tid(i as u32);
            let written = map.transition(&ir, id).expect("a written transition");
            assert_eq!(written.state(), row.source, "{file} row {i}");
            assert_eq!(written.source().id, ir.states[row.source.index()].id);
            assert_eq!(
                ir.states[row.source.index()].transitions[written.index()],
                id,
                "{file} row {i}"
            );
            let targets: BTreeSet<&str> = written
                .transition()
                .targets
                .iter()
                .map(|t| t.as_str())
                .collect();
            let resolved: BTreeSet<&str> = row
                .targets
                .iter()
                .map(|t| ir.states[t.index()].id.as_str())
                .collect();
            assert_eq!(targets, resolved, "{file} row {i}");
            let descriptors = written
                .transition()
                .event
                .as_deref()
                .and_then(EventDescriptor::parse_list)
                .unwrap_or_default();
            assert_eq!(descriptors, row.descriptors, "{file} row {i}");
            rows += 1;
        }
        assert!(
            map.transition(&ir, tid(ir.transitions.len() as u32))
                .is_none()
        );
        for (i, state) in ir.states.iter().enumerate() {
            let source = map.state(StateId::new(i as u32)).expect("a state");
            assert_eq!(source.id, state.id, "{file} state {i}");
        }
    }
    assert!(rows >= 30, "{rows} rows");
}

#[test]
fn a_map_of_another_chart_answers_nothing_where_the_states_differ() {
    let chart = annotated();
    let ir = resolve(&chart).expect("resolves");
    let other = doc(
        r#"<state id="x"><transition event="go" target="y"/></state><state id="y"/>"#,
        "x",
    );
    let map = SourceMap::new(&other);
    for i in 0..ir.transitions.len() {
        assert!(map.transition(&ir, tid(i as u32)).is_none(), "row {i}");
    }
}

// ── Moves and the rows each state offers ───────────────────────────────────

fn moves_chart() -> Statechart {
    doc(
        r#"<state id="p" initial="a">
               <state id="a">
                   <transition event="go" target="b"/>
                   <transition event="go.fast skip" target="b"/>
                   <transition target="c" cond="ready"/>
               </state>
               <state id="b">
                   <transition event="*" target="a"/>
               </state>
               <state id="c">
                   <transition event="go" target="w"/>
               </state>
               <transition event="reset" target="a"/>
               <transition event="note"/>
           </state>
           <parallel id="w">
               <state id="w1"><state id="w1a"/><state id="w1b"/></state>
               <state id="w2"><state id="w2a"/><state id="w2b"/></state>
               <transition event="split" target="w1b w2b"/>
           </parallel>"#,
        "p",
    )
}

#[test]
fn the_move_map_lists_each_move_with_its_rows_and_events() {
    let ir = resolve(&moves_chart()).expect("resolves");
    let moves = ir.moves();
    let (p, a, b, c, w) = (
        sid(&ir, "p"),
        sid(&ir, "a"),
        sid(&ir, "b"),
        sid(&ir, "c"),
        sid(&ir, "w"),
    );
    // Rows, in document order: a go(0) go.fast+skip(1) eventless(2); b *(3);
    // c go(4); p reset(5) note(6), written after p's children; w split(7).
    assert_eq!(moves.rows(a, b), [tid(0), tid(1)]);
    let names: Vec<String> = moves
        .descriptors(a, b)
        .iter()
        .map(|d| d.to_string())
        .collect();
    assert_eq!(names, ["go", "go.fast", "skip"]);
    assert_eq!(moves.rows(a, c), [tid(2)]);
    assert!(
        moves.descriptors(a, c).is_empty(),
        "an eventless row names no event"
    );
    assert_eq!(moves.rows(p, a), [tid(5)]);
    assert_eq!(moves.rows(b, a), [tid(3)]);
    assert_eq!(moves.rows(c, w), [tid(4)]);
    // A row with two targets takes two moves; a targetless row takes none.
    assert_eq!(moves.rows(w, sid(&ir, "w1b")), [tid(7)]);
    assert_eq!(moves.rows(w, sid(&ir, "w2b")), [tid(7)]);
    assert!(moves.rows(b, c).is_empty());
    let all: Vec<(StateId, StateId)> = moves.iter().map(|(s, t, _)| (s, t)).collect();
    let mut sorted = all.clone();
    sorted.sort();
    assert_eq!(all, sorted, "moves in order of source, then target");
    assert_eq!(all.len(), 7);
    assert!(moves.iter().all(|(_, _, rows)| !rows.contains(&tid(6))));
}

#[test]
fn the_inverse_lists_the_rows_each_state_offers_an_event() {
    let ir = resolve(&moves_chart()).expect("resolves");
    let moves = ir.moves();
    let (a, b, c) = (sid(&ir, "a"), sid(&ir, "b"), sid(&ir, "c"));
    // `reset` is p's row, offered by each atomic state below p, in priority
    // order after the state's own rows.
    assert_eq!(
        moves.offers("reset"),
        [
            (a, vec![tid(5)]),
            (b, vec![tid(3), tid(5)]),
            (c, vec![tid(5)])
        ]
    );
    // `go.fast` is matched by `go` and by `go.fast`; `b`'s wildcard takes it.
    assert_eq!(
        moves.offers("go.fast"),
        [
            (a, vec![tid(0), tid(1)]),
            (b, vec![tid(3)]),
            (c, vec![tid(4)])
        ]
    );
    // A name no descriptor names is offered by the wildcard alone.
    assert_eq!(moves.offers("unknown"), [(b, vec![tid(3)])]);
    assert_eq!(moves.rows_matching("go"), [tid(0), tid(3), tid(4)]);
    assert_eq!(moves.offered(a, "skip"), [tid(1)]);
    // A compound state asked directly offers its own and inherited rows.
    assert_eq!(moves.offered(sid(&ir, "p"), "note"), [tid(6)]);
    // Leaves of the parallel state inherit its row; `b`'s wildcard takes
    // the name as well.
    let split = moves.offers("split");
    let leaves: Vec<&str> = split
        .iter()
        .map(|(s, _)| ir.states[s.index()].id.as_str())
        .collect();
    assert_eq!(leaves, ["b", "w1a", "w1b", "w2a", "w2b"]);
    assert!(split[1..].iter().all(|(_, rows)| rows == &[tid(7)]));
}

/// The rows `state` offers `event` by the definition: its rows in priority
/// order whose descriptors match the name.
fn offered_by_definition(ir: &ResolvedChart, state: StateId, event: &str) -> Vec<TransitionId> {
    ir.effective_transitions(state)
        .filter(|t| {
            ir.transitions[t.index()]
                .descriptors
                .iter()
                .any(|d| d.matches(event))
        })
        .collect()
}

#[test]
fn the_move_map_of_every_example_agrees_with_the_rows() {
    for file in EXAMPLES {
        let ir = resolve(&example(file)).expect("resolves");
        let moves = ir.moves();
        let mut expected: BTreeMap<(StateId, StateId), Vec<TransitionId>> = BTreeMap::new();
        for (i, row) in ir.transitions.iter().enumerate() {
            for &target in &row.targets {
                expected
                    .entry((row.source, target))
                    .or_default()
                    .push(tid(i as u32));
            }
        }
        let found: BTreeMap<(StateId, StateId), Vec<TransitionId>> = moves
            .iter()
            .map(|(s, t, rows)| ((s, t), rows.to_vec()))
            .collect();
        assert_eq!(found, expected, "{file}");
        let names: BTreeSet<String> = ir
            .events
            .iter()
            .chain(&ir.internal_events)
            .map(|e| e.to_string())
            .chain(["unknown".to_string(), "error.execution".to_string()])
            .collect();
        for name in &names {
            let mut offers = Vec::new();
            for (i, state) in ir.states.iter().enumerate() {
                let s = StateId::new(i as u32);
                let by_definition = offered_by_definition(&ir, s, name);
                assert_eq!(moves.offered(s, name), by_definition, "{file} {name} {i}");
                if matches!(state.kind, StateKind::Atomic | StateKind::Final)
                    && !by_definition.is_empty()
                {
                    offers.push((s, by_definition));
                }
            }
            assert_eq!(moves.offers(name), offers, "{file} {name}");
            let mut matching: Vec<TransitionId> = (0..ir.transitions.len())
                .map(|i| tid(i as u32))
                .filter(|t| {
                    ir.transitions[t.index()]
                        .descriptors
                        .iter()
                        .any(|d| d.matches(name))
                })
                .collect();
            matching.dedup();
            assert_eq!(moves.rows_matching(name), matching, "{file} {name}");
        }
    }
}

// ── Charts as regions of one parallel state ────────────────────────────────

fn part(prefix: &str) -> Statechart {
    let mut idle = State::atomic(format!("{prefix}idle"));
    idle.transitions
        .push(Transition::new("start", format!("{prefix}busy")));
    let mut busy = State::compound(
        format!("{prefix}busy"),
        format!("{prefix}step"),
        vec![
            State::atomic(format!("{prefix}step")),
            State::final_state(format!("{prefix}stepped")),
        ],
    );
    busy.children[0]
        .transitions
        .push(Transition::new("next", format!("{prefix}stepped")));
    busy.transitions
        .push(Transition::new(format!("done.state.{prefix}busy"), "done"));
    let done = State::final_state("done");
    Statechart::new(format!("{prefix}idle"), vec![idle, busy, done])
}

#[test]
fn charts_become_regions_with_their_ids_prefixed() {
    let left = part("");
    let mut right = part("");
    right.binding = Binding::Early;
    let composed = compose("both", &[("left", &left), ("right", &right)]).expect("composes");
    validate(&composed).expect("the composed chart validates");
    let ir = resolve(&composed).expect("resolves");
    let ids: Vec<&str> = ir.states.iter().map(|s| s.id.as_str()).collect();
    assert_eq!(
        ids,
        [
            "both",
            "left",
            "left.idle",
            "left.busy",
            "left.step",
            "left.stepped",
            "left.done",
            "right",
            "right.idle",
            "right.busy",
            "right.step",
            "right.stepped",
            "right.done",
        ]
    );
    assert_eq!(composed.initial, ["both"]);
    assert_eq!(ir.states[0].kind, StateKind::Parallel);
    assert_eq!(ir.states[1].kind, StateKind::Compound);
    assert_eq!(ir.states[1].initial, [sid(&ir, "left.idle")]);
    // Targets follow the prefix, and the done event of a state of the part
    // names the prefixed state.
    let busy = &composed.states[0].children[0].children[1];
    assert_eq!(busy.transitions[0].targets, ["left.done"]);
    assert_eq!(
        busy.transitions[0].event.as_deref(),
        Some("done.state.left.busy")
    );
    assert_eq!(busy.children[0].transitions[0].targets, ["left.stepped"]);
    // The parts are left as they were.
    assert_eq!(left.states[0].id, "idle");
}

#[test]
fn composition_refuses_ids_that_collide_after_the_prefix() {
    let a = Statechart::new("b.c", vec![State::atomic("b.c")]);
    let b = Statechart::new("c", vec![State::atomic("c")]);
    assert_eq!(
        compose("top", &[("a", &a), ("a.b", &b)]),
        Err(ComposeError::Collision { id: "a.b.c".into() })
    );
    assert_eq!(
        compose("top", &[("a", &a), ("a", &b)]),
        Err(ComposeError::Collision { id: "a".into() })
    );
    let c = Statechart::new("x", vec![State::atomic("x")]);
    assert_eq!(
        compose("a.x", &[("a", &c)]),
        Err(ComposeError::Collision { id: "a.x".into() })
    );
    assert_eq!(compose("top", &[]), Err(ComposeError::NoParts));
}

#[test]
fn composition_moves_chart_data_to_the_region_and_refuses_what_has_no_place() {
    let mut a = part("");
    a.datamodel.items.push(scxml::DataItem::new("count"));
    a.extensions.push(scxml::Extension {
        name: "owner".into(),
        value: "desk".into(),
    });
    let composed = compose("top", &[("a", &a)]).expect("one region composes");
    validate(&composed).expect("a parallel state of one region validates");
    let region = &composed.states[0].children[0];
    assert_eq!(region.datamodel, a.datamodel);
    assert_eq!(region.extensions, a.extensions);
    assert!(composed.datamodel.items.is_empty());

    let mut scripted = part("");
    scripted.script = Some("x = 1".into());
    assert_eq!(
        compose("top", &[("a", &a), ("s", &scripted)]),
        Err(ComposeError::Script { part: 1 })
    );
    let mut late = part("");
    late.binding = Binding::Late;
    assert_eq!(
        compose("top", &[("a", &a), ("l", &late)]),
        Err(ComposeError::Binding { part: 1 })
    );
    let mut ecma = part("");
    ecma.datamodel_language = Some("ecmascript".into());
    assert_eq!(
        compose("top", &[("a", &a), ("e", &ecma)]),
        Err(ComposeError::DatamodelLanguage { part: 1 })
    );
}

/// The data ids of a chart and of its states.
fn data_ids(chart: &Statechart) -> BTreeSet<String> {
    std::iter::once(&chart.datamodel)
        .chain(chart.iter_all_states().map(|s| &s.datamodel))
        .flat_map(|m| m.items.iter().map(|i| i.id.to_string()))
        .collect()
}

#[test]
fn composition_refuses_a_data_id_two_parts_share() {
    let mut a = part("");
    a.datamodel.items.push(scxml::DataItem::new("count"));
    let mut b = part("");
    b.states[0]
        .datamodel
        .items
        .push(scxml::DataItem::new("count"));
    assert_eq!(
        compose("top", &[("a", &a), ("b", &b)]),
        Err(ComposeError::DataCollision { id: "count".into() })
    );
    b.states[0].datamodel.items[0].id = "total".into();
    validate(&compose("top", &[("a", &a), ("b", &b)]).expect("composes")).expect("validates");
}

#[test]
fn composition_refuses_a_send_id_or_an_invoke_id_two_parts_share() {
    // The first send sits inside an `<if>`, so the walk reaches nested
    // actions; ids written as expressions are the caller's and pass.
    let sends = doc(
        r#"<state id="s"><onentry><if cond="ready"><send event="ping" id="once"/></if>
               <send event="ping" idlocation="where"/></onentry>
               <transition event="end" target="f"/></state><final id="f"/>"#,
        "s",
    );
    let again = doc(
        r#"<state id="t"><transition event="go"><send event="pong" id="once"/></transition>
               <onexit><send event="pong" idlocation="where"/></onexit>
               <transition event="end" target="f"/></state><final id="f"/>"#,
        "t",
    );
    assert_eq!(
        compose("top", &[("a", &sends), ("b", &again)]),
        Err(ComposeError::SendCollision { id: "once".into() })
    );
    let invokes = doc(
        r#"<state id="s"><invoke type="scxml" src="child.scxml" id="job"/>
               <invoke type="scxml" src="child.scxml" idlocation="where"/>
               <transition event="end" target="f"/></state><final id="f"/>"#,
        "s",
    );
    assert_eq!(
        compose("top", &[("a", &invokes), ("b", &invokes)]),
        Err(ComposeError::InvokeCollision { id: "job".into() })
    );
    // Each part alone composes and validates, its expression ids included.
    for part in [&sends, &again, &invokes] {
        validate(&compose("top", &[("a", part)]).expect("composes")).expect("validates");
    }
}

#[test]
fn a_done_descriptor_names_the_prefixed_states_it_matched() {
    // `done.state.busy.` reads as `done.state.busy`, and `done.state.x`
    // matches the done event of `x.y`; both follow the prefix. A descriptor
    // that matches no state of the part stays as written.
    let mut busy = State::compound("busy", "step", vec![State::final_state("step")]);
    busy.transitions
        .push(Transition::new("done.state.busy.", "x.y"));
    let mut xy = State::compound("x.y", "end", vec![State::final_state("end")]);
    xy.transitions
        .push(Transition::new("done.state.x done.state.other", "last"));
    let chart = Statechart::new("busy", vec![busy, xy, State::final_state("last")]);
    let composed = compose("top", &[("n", &chart)]).expect("composes");
    validate(&composed).expect("the composed chart validates");
    let region = &composed.states[0].children[0];
    let events: Vec<Option<&str>> = region
        .children
        .iter()
        .map(|s| s.transitions.first().and_then(|t| t.event.as_deref()))
        .collect();
    assert_eq!(
        events,
        [
            Some("done.state.n.busy."),
            Some("done.state.n.x done.state.other"),
            None
        ]
    );
}

#[test]
fn every_example_composes_beside_every_other() {
    let mut composed_pairs = 0;
    for left in EXAMPLES {
        for right in EXAMPLES {
            let (l, r) = (example(left), example(right));
            let shared: BTreeSet<String> =
                data_ids(&l).intersection(&data_ids(&r)).cloned().collect();
            let composed = compose("all", &[("l", &l), ("r", &r)]);
            if !shared.is_empty() {
                let refused = match &composed {
                    Err(ComposeError::DataCollision { id }) => shared.contains(id.as_str()),
                    _ => false,
                };
                assert!(refused, "{left} {right}: {composed:?}");
                continue;
            }
            let composed = composed.expect("examples compose");
            composed_pairs += 1;
            validate(&composed).unwrap_or_else(|e| panic!("{left} {right}: {e}"));
            let ir = resolve(&composed).expect("resolves");
            let parts = [
                resolve(&l).expect("resolves"),
                resolve(&r).expect("resolves"),
            ];
            assert_eq!(
                ir.states.len(),
                3 + parts[0].states.len() + parts[1].states.len()
            );
            assert_eq!(
                ir.transitions.len(),
                parts[0].transitions.len() + parts[1].transitions.len()
            );
        }
    }
    assert!(composed_pairs >= 20, "{composed_pairs} pairs composed");
}

// ── Extension names ────────────────────────────────────────────────────────

#[test]
fn the_extension_names_of_a_chart_are_listed_once_each() {
    let chart = parse_xml(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:g="http://gnomes.dev/scxml"
                  version="1.0" initial="a" g:protocol="order">
               <state id="a" g:owner="desk">
                   <transition event="go" target="b" g:step="submit" g:quorum="2"/>
               </state>
               <state id="b" g:owner="ops">
                   <state id="b1"><transition event="x" target="a" g:role="lead"/></state>
               </state>
           </scxml>"#,
    )
    .expect("parses");
    let names: Vec<&str> = chart.extension_names().into_iter().collect();
    // `quorum` is read by the crate, so it is no extension.
    assert_eq!(names, ["owner", "protocol", "role", "step"]);
    assert!(
        example("document_lifecycle.scxml")
            .extension_names()
            .is_empty()
    );
}
