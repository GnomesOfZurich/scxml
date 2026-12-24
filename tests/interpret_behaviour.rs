//! The interpreter on SCXML documents: the order of exits and entries,
//! transitions, internal events, completion, halting, guards, quorums and
//! timers, one row per behaviour, each with its full ordered action list.

use scxml::interpret::{
    ActionRef, Blocked, Configuration, Env, Event, Machine, Micro, Phase, StepError, TimerRequest,
    guards_by_text,
};
use scxml::{ActionKind, ResolvedChart, parse_xml, resolve};

/// One behaviour: a chart, the events sent after its first entry, and what
/// must come of them.
struct Row {
    name: &'static str,
    /// The states of the chart, inside `<scxml>`.
    body: &'static str,
    initial: &'static str,
    /// The answer to a guard, by its text.
    guard: fn(&str) -> bool,
    /// The answer to a quorum, by the number it requires.
    quorum: fn(u32) -> bool,
    events: &'static [&'static str],
    /// The active states at the end, in document order.
    active: &'static [&'static str],
    /// The recorded history at the end, by history state.
    history: &'static [(&'static str, &'static [&'static str])],
    /// Every action of the first entry and of each event, in order, as
    /// (phase, owning state, the action's label).
    actions: &'static [(Phase, &'static str, &'static str)],
    /// An event diagnosed at the end, and what blocked its transitions.
    diagnose: Option<(&'static str, &'static [&'static str])>,
    /// The timers of the last step.
    timers: Option<&'static [&'static str]>,
}

fn lower(body: &str, initial: &str) -> ResolvedChart {
    let xml = format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:gnomes="http://gnomes.dev/scxml" version="1.0" initial="{initial}">{body}</scxml>"#
    );
    resolve(&parse_xml(&xml).expect("the row's chart parses")).expect("the row's chart resolves")
}

fn holds(_: &str) -> bool {
    true
}

fn met(_: u32) -> bool {
    true
}

/// The label of an action: a `<log>`'s label, or `raise` and the event.
fn label(ir: &ResolvedChart, action: &ActionRef) -> String {
    match ir.action(action.id).map(|a| &a.kind) {
        Some(ActionKind::Log { label, .. }) => label.clone().unwrap_or_default().to_string(),
        Some(ActionKind::Raise { event }) => format!("raise {event}"),
        other => format!("{other:?}"),
    }
}

fn rows() -> Vec<Row> {
    vec![
        Row {
            name: "a compound parent completes with done.state",
            body: r#"<state id="p" initial="a">
                       <onentry><log label="p in"/></onentry>
                       <onexit><log label="p out"/></onexit>
                       <state id="a">
                         <onexit><log label="a out"/></onexit>
                         <transition event="finish" target="f"/>
                       </state>
                       <final id="f"><onentry><log label="f in"/></onentry></final>
                       <transition event="done.state.p" target="after"/>
                     </state>
                     <state id="after"><onentry><log label="after in"/></onentry></state>"#,
            initial: "p",
            guard: holds,
            quorum: met,
            events: &["finish"],
            active: &["after"],
            history: &[],
            actions: &[
                (Phase::Entry, "p", "p in"),
                (Phase::Exit, "a", "a out"),
                (Phase::Entry, "f", "f in"),
                (Phase::Exit, "p", "p out"),
                (Phase::Entry, "after", "after in"),
            ],
            diagnose: None,
            timers: None,
        },
        Row {
            name: "nested parallel states complete their parent",
            body: r#"<parallel id="outer">
                       <parallel id="inner">
                         <state id="i1" initial="i1a">
                           <state id="i1a"><transition event="x" target="i1f"/></state>
                           <final id="i1f"/>
                         </state>
                         <state id="i2" initial="i2a">
                           <state id="i2a"><transition event="y" target="i2f"/></state>
                           <final id="i2f"/>
                         </state>
                       </parallel>
                       <state id="o2" initial="o2a">
                         <state id="o2a"><transition event="z" target="o2f"/></state>
                         <final id="o2f"/>
                       </state>
                       <transition event="done.state.outer" target="end"/>
                     </parallel>
                     <state id="end"><onentry><log label="end in"/></onentry></state>"#,
            initial: "outer",
            guard: holds,
            quorum: met,
            events: &["x", "y", "z"],
            active: &["end"],
            history: &[],
            actions: &[(Phase::Entry, "end", "end in")],
            diagnose: None,
            timers: None,
        },
        Row {
            name: "raised events first in, first out, after the eventless transitions",
            body: r#"<state id="a">
                       <transition event="go" target="b"><raise event="one"/><raise event="two"/></transition>
                     </state>
                     <state id="b">
                       <transition target="b2"/>
                       <transition event="one" target="wrong"/>
                     </state>
                     <state id="b2"><transition event="one" target="c"/></state>
                     <state id="c"><transition event="two" target="d"/></state>
                     <state id="d"/>
                     <state id="wrong"/>"#,
            initial: "a",
            guard: holds,
            quorum: met,
            events: &["go"],
            active: &["d"],
            history: &[],
            actions: &[
                (Phase::Transition, "a", "raise one"),
                (Phase::Transition, "a", "raise two"),
            ],
            diagnose: None,
            timers: None,
        },
        Row {
            name: "actions in order across phases and levels",
            body: r#"<state id="p" initial="p1">
                       <onentry><log label="p in"/></onentry>
                       <onexit><log label="p out"/></onexit>
                       <state id="p1" initial="p1a">
                         <onentry><log label="p1 in"/></onentry>
                         <onexit><log label="p1 out"/></onexit>
                         <state id="p1a">
                           <onentry><log label="p1a in"/></onentry>
                           <onexit><log label="p1a out"/></onexit>
                           <transition event="go" target="q1a"><log label="go"/></transition>
                         </state>
                       </state>
                     </state>
                     <state id="q" initial="q1">
                       <onentry><log label="q in"/></onentry>
                       <state id="q1" initial="q1a">
                         <onentry><log label="q1 in"/></onentry>
                         <state id="q1a"><onentry><log label="q1a in"/></onentry></state>
                       </state>
                     </state>"#,
            initial: "p",
            guard: holds,
            quorum: met,
            events: &["go"],
            active: &["q", "q1", "q1a"],
            history: &[],
            actions: &[
                (Phase::Entry, "p", "p in"),
                (Phase::Entry, "p1", "p1 in"),
                (Phase::Entry, "p1a", "p1a in"),
                (Phase::Exit, "p1a", "p1a out"),
                (Phase::Exit, "p1", "p1 out"),
                (Phase::Exit, "p", "p out"),
                (Phase::Transition, "p1a", "go"),
                (Phase::Entry, "q", "q in"),
                (Phase::Entry, "q1", "q1 in"),
                (Phase::Entry, "q1a", "q1a in"),
            ],
            diagnose: None,
            timers: None,
        },
        Row {
            name: "diagnose names what blocked, in the order tried",
            body: r#"<state id="a">
                       <transition event="go" target="b" cond="never"/>
                       <transition event="go" target="c" gnomes:quorum="2"/>
                     </state>
                     <state id="b"/>
                     <state id="c"/>"#,
            initial: "a",
            guard: |text| text != "never",
            quorum: |_| false,
            events: &["go"],
            active: &["a"],
            history: &[],
            actions: &[],
            diagnose: Some(("go", &["guard never", "quorum 2"])),
            timers: None,
        },
        Row {
            name: "a state that exits and re-enters in one step restarts its timer",
            body: r#"<state id="a">
                       <transition event="timeout" target="z" delay="PT1M"/>
                       <transition event="again" target="a"/>
                     </state>
                     <state id="z"/>"#,
            initial: "a",
            guard: holds,
            quorum: met,
            events: &["again"],
            active: &["a"],
            history: &[],
            actions: &[],
            diagnose: None,
            timers: Some(&["cancel a", "start a on timeout after PT1M"]),
        },
        Row {
            name: "halting runs the final state's exit last",
            body: r#"<state id="a">
                       <onexit><log label="a out"/></onexit>
                       <transition event="go" target="end"/>
                     </state>
                     <final id="end">
                       <onentry><log label="end in"/></onentry>
                       <onexit><log label="end out"/></onexit>
                     </final>"#,
            initial: "a",
            guard: holds,
            quorum: met,
            events: &["go", "go"],
            active: &["end"],
            history: &[],
            actions: &[
                (Phase::Exit, "a", "a out"),
                (Phase::Entry, "end", "end in"),
                (Phase::Exit, "end", "end out"),
            ],
            diagnose: None,
            timers: None,
        },
        Row {
            name: "a quorum that is not met blocks its transition",
            body: r#"<state id="a">
                       <transition event="approve" target="b" gnomes:quorum="3"><log label="approved"/></transition>
                     </state>
                     <state id="b"/>"#,
            initial: "a",
            guard: holds,
            quorum: |required| required <= 2,
            events: &["approve"],
            active: &["a"],
            history: &[],
            actions: &[],
            diagnose: Some(("approve", &["quorum 3"])),
            timers: None,
        },
        // Appendix D, exitStates (history recorded before any state leaves,
        // exits in reverse document order) and enterStates (entries in
        // document order, a recorded history replaced by its record).
        Row {
            name: "deep history over parallel regions restores one leaf per region",
            body: r#"<state id="X">
                       <transition event="go" target="W"/>
                       <transition event="back" target="hd"/>
                     </state>
                     <state id="W" initial="Q">
                       <onentry><log label="W in"/></onentry>
                       <onexit><log label="W out"/></onexit>
                       <history id="hw" type="deep"/>
                       <parallel id="Q">
                         <onentry><log label="Q in"/></onentry>
                         <onexit><log label="Q out"/></onexit>
                         <history id="hd" type="deep"/>
                         <state id="r1" initial="r1a">
                           <onentry><log label="r1 in"/></onentry>
                           <onexit><log label="r1 out"/></onexit>
                           <state id="r1a">
                             <onentry><log label="r1a in"/></onentry>
                             <onexit><log label="r1a out"/></onexit>
                             <transition event="next" target="r1b"/>
                           </state>
                           <state id="r1b">
                             <onentry><log label="r1b in"/></onentry>
                             <onexit><log label="r1b out"/></onexit>
                           </state>
                         </state>
                         <state id="r2" initial="r2a">
                           <onentry><log label="r2 in"/></onentry>
                           <onexit><log label="r2 out"/></onexit>
                           <state id="r2a">
                             <onentry><log label="r2a in"/></onentry>
                             <onexit><log label="r2a out"/></onexit>
                             <transition event="next" target="r2b"/>
                           </state>
                           <state id="r2b">
                             <onentry><log label="r2b in"/></onentry>
                             <onexit><log label="r2b out"/></onexit>
                           </state>
                         </state>
                       </parallel>
                       <transition event="out" target="X"/>
                     </state>"#,
            initial: "X",
            guard: holds,
            quorum: met,
            events: &["go", "next", "out", "back"],
            active: &["W", "Q", "r1", "r1b", "r2", "r2b"],
            history: &[("hd", &["r1b", "r2b"]), ("hw", &["r1b", "r2b"])],
            actions: &[
                // go: W entered by default, Q with both regions.
                (Phase::Entry, "W", "W in"),
                (Phase::Entry, "Q", "Q in"),
                (Phase::Entry, "r1", "r1 in"),
                (Phase::Entry, "r1a", "r1a in"),
                (Phase::Entry, "r2", "r2 in"),
                (Phase::Entry, "r2a", "r2a in"),
                // next: two rows in two regions, both taken.
                (Phase::Exit, "r2a", "r2a out"),
                (Phase::Exit, "r1a", "r1a out"),
                (Phase::Entry, "r1b", "r1b in"),
                (Phase::Entry, "r2b", "r2b in"),
                // out: hd and hw record r1b and r2b, then every state leaves.
                (Phase::Exit, "r2b", "r2b out"),
                (Phase::Exit, "r2", "r2 out"),
                (Phase::Exit, "r1b", "r1b out"),
                (Phase::Exit, "r1", "r1 out"),
                (Phase::Exit, "Q", "Q out"),
                (Phase::Exit, "W", "W out"),
                // back: hd restores r1b and r2b, with their ancestors.
                (Phase::Entry, "W", "W in"),
                (Phase::Entry, "Q", "Q in"),
                (Phase::Entry, "r1", "r1 in"),
                (Phase::Entry, "r1b", "r1b in"),
                (Phase::Entry, "r2", "r2 in"),
                (Phase::Entry, "r2b", "r2b in"),
            ],
            diagnose: None,
            timers: None,
        },
        Row {
            name: "default history content runs between its parent's entry and its child's",
            body: r#"<state id="out"><transition event="go" target="h"/></state>
                     <state id="p">
                       <onentry><log label="p in"/></onentry>
                       <history id="h"><transition target="c"><log label="h default"/></transition></history>
                       <state id="c"><onentry><log label="c in"/></onentry></state>
                     </state>"#,
            initial: "out",
            guard: holds,
            quorum: met,
            events: &["go"],
            active: &["p", "c"],
            history: &[],
            actions: &[
                (Phase::Entry, "p", "p in"),
                (Phase::Transition, "h", "h default"),
                (Phase::Entry, "c", "c in"),
            ],
            diagnose: None,
            timers: None,
        },
        Row {
            name: "initial content runs between its state's entry and its child's",
            body: r#"<state id="out"><transition event="go" target="p"/></state>
                     <state id="p">
                       <onentry><log label="p in"/></onentry>
                       <initial><transition target="a"><log label="p initial"/></transition></initial>
                       <state id="a"><onentry><log label="a in"/></onentry></state>
                     </state>"#,
            initial: "out",
            guard: holds,
            quorum: met,
            events: &["go"],
            active: &["p", "a"],
            history: &[],
            actions: &[
                (Phase::Entry, "p", "p in"),
                (Phase::Transition, "p", "p initial"),
                (Phase::Entry, "a", "a in"),
            ],
            diagnose: None,
            timers: None,
        },
    ]
}

#[test]
fn interpreter_behaviour_rows() {
    for row in rows() {
        let name = row.name;
        let ir = lower(row.body, row.initial);
        let machine = Machine::try_new(&ir).expect("the chart passes the check");
        let guards = guards_by_text(row.guard, row.quorum);
        let env = Env::new(&guards);
        let mut last = machine.initial(&env).expect("initial");
        let mut actions: Vec<(Phase, String, String)> = Vec::new();
        let record = |actions: &mut Vec<(Phase, String, String)>, from: &[ActionRef]| {
            actions.extend(
                from.iter()
                    .map(|a| (a.phase, a.state.to_string(), label(&ir, a))),
            );
        };
        record(&mut actions, &last.actions);
        for event in row.events {
            last = machine
                .step(&last.configuration, &Event::new(*event), &env)
                .expect("step");
            record(&mut actions, &last.actions);
        }
        let cfg = &last.configuration;
        let active: Vec<&str> = cfg.active.iter().map(|s| s.as_str()).collect();
        assert_eq!(active, row.active, "{name}");
        let history: Vec<(&str, Vec<&str>)> = cfg
            .history
            .iter()
            .map(|(h, rec)| (h.as_str(), rec.iter().map(|s| s.as_str()).collect()))
            .collect();
        let expected: Vec<(&str, Vec<&str>)> = row
            .history
            .iter()
            .map(|(h, rec)| (*h, rec.to_vec()))
            .collect();
        assert_eq!(history, expected, "{name}");
        let expected: Vec<(Phase, String, String)> = row
            .actions
            .iter()
            .map(|(phase, state, label)| (*phase, (*state).to_string(), (*label).to_string()))
            .collect();
        assert_eq!(actions, expected, "{name}");
        if let Some((event, blocked)) = row.diagnose {
            let diagnosis = machine
                .diagnose(cfg, &Event::new(event), &env)
                .expect("diagnose");
            let shown: Vec<String> = diagnosis
                .blocked
                .iter()
                .map(|b| match b {
                    Blocked::Guard { guard, .. } => {
                        format!("guard {}", ir.guard(*guard).unwrap_or("?"))
                    }
                    Blocked::Quorum { required, .. } => format!("quorum {required}"),
                })
                .collect();
            assert_eq!(shown, blocked, "{name}");
        }
        if let Some(timers) = row.timers {
            let shown: Vec<String> = last
                .timers(&ir)
                .iter()
                .map(|t| match t {
                    TimerRequest::Start {
                        state,
                        transition,
                        delay,
                    } => format!(
                        "start {} on {} after {delay}",
                        ir.states[state.index()].id,
                        ir.transitions[transition.index()].descriptors[0]
                    ),
                    TimerRequest::Cancel { state } => {
                        format!("cancel {}", ir.states[state.index()].id)
                    }
                })
                .collect();
            assert_eq!(shown, timers, "{name}");
        }
    }
}

/// A configuration that is not legal for the chart is refused by `step` by
/// its reason and the state it names, before any walk: here a compound state
/// with two active children.
#[test]
fn an_illegal_configuration_passed_to_step_is_refused_by_name() {
    let ir = lower(
        r#"<state id="p" initial="a">
             <state id="a"><transition event="go" target="b"/></state>
             <state id="b"/>
           </state>"#,
        "p",
    );
    let machine = Machine::try_new(&ir).expect("the chart passes the check");
    let guards = guards_by_text(holds, met);
    let env = Env::new(&guards);
    let two_children = Configuration {
        active: vec!["p".into(), "a".into(), "b".into()],
        history: Default::default(),
    };
    assert_eq!(
        machine.step(&two_children, &Event::new("go"), &env),
        Err(StepError::Configuration {
            reason: "a compound state without exactly one active child",
            state: Some("p".into()),
        })
    );
    let legal = machine.initial(&env).expect("initial").configuration;
    assert!(machine.step(&legal, &Event::new("go"), &env).is_ok());
}

/// The events of a chart whose first entry runs a raise, a log and three
/// raises, and then completes `p`, in the order the run takes them, after `edit` has changed
/// what the first microstep queues.
fn order_after(edit: fn(&mut Micro)) -> Vec<String> {
    let ir = lower(
        r#"<state id="p" initial="f">
             <final id="f">
               <onentry><raise event="e0"/><log label="l"/><raise event="e1"/><raise event="e2"/><raise event="e3"/></onentry>
             </final>
             <transition event="*"/>
           </state>"#,
        "p",
    );
    let machine = Machine::try_new(&ir).expect("admitted");
    let guards = guards_by_text(|_| true, |_| true);
    let env = Env::new(&guards);
    let mut micro = machine.begin_initial(&env).expect("the run starts");
    edit(&mut micro);
    let mut order = Vec::new();
    while let Some(next) = machine.resume(micro, &[], &env).expect("the step resumes") {
        let event = next.microstep().and_then(|m| m.event.as_ref());
        order.extend(event.map(|e| e.name.to_string()));
        micro = next;
    }
    order
}

/// An event the caller reports between two actions comes after the events of
/// the actions before that place, and before those of the actions after it
/// and a `done.state.<id>` queued there.
#[test]
fn an_event_reported_before_an_action_is_taken_in_its_place() {
    assert_eq!(
        order_after(|_| ()),
        ["e0", "e1", "e2", "e3", "done.state.p"]
    );
    for (order, edit) in [
        (
            ["x", "e0", "e1", "e2", "e3", "done.state.p"],
            (|m| m.raise_before(0, Event::new("x"))) as fn(&mut Micro),
        ),
        (["e0", "x", "e1", "e2", "e3", "done.state.p"], |m| {
            m.raise_before(1, Event::new("x"));
        }),
        // After the log, which queues nothing.
        (["e0", "x", "e1", "e2", "e3", "done.state.p"], |m| {
            m.raise_before(2, Event::new("x"));
        }),
        (["e0", "e1", "x", "e2", "e3", "done.state.p"], |m| {
            m.raise_before(3, Event::new("x"));
        }),
        (["e0", "e1", "e2", "e3", "x", "done.state.p"], |m| {
            m.raise_before(5, Event::new("x"));
        }),
        // Past the list, it is after the last action.
        (["e0", "e1", "e2", "e3", "x", "done.state.p"], |m| {
            m.raise_before(9, Event::new("x"));
        }),
    ] {
        assert_eq!(order_after(edit), order);
    }
    // Two at one place keep the order of the calls.
    assert_eq!(
        order_after(|m| {
            m.raise_before(1, Event::new("x"));
            m.raise_before(1, Event::new("y"));
        }),
        ["e0", "x", "y", "e1", "e2", "e3", "done.state.p"]
    );
}

/// A skipped action queues nothing; every other event stays in its place,
/// the reported ones among them.
#[test]
fn a_skipped_action_takes_only_its_own_event_away() {
    assert_eq!(
        order_after(|m| m.skip(2)),
        ["e0", "e2", "e3", "done.state.p"]
    );
    assert_eq!(
        order_after(|m| m.skip(3)),
        ["e0", "e1", "e3", "done.state.p"]
    );
    // The log queues nothing, and there is no action past the list.
    for edit in [(|m| m.skip(1)) as fn(&mut Micro), |m| m.skip(5)] {
        assert_eq!(order_after(edit), ["e0", "e1", "e2", "e3", "done.state.p"]);
    }
    assert_eq!(
        order_after(|m| {
            m.raise_before(1, Event::new("x"));
            m.skip(0);
        }),
        ["x", "e1", "e2", "e3", "done.state.p"]
    );
}
