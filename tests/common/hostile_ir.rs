//! The hostile resolved charts: each a chart `resolve` writes, with one
//! public field edited so that one rule of `ResolvedChart::check` refuses
//! it, and the refusal that rule gives. The readers of an IR from outside
//! (`from_json`, the interpreter's `Machine::try_new`, the code generator)
//! are tested against the one table.

use scxml::resolve::{DerivedField, HistoryDefaultEntry, HistoryDefaultTargets, IrError, IrTable};
use scxml::{
    Action, ActionId, ActionKind, Domain, EventDescriptor, ExitEntry, GuardId, HistoryDefault,
    HistoryKind, HistoryTarget, Invoke, InvokeId, ResolvedChart, ResolvedState, State, StateId,
    StateKind, Statechart, Transition, TransitionId, resolve,
};

/// Which tier of the check refuses a row.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Tier {
    /// Rules 1 to 9: indices, ids, order, depths, children, kinds, rows,
    /// initial lists in range.
    Structural,
    /// Rules 10 to 14: canonical lists and tables, and the derived fields.
    Full,
}

/// One hostile chart.
#[derive(Debug, Clone)]
pub struct Hostile {
    /// What is wrong with it.
    pub what: &'static str,
    /// The chart.
    pub chart: ResolvedChart,
    /// The refusal of `check`.
    pub refusal: IrError,
    /// The tier whose rule refuses it.
    pub tier: Tier,
}

fn sid(i: usize) -> StateId {
    StateId::new(u32::try_from(i).expect("a position"))
}

fn tid(i: usize) -> TransitionId {
    TransitionId::new(u32::try_from(i).expect("a position"))
}

/// `p` (compound, entered at `a`) holding `a` and `b`, then the final `f`.
/// `a` has an entry action, an invocation with a `<finalize>` action, and
/// the one transition, on `go` to `b` with a guard and an action; the chart
/// has a script. Positions: p 0, a 1, b 2, f 3.
pub fn base() -> ResolvedChart {
    let mut a = State::atomic("a");
    a.on_entry.push(Action::raise("in"));
    let mut invoke = Invoke::new();
    invoke.finalize.push(Action::raise("done"));
    a.invokes.push(invoke);
    a.transitions.push(
        Transition::new("go", "b")
            .with_guard("ready")
            .with_action(Action::raise("out")),
    );
    let p = State::compound("p", "a", vec![a, State::atomic("b")]);
    let mut chart = Statechart::new("p", vec![p, State::final_state("f")]);
    chart.script = Some("setup".into());
    resolve(&chart).expect("the base chart resolves")
}

/// `x` holding `y` holding the atomic `z`: positions 0, 1, 2.
fn nested() -> ResolvedChart {
    let y = State::compound("y", "z", vec![State::atomic("z")]);
    resolve(&Statechart::new(
        "x",
        vec![State::compound("x", "y", vec![y])],
    ))
    .expect("the nested chart resolves")
}

/// A state with no lists, of `kind`, under `parent`, at `depth`.
fn bare(id: &str, kind: StateKind, parent: Option<usize>, depth: u32) -> ResolvedState {
    ResolvedState {
        id: id.into(),
        kind,
        parent: parent.map(sid),
        children: Vec::new(),
        depth,
        initial: Vec::new(),
        default_entry: None,
        initial_action_ids: Vec::new(),
        on_entry_ids: Vec::new(),
        on_exit_ids: Vec::new(),
        transitions: Vec::new(),
        history_default: None,
        datamodel: Default::default(),
        invoke_ids: Vec::new(),
        donedata: Default::default(),
    }
}

/// A chart of `states` alone, entered at the first, with empty tables.
fn of_states(states: Vec<ResolvedState>) -> ResolvedChart {
    let mut chart = base();
    chart.initial = vec![sid(0)];
    chart.states = states;
    chart.transitions.clear();
    chart.guards.clear();
    chart.actions.clear();
    chart.invokes.clear();
    chart.script_id = None;
    chart
}

/// A parent chain of `n` states with true depth fields: each but the last a
/// compound holding the next.
fn chain(n: usize) -> ResolvedChart {
    let states = (0..n)
        .map(|i| {
            let kind = if i + 1 < n {
                StateKind::Compound
            } else {
                StateKind::Atomic
            };
            let depth = u32::try_from(i).expect("a depth");
            let mut s = bare(&format!("s{i}"), kind, i.checked_sub(1), depth);
            if i + 1 < n {
                s.children.push(sid(i + 1));
                s.initial.push(sid(i + 1));
            }
            s
        })
        .collect();
    of_states(states)
}

/// The chart of [`full_base`] before it is resolved: `c` (compound, entered
/// at `x1` and `y1`) holding the parallel `par` of the regions `x` (`x1`,
/// `x2` and the shallow history `hx`, which writes no transition) and `y`
/// (`y1`, `y2`), and the deep history `hp`, whose default enters `x2` and
/// `y2`; then the final `f`, whose entry action is the chart's script.
/// `c` raises `r0` on entry and `x1` on exit; `c` resets on `reset` to `x2`
/// and `y2`; `x1` goes on `go` to `x2` under `g1`, raising `r1`; `x2` goes
/// on `hist` to `hx`; `y1` goes on `done` to `f` under `g2`, sending `ping`
/// to the chart itself. `x1` and `y1` each invoke, `x1`'s with a
/// `<finalize>` action.
pub fn full_base_chart() -> Statechart {
    let mut x1 = State::atomic("x1");
    x1.on_exit.push(Action::raise("r0"));
    x1.transitions.push(
        Transition::new("go", "x2")
            .with_guard("g1")
            .with_action(Action::raise("r1")),
    );
    let mut finalized = Invoke::new();
    finalized.finalize.push(Action::raise("fin"));
    x1.invokes.push(finalized);
    let mut x2 = State::atomic("x2");
    x2.transitions.push(Transition::new("hist", "hx"));
    let x = State::compound(
        "x",
        "x1",
        vec![x1, x2, State::history("hx", HistoryKind::Shallow)],
    );
    let mut y1 = State::atomic("y1");
    y1.transitions.push(
        Transition::new("done", "f")
            .with_guard("g2")
            .with_action(Action::send_to("ping", "#_internal")),
    );
    y1.invokes.push(Invoke::new());
    let y = State::compound("y", "y1", vec![y1, State::atomic("y2")]);
    let mut hp = State::history("hp", HistoryKind::Deep);
    let mut restore = Transition::eventless("x2");
    restore.targets.push("y2".into());
    hp.transitions.push(restore);
    let par = State::parallel("par", vec![x, y, hp]);
    let mut c = State::compound("c", "x1", vec![par]);
    c.initial.push("y1".into());
    c.on_entry.push(Action::raise("r0"));
    let mut reset = Transition::new("reset", "x2");
    reset.targets.push("y2".into());
    c.transitions.push(reset);
    let mut f = State::final_state("f");
    f.on_entry.push(Action::script("setup"));
    let mut chart = Statechart::new("c", vec![c, f]);
    chart.script = Some("setup".into());
    chart
}

/// [`full_base_chart`] resolved. Positions: c 0, par 1, x 2, x1 3, x2 4,
/// hx 5, y 6, y1 7, y2 8, hp 9, f 10; rows: reset 0, go 1, hist 2, done 3.
pub fn full_base() -> ResolvedChart {
    resolve(&full_base_chart()).expect("the full base chart resolves")
}

/// The position of the state `id` of `chart`.
fn at(chart: &ResolvedChart, id: &str) -> usize {
    chart
        .states
        .iter()
        .position(|s| s.id == id)
        .unwrap_or_else(|| panic!("no state {id}"))
}

/// The position of the transition of `chart` on `event`.
fn row(chart: &ResolvedChart, event: &str) -> usize {
    chart
        .transitions
        .iter()
        .position(|t| t.descriptors == [EventDescriptor::Prefix(event.into())])
        .unwrap_or_else(|| panic!("no transition on {event}"))
}

/// The state `id` of `chart`, to edit.
fn state<'c>(chart: &'c mut ResolvedChart, id: &str) -> &'c mut ResolvedState {
    let i = at(chart, id);
    &mut chart.states[i]
}

/// [`full_base_chart`] with `edit` applied, resolved, then with the state
/// `extra` added to the targets and to the entry set of the row on `event`:
/// when `edit` gives that row one target and the extra state comes after
/// every state its entry set holds below it, the entry set is the one the
/// derivation of the full tier builds for the two targets, so that the
/// chart breaks the legal-set rule alone.
fn with_one_more_target(edit: &dyn Fn(&mut Statechart), event: &str, extra: &str) -> ResolvedChart {
    let mut chart = full_base_chart();
    edit(&mut chart);
    let mut ir = resolve(&chart).expect("the edited chart resolves");
    let (k, s) = (row(&ir, event), sid(at(&ir, extra)));
    insert_in_order(&mut ir.transitions[k].targets, s);
    insert_in_order(&mut ir.transitions[k].exit_entry.entry, s);
    ir
}

/// [`full_base`] with the deep history state `hp` defaulting to the region
/// `y` and to `y2`, a state of it, with the stored entry set the full
/// tier derives for them: what the default to `y` alone enters, and `y2`.
fn history_default_with_y2() -> ResolvedChart {
    let mut chart = full_base_chart();
    chart.states[0].children[0].children[2].transitions[0].targets = vec!["y".into()];
    let mut ir = resolve(&chart).expect("the default to the region resolves");
    let y2 = sid(at(&ir, "y2"));
    if let Some(HistoryDefault {
        targets: HistoryDefaultTargets::Written { targets, .. },
        entry: HistoryDefaultEntry::Stored(stored),
    }) = state(&mut ir, "hp").history_default.as_mut()
    {
        insert_in_order(targets, y2);
        insert_in_order(&mut stored.entry, y2);
    }
    ir
}

/// [`full_base`] with the row on `event` naming `targets`, in document
/// order, with the domain at the root and the entry set `entry` and the
/// history target `history` (the history state and its kind): the sets the
/// derivation of the full tier builds for those targets, given here since
/// `resolve` refuses such a list. Each row that uses it names them.
fn with_derived_targets(
    event: &str,
    targets: &[&str],
    entry: &[&str],
    history: (&str, HistoryKind),
) -> ResolvedChart {
    let mut ir = full_base();
    let k = row(&ir, event);
    let ids = |ir: &ResolvedChart, names: &[&str]| -> Vec<StateId> {
        let mut ids: Vec<StateId> = names.iter().map(|id| sid(at(ir, id))).collect();
        ids.sort_unstable_by_key(|s| s.index());
        ids
    };
    let (targets, entry) = (ids(&ir, targets), ids(&ir, entry));
    let history = vec![HistoryTarget {
        state: sid(at(&ir, history.0)),
        kind: history.1,
    }];
    let row = &mut ir.transitions[k];
    row.targets = targets;
    row.exit_entry = ExitEntry {
        domain: Domain::Root,
        entry,
        history,
    };
    ir
}

/// `s` inserted into `list`, which is in document order, in its place.
fn insert_in_order(list: &mut Vec<StateId>, s: StateId) {
    let at = list.partition_point(|e| e.index() < s.index());
    if list.get(at) != Some(&s) {
        list.insert(at, s);
    }
}

/// One chart per rule of each tier that a public field can break, each
/// with the refusal `check` gives it. Every row breaks one rule only.
pub fn hostile() -> Vec<Hostile> {
    let mut rows: Vec<Hostile> = structural()
        .into_iter()
        .map(|(what, chart, refusal)| Hostile {
            what,
            chart,
            refusal,
            tier: Tier::Structural,
        })
        .collect();
    rows.extend(
        full()
            .into_iter()
            .chain(substituted())
            .map(|(what, chart, refusal)| Hostile {
                what,
                chart,
                refusal,
                tier: Tier::Full,
            }),
    );
    rows
}

/// The compound state `w`, whose initial names its history child `hw`,
/// which writes no transition, beside `w1`, a compound state of `w1a` and
/// `w1b`: `hw`'s default enters `w1`, the first child of `w` that is not a
/// history state, and refers to `w1`'s default entry. Positions: w 0, hw 1,
/// w1 2, w1a 3, w1b 4.
pub fn substituted_base() -> ResolvedChart {
    let w1 = State::compound(
        "w1",
        "w1a",
        vec![State::atomic("w1a"), State::atomic("w1b")],
    );
    let w = State::compound(
        "w",
        "hw",
        vec![State::history("hw", HistoryKind::Shallow), w1],
    );
    resolve(&Statechart::new("w", vec![w])).expect("the substituted base resolves")
}

/// The rows of the full tier on [`substituted_base`]: the default of `hw`
/// stored as the set it refers to, and read as its parent's default entry.
fn substituted() -> Vec<(&'static str, ResolvedChart, IrError)> {
    let base = substituted_base();
    let edit = |entry: HistoryDefaultEntry| {
        let mut chart = base.clone();
        if let Some(d) = state(&mut chart, "hw").history_default.as_mut() {
            d.entry = entry;
        }
        chart
    };
    let w1 = at(&base, "w1");
    let of_w1 = base.states[w1]
        .default_entry
        .clone()
        .expect("w1 has a default entry");
    let mut entry = vec![sid(w1)];
    entry.extend(of_w1.entry);
    let expanded = ExitEntry {
        domain: Domain::State(sid(at(&base, "w"))),
        entry,
        history: of_w1.history,
    };
    let refused = IrError::DerivedMismatch {
        field: DerivedField::HistoryDefault,
        state: Some(sid(at(&base, "hw"))),
        transition: None,
    };
    vec![
        (
            "a substituted child stored as its set",
            edit(HistoryDefaultEntry::Stored(expanded)),
            refused.clone(),
        ),
        (
            "a substituted child read as its parent's default",
            edit(HistoryDefaultEntry::ParentsDefault),
            refused,
        ),
    ]
}

/// The rows of the structural tier, on [`base`].
fn structural() -> Vec<(&'static str, ResolvedChart, IrError)> {
    let edit = |f: fn(&mut ResolvedChart)| {
        let mut chart = base();
        f(&mut chart);
        chart
    };
    let unordered = {
        // [A (top, compound, children [A1]), B (top, atomic), A1 (parent A)]
        let mut a = bare("A", StateKind::Compound, None, 0);
        a.children.push(sid(2));
        a.initial.push(sid(2));
        of_states(vec![
            a,
            bare("B", StateKind::Atomic, None, 0),
            bare("A1", StateKind::Atomic, Some(0), 1),
        ])
    };
    let cycle = {
        let mut chart = nested();
        chart.states[0].parent = Some(sid(1));
        chart.states[0].initial = vec![sid(1)];
        chart.states[1].initial = vec![sid(0)];
        chart
    };
    let out_of_range =
        |table, index, state: Option<usize>, transition: Option<usize>| IrError::OutOfRange {
            table,
            index,
            state: state.map(sid),
            transition: transition.map(tid),
        };
    let limit = scxml::DEFAULT_MAX_DEPTH;
    vec![
        (
            "a state whose parent is itself",
            edit(|c| c.states[2].parent = Some(StateId::new(2))),
            IrError::ParentOrder { state: sid(2) },
        ),
        (
            "two compounds that are each other's parent and initial child",
            cycle,
            IrError::ParentOrder { state: sid(0) },
        ),
        (
            "states that are not in pre-order",
            unordered,
            IrError::ParentOrder { state: sid(2) },
        ),
        (
            "a parent chain one state deeper than the depth limit",
            chain(limit + 2),
            IrError::TooDeep {
                state: sid(limit + 1),
                limit,
            },
        ),
        (
            "a depth that is not the parent's plus one",
            edit(|c| c.states[2].depth = 5),
            IrError::Depth { state: sid(2) },
        ),
        (
            "an empty id",
            edit(|c| c.states[3].id = "".into()),
            IrError::EmptyId { state: sid(3) },
        ),
        (
            "an id that holds XML white space",
            edit(|c| c.states[3].id = "f\tg".into()),
            IrError::WhiteSpaceInId { state: sid(3) },
        ),
        (
            "a repeated id",
            edit(|c| c.states[2].id = "a".into()),
            IrError::DuplicateId {
                state: sid(2),
                first: sid(1),
            },
        ),
        (
            "a child its parent does not list",
            edit(|c| c.states[0].children.retain(|&k| k != StateId::new(2))),
            IrError::Children { state: sid(0) },
        ),
        (
            "a listed child that is missing",
            edit(|c| c.states[0].children.push(StateId::new(99))),
            IrError::MissingChild {
                state: sid(0),
                child: StateId::new(99),
            },
        ),
        (
            "a childless compound",
            edit(|c| c.states[2].kind = StateKind::Compound),
            IrError::Kind { state: sid(2) },
        ),
        (
            "a parallel state whose children are history states",
            edit(|c| {
                c.states[0].kind = StateKind::Parallel;
                c.states[1].kind = StateKind::History(HistoryKind::Shallow);
                c.states[2].kind = StateKind::History(HistoryKind::Shallow);
            }),
            IrError::Kind { state: sid(0) },
        ),
        (
            "a state whose transitions are not its rows",
            edit(|c| c.states[1].transitions.clear()),
            IrError::OwnTransitions { state: sid(1) },
        ),
        (
            "a final state listing a transition",
            edit(|c| c.states[1].kind = StateKind::Final),
            IrError::TransitionsNotAllowed { state: sid(1) },
        ),
        (
            "a dangling initial",
            edit(|c| c.states[0].initial = vec![StateId::new(99)]),
            IrError::Initial {
                state: Some(sid(0)),
            },
        ),
        (
            "an empty chart initial",
            edit(|c| c.initial.clear()),
            IrError::Initial { state: None },
        ),
        (
            "a guard id beyond its table",
            edit(|c| c.transitions[0].guard_id = Some(GuardId::new(7))),
            out_of_range(IrTable::Guards, 7, None, Some(0)),
        ),
        (
            "a target beyond the states",
            edit(|c| c.transitions[0].targets = vec![StateId::new(50)]),
            out_of_range(IrTable::States, 50, None, Some(0)),
        ),
        (
            "an entry id beyond the states",
            edit(|c| c.transitions[0].exit_entry.entry.push(StateId::new(51))),
            out_of_range(IrTable::States, 51, None, Some(0)),
        ),
        (
            "an action id beyond its table",
            edit(|c| c.states[1].on_entry_ids.push(ActionId::new(60))),
            out_of_range(IrTable::Actions, 60, Some(1), None),
        ),
        (
            "an invoke id beyond its table",
            edit(|c| c.states[1].invoke_ids.push(InvokeId::new(70))),
            out_of_range(IrTable::Invokes, 70, Some(1), None),
        ),
        (
            "a transition id beyond its table",
            edit(|c| c.states[2].transitions.push(TransitionId::new(80))),
            out_of_range(IrTable::Transitions, 80, Some(2), None),
        ),
        (
            "a finalize action id beyond its table",
            edit(|c| c.invokes[0].finalize_ids.push(ActionId::new(61))),
            out_of_range(IrTable::Actions, 61, None, None),
        ),
        (
            "a script id beyond its table",
            edit(|c| c.script_id = Some(ActionId::new(62))),
            out_of_range(IrTable::Actions, 62, None, None),
        ),
        (
            "a source beyond the states",
            edit(|c| c.transitions[0].source = StateId::new(90)),
            out_of_range(IrTable::States, 90, None, Some(0)),
        ),
        (
            "a parent beyond the states",
            edit(|c| c.states[2].parent = Some(StateId::new(91))),
            out_of_range(IrTable::States, 91, Some(2), None),
        ),
    ]
}

/// The row of the tables' rule whose action table holds an action nested
/// past [`MAX_ACTION_DEPTH`](scxml::MAX_ACTION_DEPTH): the check refuses it
/// before it hashes an action, and the JSON readers refuse its document for
/// its action nesting before the check.
pub const NESTED_PAST_THE_BOUND: &str = "an action nested past the bound";

/// The rows of the full tier, on [`full_base`].
fn full() -> Vec<(&'static str, ResolvedChart, IrError)> {
    let base = full_base();
    let edit = |f: &dyn Fn(&mut ResolvedChart)| {
        let mut chart = base.clone();
        f(&mut chart);
        chart
    };
    let s = |id: &str| Some(sid(at(&base, id)));
    let t = |event: &str| Some(tid(row(&base, event)));
    let derived = |field, state, transition| IrError::DerivedMismatch {
        field,
        state,
        transition,
    };
    vec![
        (
            "an initial list out of order",
            edit(&|c| state(c, "c").initial.reverse()),
            IrError::Initial { state: s("c") },
        ),
        (
            "an initial that is not a descendant",
            edit(&|c| {
                let y1 = sid(at(c, "y1"));
                state(c, "x").initial = vec![y1];
            }),
            IrError::Initial { state: s("x") },
        ),
        (
            "targets out of order",
            edit(&|c| {
                let reset = row(c, "reset");
                c.transitions[reset].targets.reverse();
            }),
            IrError::TargetsNotCanonical {
                transition: tid(row(&base, "reset")),
            },
        ),
        (
            "rows out of document order",
            edit(&|c| {
                let (go, done) = (row(c, "go"), row(c, "done"));
                c.transitions.swap(go, done);
                for t in c.states.iter_mut().flat_map(|s| s.transitions.iter_mut()) {
                    if t.index() == go {
                        *t = tid(done);
                    } else if t.index() == done {
                        *t = tid(go);
                    }
                }
            }),
            IrError::RowOrder {
                transition: tid(row(&base, "hist")),
            },
        ),
        (
            "a history default's targets out of order",
            edit(&|c| {
                if let Some(HistoryDefault {
                    targets: HistoryDefaultTargets::Written { targets, .. },
                    ..
                }) = state(c, "hp").history_default.as_mut()
                {
                    targets.reverse();
                }
            }),
            derived(DerivedField::HistoryDefault, s("hp"), None),
        ),
        (
            "an event list out of order",
            edit(&|c| c.events.swap(0, 1)),
            IrError::EventsNotCanonical,
        ),
        (
            "a descriptor list that is not canonical",
            edit(&|c| {
                let go = row(c, "go");
                c.transitions[go].descriptors = vec![EventDescriptor::Prefix("go.".into())];
            }),
            IrError::EventsNotCanonical,
        ),
        (
            "internal events without a raised name",
            edit(&|c| c.internal_events.retain(|e| e != "r1")),
            IrError::EventsNotCanonical,
        ),
        (
            "a guard table out of first-use order",
            edit(&|c| {
                c.guards.swap(0, 1);
                for t in &mut c.transitions {
                    t.guard_id = t.guard_id.map(|g| GuardId::new(1 - g.index() as u32));
                }
            }),
            IrError::TablesNotCanonical,
        ),
        (
            "an action written twice in the table",
            edit(&|c| {
                let script = c.script_id.expect("the chart has a script");
                let copy = c.actions[script.index()].clone();
                c.script_id = Some(ActionId::new(c.actions.len() as u32));
                c.actions.push(copy);
            }),
            IrError::TablesNotCanonical,
        ),
        (
            "invocation ids out of order",
            edit(&|c| {
                state(c, "x1").invoke_ids = vec![InvokeId::new(1)];
                state(c, "y1").invoke_ids = vec![InvokeId::new(0)];
                c.invokes.swap(0, 1);
            }),
            IrError::TablesNotCanonical,
        ),
        (
            "an entry naming two siblings",
            edit(&|c| {
                let (go, x1) = (row(c, "go"), sid(at(c, "x1")));
                c.transitions[go].exit_entry.entry.insert(0, x1);
            }),
            derived(DerivedField::Entry, None, t("go")),
        ),
        (
            "a domain that is not an ancestor",
            edit(&|c| {
                let (go, y) = (row(c, "go"), sid(at(c, "y")));
                c.transitions[go].exit_entry.domain = Domain::State(y);
            }),
            derived(DerivedField::Domain, None, t("go")),
        ),
        (
            "a history list that misses a history target",
            edit(&|c| {
                let hist = row(c, "hist");
                c.transitions[hist].exit_entry.history.clear();
            }),
            derived(DerivedField::History, None, t("hist")),
        ),
        (
            "a history state without a default",
            edit(&|c| state(c, "hx").history_default = None),
            derived(DerivedField::HistoryDefault, s("hx"), None),
        ),
        (
            "a history default whose entry is not fresh",
            edit(&|c| {
                if let Some(HistoryDefault {
                    entry: HistoryDefaultEntry::Stored(stored),
                    ..
                }) = state(c, "hp").history_default.as_mut()
                {
                    stored.entry.pop();
                }
            }),
            derived(DerivedField::HistoryDefault, s("hp"), None),
        ),
        (
            "a history default that copies its parent's default entry",
            edit(&|c| {
                let copy = state(c, "x").default_entry.clone().expect("x has one");
                if let Some(d) = state(c, "hx").history_default.as_mut() {
                    d.entry = HistoryDefaultEntry::Stored(copy);
                }
            }),
            derived(DerivedField::HistoryDefault, s("hx"), None),
        ),
        (
            "a written default read as its parent's default",
            edit(&|c| {
                if let Some(d) = state(c, "hp").history_default.as_mut() {
                    d.targets = HistoryDefaultTargets::ParentsDefault;
                }
            }),
            derived(DerivedField::HistoryDefault, s("hp"), None),
        ),
        (
            "a parent's default read as a substituted child",
            edit(&|c| {
                if let Some(d) = state(c, "hx").history_default.as_mut() {
                    d.entry = HistoryDefaultEntry::SubstitutedChild;
                }
            }),
            derived(DerivedField::HistoryDefault, s("hx"), None),
        ),
        (
            "a state's default entry that is not fresh",
            edit(&|c| {
                let x2 = sid(at(c, "x2"));
                if let Some(e) = state(c, "x").default_entry.as_mut() {
                    e.entry = vec![x2];
                }
            }),
            derived(DerivedField::Entry, s("x"), None),
        ),
        (
            "an initial entry that is not fresh",
            edit(&|c| {
                c.initial_entry.entry.pop();
            }),
            derived(DerivedField::InitialEntry, None, None),
        ),
        (
            "a domain through history where none belongs",
            edit(&|c| {
                let (go, x) = (row(c, "go"), sid(at(c, "x")));
                c.transitions[go].exit_entry.domain = Domain::ThroughHistory { upper: Some(x) };
            }),
            derived(DerivedField::Domain, None, t("go")),
        ),
        (
            "a transition's targets naming a parallel state beside a state of one of its regions",
            with_one_more_target(
                &|chart| chart.states[0].transitions[0].targets = vec!["par".into()],
                "reset",
                "y2",
            ),
            IrError::IllegalSet {
                state: None,
                transition: t("reset"),
                first: sid(at(&base, "par")),
                second: sid(at(&base, "y2")),
            },
        ),
        (
            "a transition's targets naming two states of one region",
            with_one_more_target(
                &|chart| chart.states[0].transitions[0].targets = vec!["x1".into()],
                "reset",
                "x2",
            ),
            IrError::IllegalSet {
                state: None,
                transition: t("reset"),
                first: sid(at(&base, "x1")),
                second: sid(at(&base, "x2")),
            },
        ),
        (
            "an initial list naming a parallel state beside a state of one of its regions",
            edit(&|c| {
                let (par, y1) = (sid(at(c, "par")), sid(at(c, "y1")));
                state(c, "c").initial = vec![par, y1];
            }),
            IrError::IllegalSet {
                state: s("c"),
                transition: None,
                first: sid(at(&base, "par")),
                second: sid(at(&base, "y1")),
            },
        ),
        (
            "the chart's initial list naming a state beside its descendant",
            edit(&|c| {
                let (top, x1) = (sid(at(c, "c")), sid(at(c, "x1")));
                c.initial = vec![top, x1];
            }),
            IrError::IllegalSet {
                state: None,
                transition: None,
                first: sid(at(&base, "c")),
                second: sid(at(&base, "x1")),
            },
        ),
        (
            "a history default naming a region beside a state of it",
            history_default_with_y2(),
            IrError::IllegalSet {
                state: s("hp"),
                transition: None,
                first: sid(at(&base, "y")),
                second: sid(at(&base, "y2")),
            },
        ),
        (
            "a transition's targets naming a shallow history state beside a child of its \
             compound parent that has another",
            with_derived_targets(
                "reset",
                &["x1", "hx"],
                &["c", "par", "x", "x1", "hx", "y", "y1"],
                ("hx", HistoryKind::Shallow),
            ),
            IrError::IllegalSet {
                state: None,
                transition: t("reset"),
                first: sid(at(&base, "x1")),
                second: sid(at(&base, "hx")),
            },
        ),
        (
            "a transition's targets naming a deep history state beside a state of a region of \
             its parent with a second state",
            with_derived_targets(
                "reset",
                &["y2", "hp"],
                &["c", "par", "y", "y2", "hp"],
                ("hp", HistoryKind::Deep),
            ),
            IrError::IllegalSet {
                state: None,
                transition: t("reset"),
                first: sid(at(&base, "y2")),
                second: sid(at(&base, "hp")),
            },
        ),
        (
            "a transition's targets naming a history state beside a state its parent cannot \
             stand beside",
            with_derived_targets(
                "reset",
                &["hx", "f"],
                &["c", "par", "x", "hx", "y", "y1", "f"],
                ("hx", HistoryKind::Shallow),
            ),
            IrError::IllegalSet {
                state: None,
                transition: t("reset"),
                first: sid(at(&base, "hx")),
                second: sid(at(&base, "f")),
            },
        ),
        (
            NESTED_PAST_THE_BOUND,
            edit(&|c| {
                let mut action = Action::raise("deep");
                for _ in 0..=scxml::MAX_ACTION_DEPTH {
                    action = Action {
                        kind: ActionKind::Foreach {
                            array: "xs".into(),
                            item: "x".into(),
                            index: None,
                            actions: vec![action],
                        },
                    };
                }
                c.actions.push(action);
            }),
            IrError::TablesNotCanonical,
        ),
    ]
}
