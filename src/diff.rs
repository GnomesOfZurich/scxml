//! Structural comparison of two statecharts.
//!
//! Produces a list of differences between two statecharts, useful for:
//! - Reviewing changes before saving an edited SCXML
//! - Validating that a roundtrip (parse → export → parse) is lossless
//! - Comparing compiled output against expected definitions

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use compact_str::CompactString;

use crate::model::statechart::Extension;
use crate::model::{
    Action, ActionKind, DataItem, DoneData, ElseIf, Invoke, InvokeData, SendMessage, State,
    StateKind, Statechart, Transition,
};

/// A single difference between two statecharts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Difference {
    /// Where the difference lies (e.g. `states.review.transitions[1].guard`).
    pub path: DiffPath,
    /// What changed.
    pub kind: DiffKind,
}

/// Where a difference lies: a list of [`Segment`]s from the chart down,
/// whose [`Display`](fmt::Display) writes the path as text.
///
/// A field name is written after a `.` ([`Segment::Field`]), a position as
/// `[n]` ([`Segment::Index`]). The id of a state or a data item
/// ([`Segment::Id`]) that is not empty and holds none of `.`, `[`, `]`, `"`
/// and `\` is written after a `.` as it is; any other id is written as
/// `["..."]`, quoted and escaped as a Rust string literal (`states["a.b"]`).
/// The second and later data items, or sibling states, with one id are
/// told apart by position ([`Segment::Nth`]): `datamodel.x[1]`,
/// `states.a[1]`. Two different elements never share a path: a position
/// names the same place in both charts, except in the `transitions` of a
/// state whose transition count differs, where a removed transition is at
/// `transitions.old[n]` ([`Segment::Old`]), its place in the old chart, and
/// an added one at `transitions.new[n]` ([`Segment::New`]), its place in
/// the new chart. A path that ends at a list (`datamodel`, the `children`
/// or the `transitions` of a state) names a change in the order of that
/// list.
///
/// A difference is reported at the deepest path where it lies, the field
/// names being those of the model. An initial list is compared by position
/// (`initial[i]`, `states.p.initial[i]`); when both of the chart's lists
/// are empty and the states they enter by default differ, one entry stands
/// at `initial`. Two actions at one position of one kind are compared field
/// by field: `.event` of a raise; `.message` of a send when one sends an
/// event and the other content, else its `.event`, `.namelist` and
/// `.params[k]`, or its `.content`, and its `.target`, `.send_type`, `.id`
/// and `.delay`; `.location` and `.value` of an assign; `.label` and
/// `.expr` of a log; `.sendid` of a cancel; `.cond`, `.actions[j]`,
/// `.else_ifs[k].cond`, `.else_ifs[k].actions[j]` and `.else_actions[j]` of
/// an `if`, an `else` added or removed at `.else_actions`; `.array`,
/// `.item`, `.index` and `.actions[j]` of a `foreach`; `.content` of a
/// script; `.name` and `.params` of a custom action. Two actions of two
/// kinds are one entry at the action's path. Two invocations at one
/// position are compared at `invokes[i].id`, `.invoke_type`, `.source`,
/// `.autoforward`, `.data` (`.data.namelist` or `.data.params[k]` when both
/// pass data the same way) and `.finalize[j]`, as actions. A state's done
/// data is compared at `donedata.params[k]` or `donedata.content`, or as
/// one entry at `donedata` when one holds params and the other content.
/// Extension attributes are compared by position at `extensions[i]`.
///
/// The text keeps every path unique: a raw id holds no `.`, `[` or `]`, so
/// it ends where the next segment starts, and a quoted id is the `Debug`
/// form of the string, which escapes `"` and `\` and so ends at the first
/// unescaped `"`. A field name never stands where an id stands: ids follow
/// only `states`, `children` and `datamodel`, and the entry for the order
/// of a list is at the list's own path.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct DiffPath {
    segments: Vec<Segment>,
}

impl DiffPath {
    /// The segments of the path, from the chart down.
    pub fn segments(&self) -> &[Segment] {
        &self.segments
    }
}

/// One segment of a [`DiffPath`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Segment {
    /// A field of the model, written after a `.`, or alone at the start of
    /// a path.
    Field(&'static str),
    /// The id of a state or a data item, the first with that id in its
    /// list: `.id`, or `["id"]` for an id the text cannot hold raw.
    Id(CompactString),
    /// The state or data item at position `k` (from 1) among those with
    /// this id in its list, the first being [`Segment::Id`]: `.id[k]`.
    Nth(CompactString, usize),
    /// A position in a list: `[n]`.
    Index(usize),
    /// A transition of the old chart without an equal partner in the new
    /// one, at its position in the old chart's list: `.old[n]`.
    Old(usize),
    /// A transition of the new chart without an equal partner in the old
    /// one, at its position in the new chart's list: `.new[n]`.
    New(usize),
}

impl fmt::Display for DiffPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, segment) in self.segments.iter().enumerate() {
            match segment {
                Segment::Field(name) => {
                    if i > 0 {
                        f.write_str(".")?;
                    }
                    f.write_str(name)?;
                }
                Segment::Id(id) => write_id(f, id)?,
                Segment::Nth(id, k) => {
                    write_id(f, id)?;
                    write!(f, "[{k}]")?;
                }
                Segment::Index(n) => write!(f, "[{n}]")?,
                Segment::Old(n) => write!(f, ".old[{n}]")?,
                Segment::New(n) => write!(f, ".new[{n}]")?,
            }
        }
        Ok(())
    }
}

/// An id as a path writes it: after a `.` when it is not empty and holds
/// none of `.`, `[`, `]`, `"` and `\`, else quoted as a Rust string literal
/// between `[` and `]`.
fn write_id(f: &mut fmt::Formatter<'_>, id: &str) -> fmt::Result {
    if !id.is_empty() && !id.contains(['.', '[', ']', '"', '\\']) {
        write!(f, ".{id}")
    } else {
        write!(f, "[{id:?}]")
    }
}

/// The type of difference.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiffKind {
    /// A value changed from `old` to `new`.
    Changed {
        /// The old value.
        old: String,
        /// The new value.
        new: String,
    },
    /// An element was added.
    Added {
        /// Description of the added element.
        value: String,
    },
    /// An element was removed.
    Removed {
        /// Description of the removed element.
        value: String,
    },
}

/// One segment of a path as the comparison holds it, the id borrowed from
/// the chart (see [`Segment`]).
#[derive(Debug, Clone, Copy)]
enum Seg<'a> {
    /// A field name.
    Field(&'static str),
    /// The id of the first state or data item with it in its list.
    Id(&'a str),
    /// The k-th state or data item with this id in its list, from 1.
    Nth(&'a str, usize),
    /// A position in a list.
    Index(usize),
    /// A removed transition, at its position in the old chart.
    Old(usize),
    /// An added transition, at its position in the new chart.
    New(usize),
}

impl Seg<'_> {
    /// The segment a reported path holds.
    fn segment(self) -> Segment {
        match self {
            Seg::Field(name) => Segment::Field(name),
            Seg::Id(id) => Segment::Id(id.into()),
            Seg::Nth(id, k) => Segment::Nth(id.into(), k),
            Seg::Index(n) => Segment::Index(n),
            Seg::Old(n) => Segment::Old(n),
            Seg::New(n) => Segment::New(n),
        }
    }
}

/// The paths of one comparison, as a tree of segments: each node names the
/// node it extends. A node costs one step to make, and a path is built only
/// for a difference that is reported, in steps of its length, so the
/// segments `diff` builds are the segments of the paths it reports.
struct Paths<'a> {
    nodes: Vec<(usize, Seg<'a>)>,
}

/// The node every path starts from; it writes nothing.
const ROOT: usize = 0;

impl<'a> Paths<'a> {
    fn new() -> Self {
        Self {
            nodes: vec![(ROOT, Seg::Field(""))],
        }
    }

    /// The node of the path of `parent` followed by `seg`.
    fn at(&mut self, parent: usize, seg: Seg<'a>) -> usize {
        self.nodes.push((parent, seg));
        self.nodes.len() - 1
    }

    /// The path of `node` followed by `tail`.
    fn write(&self, node: usize, tail: &[Seg<'a>]) -> DiffPath {
        let mut segments: Vec<Segment> = Vec::new();
        let mut at = node;
        while at != ROOT {
            let (parent, seg) = self.nodes[at];
            segments.push(seg.segment());
            at = parent;
        }
        segments.reverse();
        segments.extend(tail.iter().map(|seg| seg.segment()));
        note_path_segments(segments.len());
        DiffPath { segments }
    }
}

/// What one comparison has found so far, and the paths it reports them at.
struct Found<'a> {
    paths: Paths<'a>,
    diffs: Vec<Difference>,
}

impl<'a> Found<'a> {
    /// A difference at the path of `node` followed by `tail`.
    fn push(&mut self, node: usize, tail: &[Seg<'a>], kind: DiffKind) {
        let path = self.paths.write(node, tail);
        self.diffs.push(Difference { path, kind });
    }

    /// A `Changed` entry when two displayed values differ.
    fn changed<T: PartialEq + std::fmt::Display + ?Sized>(
        &mut self,
        node: usize,
        tail: &[Seg<'a>],
        a: &T,
        b: &T,
    ) {
        if a != b {
            let kind = DiffKind::Changed {
                old: a.to_string(),
                new: b.to_string(),
            };
            self.push(node, tail, kind);
        }
    }

    /// A `Changed` entry, shown through `Debug`, when two values differ.
    fn changed_debug<T: PartialEq + std::fmt::Debug>(
        &mut self,
        node: usize,
        tail: &[Seg<'a>],
        a: &T,
        b: &T,
    ) {
        if a != b {
            let kind = DiffKind::Changed {
                old: format!("{a:?}"),
                new: format!("{b:?}"),
            };
            self.push(node, tail, kind);
        }
    }
}

/// Compare two statecharts and return all structural differences.
///
/// Every field of the model is compared: the chart's initial, name,
/// binding, version, namespace and data items; per state its kind,
/// initial, entry and exit actions (by position) and transitions; per
/// transition its event, guard, targets, type, actions, delay, quorum and
/// place among the children; and the extension attributes of the chart, of
/// each state and of each transition, by position at `extensions[i]`.
///
/// `children_before` is compared by the place it gives, so two counts that
/// place a transition alike are equal: a count above the number of children
/// counts as that number, and a transition stands no earlier than the one
/// written before it. Two equal places are different where the children
/// before them are, history states aside: a transition taken with one of a
/// state below its source runs its content before or after that one's by
/// which of the children it stands after.
///
/// States are matched by ID (semantic diff), not by array
/// position; sibling states with one id, which only a chart that skips
/// validation holds, are matched in turn, the k-th with the k-th. The order
/// of the children that are not history states is reported where the
/// standard gives it a meaning: for a compound state without an explicit
/// initial, whose first such child is its default entry, for one whose
/// initial names a history state while a history child writes no
/// transition, whose default is then the first such child, and for a
/// parallel state, whose regions are entered and exited and whose
/// conflicting transitions are chosen in document order. The order of the
/// history children is reported where the defaults of two or more run
/// actions, which run in document order. The k-th data item with an id
/// is matched with the k-th with that id on the other side, and their order
/// is reported, since under early binding it is the order in which they are
/// initialised. When a state's transition count differs, each transition
/// without an equal partner on the other side is reported as added (at
/// `<state>.transitions.new[k]`) or removed (at `<state>.transitions.old[j]`),
/// with a description of its content and its place, a transition that is
/// equal but for its place being both, and a change in the order of
/// the transitions kept on both sides, which is their priority, is reported
/// at `<state>.transitions`. The pairing takes time linear in the number of
/// transitions.
///
/// The states of both charts are compared at every depth, on a stack of
/// matched pairs of its own, never by recursion: a state's own differences
/// come first, then those of its children, children by id. Actions and
/// invocations are compared, and described, on a stack of their own too,
/// and each difference is reported at the deepest path where it lies (see
/// [`DiffPath`]). A path is built only for a difference that is
/// reported, so the comparison takes time linear in the states,
/// transitions and actions compared and in the length of the paths
/// reported. Nothing recurses once per level of states or of actions: when
/// the transition counts of two states differ, the transitions are paired
/// by their descriptions, written on a stack of their own, and each pair is
/// confirmed by a comparison that walks the actions of both on a stack of
/// its own too.
/// Returns an empty vec if the charts are structurally equivalent.
///
/// ```rust
/// # #[cfg(feature = "xml")]
/// # {
/// use scxml::{parse_xml};
/// use scxml::diff::diff;
///
/// let xml_a = r#"
///     <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
///         <state id="a"><transition event="go" target="b"/></state>
///         <final id="b"/>
///     </scxml>
/// "#;
/// let xml_b = r#"
///     <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
///         <state id="a"><transition event="go" target="b" cond="ready"/></state>
///         <final id="b"/>
///     </scxml>
/// "#;
/// let a = parse_xml(xml_a).unwrap();
/// let b = parse_xml(xml_b).unwrap();
/// let diffs = diff(&a, &b);
/// assert!(!diffs.is_empty());
/// assert!(diffs.iter().any(|d| d.path.to_string().contains("guard")));
/// # }
/// ```
pub fn diff(a: &Statechart, b: &Statechart) -> Vec<Difference> {
    // Every field is named, so a field added to the model fails to compile
    // here until the comparison handles it.
    let Statechart {
        name,
        initial,
        states,
        datamodel,
        binding,
        version,
        xmlns,
        script,
        datamodel_language,
        extensions,
    } = a;
    let mut found = Found {
        paths: Paths::new(),
        diffs: Vec::new(),
    };

    // The ids each chart enters first: the declared lists, and when both
    // are empty, the first top-level states they default to.
    let (entry_a, entry_b) = (
        crate::resolve::chart_default_entry(a),
        crate::resolve::chart_default_entry(b),
    );
    let initial_path = [Seg::Field("initial")];
    if initial != &b.initial {
        let list = found.paths.at(ROOT, Seg::Field("initial"));
        diff_ids(initial, &b.initial, list, &mut found);
    } else if entry_a != entry_b {
        found.changed(ROOT, &initial_path, &entry_a.join(" "), &entry_b.join(" "));
    }
    found.changed_debug(ROOT, &[Seg::Field("name")], name, &b.name);
    found.changed_debug(ROOT, &[Seg::Field("binding")], binding, &b.binding);
    found.changed(ROOT, &[Seg::Field("version")], version, &b.version);
    found.changed(ROOT, &[Seg::Field("xmlns")], xmlns, &b.xmlns);
    found.changed_debug(ROOT, &[Seg::Field("script")], script, &b.script);
    found.changed_debug(
        ROOT,
        &[Seg::Field("datamodel_language")],
        datamodel_language,
        &b.datamodel_language,
    );
    diff_extensions(ROOT, extensions, &b.extensions, &mut found);
    let chart_data = found.paths.at(ROOT, Seg::Field("datamodel"));
    diff_data(chart_data, &datamodel.items, &b.datamodel.items, &mut found);

    // The states, on a stack of levels: each level is the list of the
    // matched pairs, removals and additions of one list of children, in the
    // order they are reported. A pair reports its own differences and then
    // pushes the level of its children, so a state's subtree is reported in
    // full before the next item of its level, as a recursion would.
    let histories: BTreeSet<&str> = a
        .iter_all_states()
        .filter(|s| is_history(s))
        .map(|s| s.id.as_str())
        .collect();
    let top = found.paths.at(ROOT, Seg::Field("states"));
    let mut levels = vec![level(states, &b.states, top, &mut found.paths).into_iter()];
    while let Some(items) = levels.last_mut() {
        match items.next() {
            None => {
                levels.pop();
            }
            Some(Item::Pair(state_a, state_b, node)) => {
                diff_state(state_a, state_b, node, &histories, &mut found);
                let children = found.paths.at(node, Seg::Field("children"));
                let next = level(
                    &state_a.children,
                    &state_b.children,
                    children,
                    &mut found.paths,
                );
                levels.push(next.into_iter());
            }
            Some(Item::Removed(node, id)) => found.push(
                node,
                &[],
                DiffKind::Removed {
                    value: id.to_string(),
                },
            ),
            Some(Item::Added(node, id)) => found.push(
                node,
                &[],
                DiffKind::Added {
                    value: id.to_string(),
                },
            ),
        }
    }

    found.diffs
}

/// One entry of a list of children compared: a pair of states matched by
/// id, or a state on one side only, each with the node of its path.
enum Item<'a> {
    Pair(&'a State, &'a State, usize),
    Removed(usize, &'a str),
    Added(usize, &'a str),
}

/// The entries of two lists of sibling states, at the list `prefix`, in the
/// order they are reported: by id, the k-th state with an id matched with
/// the k-th with that id on the other side or removed, then the states
/// added. The standard makes ids unique, but a chart that skips validation
/// may repeat one among siblings: matching the k-th with the k-th, as data
/// items are, leaves no state out of the comparison.
fn level<'a>(
    a: &'a [State],
    b: &'a [State],
    prefix: usize,
    paths: &mut Paths<'a>,
) -> Vec<Item<'a>> {
    let (a_ids, b_ids) = (by_id(a, |s| &s.id), by_id(b, |s| &s.id));
    let mut items = Vec::new();
    for (&id, a_list) in &a_ids {
        let b_list = b_ids.get(id).map_or(&[][..], Vec::as_slice);
        for (k, &i) in a_list.iter().enumerate() {
            let node = nth(paths, prefix, id, k);
            items.push(match b_list.get(k) {
                Some(&j) => Item::Pair(&a[i], &b[j], node),
                None => Item::Removed(node, id),
            });
        }
    }
    for (&id, b_list) in &b_ids {
        let known = a_ids.get(id).map_or(0, Vec::len);
        for k in known..b_list.len() {
            let node = nth(paths, prefix, id, k);
            items.push(Item::Added(node, id));
        }
    }
    items
}

/// The node of the k-th element with id `id` in the list at `prefix`:
/// `<prefix>.<id>` for the first, `<prefix>.<id>[k]` from the second on.
fn nth<'a>(paths: &mut Paths<'a>, prefix: usize, id: &'a str, k: usize) -> usize {
    if k == 0 {
        paths.at(prefix, Seg::Id(id))
    } else {
        paths.at(prefix, Seg::Nth(id, k))
    }
}

/// Data items of the data model at `prefix` (`datamodel` for the chart's,
/// `states.<id>.datamodel` for a state's). The k-th item with an id on one
/// side is matched with the k-th item with that id on the other; its path is
/// `<prefix>.<id>`, and `<prefix>.<id>[k]` from the second item with the id
/// on. Under early binding the items are created and assigned in document
/// order, so when the matched items stand in another order on the two sides,
/// a `Changed` entry at `<prefix>` lists the ids of each side in order. An
/// added or removed item names its position in its own list, so an item
/// added before the others is told from one added after them.
fn diff_data<'a>(prefix: usize, a: &'a [DataItem], b: &'a [DataItem], found: &mut Found<'a>) {
    let (a_ids, b_ids) = (by_id(a, |d| &d.id), by_id(b, |d| &d.id));
    // For each item of `a`, the position of its partner in `b`.
    let mut partner: Vec<Option<usize>> = vec![None; a.len()];
    for (&id, a_list) in &a_ids {
        let b_list = b_ids.get(id).map_or(&[][..], Vec::as_slice);
        for (k, &i) in a_list.iter().enumerate() {
            let node = nth(&mut found.paths, prefix, id, k);
            match b_list.get(k) {
                Some(&j) => {
                    partner[i] = Some(j);
                    let DataItem { id: _, value } = &a[i];
                    found.changed_debug(node, &[Seg::Field("value")], value, &b[j].value);
                }
                None => found.push(
                    node,
                    &[],
                    DiffKind::Removed {
                        value: describe_data(&a[i], i),
                    },
                ),
            }
        }
    }
    for (&id, b_list) in &b_ids {
        let known = a_ids.get(id).map_or(0, Vec::len);
        for (k, &j) in b_list.iter().enumerate().skip(known) {
            let node = nth(&mut found.paths, prefix, id, k);
            found.push(
                node,
                &[],
                DiffKind::Added {
                    value: describe_data(&b[j], j),
                },
            );
        }
    }
    if !rising(partner.iter().flatten().copied()) {
        let ids = |items: &[DataItem]| -> String {
            let ids: Vec<String> = items.iter().map(|d| format!("{:?}", d.id)).collect();
            ids.join(", ")
        };
        found.push(
            prefix,
            &[],
            DiffKind::Changed {
                old: ids(a),
                new: ids(b),
            },
        );
    }
}

/// The positions of the elements with each id, in order.
fn by_id<T>(items: &[T], id: impl Fn(&T) -> &str) -> BTreeMap<&str, Vec<usize>> {
    let mut map: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (i, item) in items.iter().enumerate() {
        map.entry(id(item)).or_default().push(i);
    }
    map
}

/// Whether a sequence of positions rises strictly: the matched elements keep
/// their order.
fn rising(positions: impl Iterator<Item = usize>) -> bool {
    let mut last = None;
    for p in positions {
        if last.is_some_and(|l| l >= p) {
            return false;
        }
        last = Some(p);
    }
    true
}

/// A data item and its position in its list: an item added or removed
/// changes the order of initialisation according to where it stands.
fn describe_data(item: &DataItem, position: usize) -> String {
    let DataItem { id, value } = item;
    format!("data {id:?} at {position} value={value:?}")
}

/// The differences of two states matched by id, at the path of `node`,
/// but those of their children, which the caller compares next. `histories`
/// holds the ids of the first chart's history states.
fn diff_state<'a>(
    a: &'a State,
    b: &'a State,
    node: usize,
    histories: &BTreeSet<&str>,
    found: &mut Found<'a>,
) {
    let State {
        id: _,
        kind,
        transitions,
        on_entry,
        on_exit,
        children: _,
        initial,
        initial_actions,
        invokes,
        datamodel,
        donedata,
        extensions,
    } = a;
    found.changed_debug(node, &[Seg::Field("kind")], kind, &b.kind);
    diff_extensions(node, extensions, &b.extensions, found);
    diff_donedata(donedata, &b.donedata, node, found);
    let list = found.paths.at(node, Seg::Field("initial"));
    diff_ids(initial, &b.initial, list, found);
    for (field, x, y) in [
        ("on_entry", on_entry, &b.on_entry),
        ("initial_actions", initial_actions, &b.initial_actions),
        ("on_exit", on_exit, &b.on_exit),
    ] {
        let list = found.paths.at(node, Seg::Field(field));
        compare(Step::Actions(x, y, list), found);
    }
    let list = found.paths.at(node, Seg::Field("invokes"));
    compare(Step::Invokes(invokes, &b.invokes, list), found);
    let data = found.paths.at(node, Seg::Field("datamodel"));
    diff_data(data, &datamodel.items, &b.datamodel.items, found);
    let crossed = crossed(a, b);
    diff_transitions(
        (transitions, &places(a, &crossed, true)),
        (&b.transitions, &places(b, &crossed, false)),
        node,
        found,
    );

    // Children are matched by id, so their order is not compared, except
    // where the standard gives it a meaning: a compound state without an
    // explicit initial enters its first child that is not a history state,
    // and so does a history child without a transition when the initial
    // names a history state; and a parallel state enters and exits its
    // regions, and selects among their conflicting transitions, in document
    // order (SCXML 1.0 Appendix D: entryOrder, exitOrder, selectTransitions
    // and removeConflictingTransitions).
    let order_matters = |s: &State| match s.kind {
        StateKind::Compound => {
            s.initial.is_empty()
                || s.initial.iter().any(|id| histories.contains(id.as_str()))
                    && s.children
                        .iter()
                        .any(|c| is_history(c) && c.transitions.is_empty())
        }
        StateKind::Parallel => true,
        _ => false,
    };
    // A history state is never entered, so its place is compared only among
    // those whose defaults run actions: where a microstep takes two such
    // defaults, their actions run in document order.
    let acting = |c: &State| is_history(c) && c.transitions.iter().any(|t| !t.actions.is_empty());
    let order = |s: &State, keep: &dyn Fn(&State) -> bool| -> Vec<String> {
        s.children
            .iter()
            .filter(|c| keep(c))
            .map(|c| format!("{:?}", c.id))
            .collect()
    };
    let (mut old, mut new) = (Vec::new(), Vec::new());
    if a.kind == b.kind && order_matters(a) && order_matters(b) {
        let entered = |c: &State| !is_history(c);
        let (before, after) = (order(a, &entered), order(b, &entered));
        if before != after {
            old.extend(before);
            new.extend(after);
        }
    }
    let (before, after) = (order(a, &acting), order(b, &acting));
    if before.len() == after.len() && before != after {
        old.extend(before);
        new.extend(after);
    }
    if old != new {
        found.push(
            node,
            &[Seg::Field("children")],
            DiffKind::Changed {
                old: old.join(", "),
                new: new.join(", "),
            },
        );
    }
}

fn is_history(state: &State) -> bool {
    matches!(state.kind, StateKind::History(_))
}

/// A child that stands before a transition in one chart and after it in the
/// other, and whether it is the first chart where it stands before.
type Crossed<'a> = Option<(&'a str, bool)>;

/// For each number `k` of children, a child that is among the first `k` of
/// one of the two states alone. A history state is none, since its
/// transition is never selected, nor is a child only one of the states has,
/// which is reported as such.
fn crossed<'a>(a: &'a State, b: &'a State) -> Vec<Crossed<'a>> {
    if a.transitions.is_empty() || b.transitions.is_empty() {
        return Vec::new();
    }
    let ids = |s: &'a State| -> BTreeSet<&'a str> {
        let entered = s.children.iter().filter(|c| !is_history(c));
        entered.map(|c| c.id.as_str()).collect()
    };
    let (in_a, in_b) = (ids(a), ids(b));
    // How often each id was met in `a` less how often in `b`, where the two
    // counts differ.
    let mut apart: BTreeMap<&str, i64> = BTreeMap::new();
    let mut out = vec![None];
    for (x, y) in a.children.iter().zip(&b.children) {
        for (child, step) in [(x, 1), (y, -1)] {
            let id = child.id.as_str();
            if in_a.contains(id) && in_b.contains(id) {
                let count = apart.entry(id).or_insert(0);
                *count += step;
                if *count == 0 {
                    apart.remove(id);
                }
            }
        }
        out.push(apart.first_key_value().map(|(&id, &n)| (id, n > 0)));
    }
    out
}

/// Two lists of ids compared by position, at the list `list`: an id
/// changed at `[i]`, and the ids one list holds past the end of the other.
fn diff_ids<'a>(
    a: &'a [compact_str::CompactString],
    b: &'a [compact_str::CompactString],
    list: usize,
    found: &mut Found<'a>,
) {
    let mut steps = Vec::new();
    positional(
        &mut found.paths,
        list,
        a,
        b,
        |id| id.to_string(),
        &mut steps,
    );
    for step in steps {
        if let Step::Found(node, kind) = step {
            found.push(node, &[], kind);
        }
    }
}

/// The done data of two states: field by field under `donedata` when both
/// hold params or both hold content, else one `Changed` at `donedata`.
fn diff_donedata<'a>(a: &'a DoneData, b: &'a DoneData, node: usize, found: &mut Found<'a>) {
    if a == b {
        return;
    }
    let at = found.paths.at(node, Seg::Field("donedata"));
    match (a, b) {
        (DoneData::Params(x), DoneData::Params(y)) => {
            let list = found.paths.at(at, Seg::Field("params"));
            let mut steps = Vec::new();
            positional(
                &mut found.paths,
                list,
                x,
                y,
                |p| format!("{p:?}"),
                &mut steps,
            );
            for step in steps {
                if let Step::Found(node, kind) = step {
                    found.push(node, &[], kind);
                }
            }
        }
        (DoneData::Content(x), DoneData::Content(y)) => {
            found.changed_debug(at, &[Seg::Field("content")], x, y);
        }
        _ => found.changed_debug(at, &[], a, b),
    }
}

/// One step of the comparison of the actions and invocations of two
/// matched states, on a stack of its own, so that actions nested at any
/// depth take no call stack in proportion to their depth.
enum Step<'a> {
    /// Two lists of actions compared by position, at the list's node.
    Actions(&'a [Action], &'a [Action], usize),
    /// Two actions at one position, at its node.
    Action(&'a Action, &'a Action, usize),
    /// Two lists of invocations compared by position, at the list's node.
    Invokes(&'a [Invoke], &'a [Invoke], usize),
    /// Two invocations at one position, at its node.
    Invoke(&'a Invoke, &'a Invoke, usize),
    /// A difference found, reported when the step is taken, so that the
    /// differences come out in the order of the document.
    Found(usize, DiffKind),
}

/// Run the comparison that starts with `first`. A step that compares two
/// elements reports the differences of their own fields and puts the steps
/// for the lists they hold on the stack, in the order of the document.
fn compare<'a>(first: Step<'a>, found: &mut Found<'a>) {
    let mut steps = vec![first];
    while let Some(step) = steps.pop() {
        let mut next: Vec<Step<'a>> = Vec::new();
        match step {
            Step::Found(node, kind) => found.push(node, &[], kind),
            Step::Actions(a, b, list) => {
                for (i, (x, y)) in a.iter().zip(b).enumerate() {
                    next.push(Step::Action(x, y, found.paths.at(list, Seg::Index(i))));
                }
                extras(&mut found.paths, list, a, b, describe_action, &mut next);
            }
            Step::Invokes(a, b, list) => {
                for (i, (x, y)) in a.iter().zip(b).enumerate() {
                    next.push(Step::Invoke(x, y, found.paths.at(list, Seg::Index(i))));
                }
                extras(&mut found.paths, list, a, b, describe_invoke, &mut next);
            }
            Step::Action(x, y, node) => compare_action(x, y, node, &mut found.paths, &mut next),
            Step::Invoke(x, y, node) => compare_invoke(x, y, node, &mut found.paths, &mut next),
        }
        steps.extend(next.into_iter().rev());
    }
}

/// The entries one list holds past the end of the other, removed or added
/// at `list[i]`.
fn extras<'a, T>(
    paths: &mut Paths<'a>,
    list: usize,
    a: &[T],
    b: &[T],
    describe: fn(&T) -> String,
    next: &mut Vec<Step<'a>>,
) {
    for (i, item) in a.iter().enumerate().skip(b.len()) {
        let kind = DiffKind::Removed {
            value: describe(item),
        };
        next.push(Step::Found(paths.at(list, Seg::Index(i)), kind));
    }
    for (i, item) in b.iter().enumerate().skip(a.len()) {
        let kind = DiffKind::Added {
            value: describe(item),
        };
        next.push(Step::Found(paths.at(list, Seg::Index(i)), kind));
    }
}

/// Two lists of values without nested actions compared by position, at
/// `list`: a `Changed` entry at `[i]` for each position that differs, then
/// the entries past the end of the other list.
fn positional<'a, T: PartialEq>(
    paths: &mut Paths<'a>,
    list: usize,
    a: &[T],
    b: &[T],
    show: impl Fn(&T) -> String,
    next: &mut Vec<Step<'a>>,
) {
    for (i, (x, y)) in a.iter().zip(b).enumerate() {
        if x != y {
            let kind = DiffKind::Changed {
                old: show(x),
                new: show(y),
            };
            next.push(Step::Found(paths.at(list, Seg::Index(i)), kind));
        }
    }
    for (i, item) in a.iter().enumerate().skip(b.len()) {
        let kind = DiffKind::Removed { value: show(item) };
        next.push(Step::Found(paths.at(list, Seg::Index(i)), kind));
    }
    for (i, item) in b.iter().enumerate().skip(a.len()) {
        let kind = DiffKind::Added { value: show(item) };
        next.push(Step::Found(paths.at(list, Seg::Index(i)), kind));
    }
}

/// A `Changed` step at the field `name` of `node` when two values, shown
/// through `Debug`, differ.
fn field<'a, T: PartialEq + std::fmt::Debug + ?Sized>(
    paths: &mut Paths<'a>,
    node: usize,
    name: &'static str,
    a: &T,
    b: &T,
    next: &mut Vec<Step<'a>>,
) {
    if a != b {
        let kind = DiffKind::Changed {
            old: format!("{a:?}"),
            new: format!("{b:?}"),
        };
        next.push(Step::Found(paths.at(node, Seg::Field(name)), kind));
    }
}

/// Two actions at one position: of one kind, field by field, with the
/// steps for the lists they hold; of two kinds, one `Changed` at the
/// action's own path.
fn compare_action<'a>(
    a: &'a Action,
    b: &'a Action,
    node: usize,
    paths: &mut Paths<'a>,
    next: &mut Vec<Step<'a>>,
) {
    let (Action { kind: x }, Action { kind: y }) = (a, b);
    match (x, y) {
        (ActionKind::Raise { event }, ActionKind::Raise { event: other }) => {
            field(paths, node, "event", event, other, next);
        }
        (
            ActionKind::Send {
                message,
                target,
                send_type,
                id,
                delay,
            },
            ActionKind::Send {
                message: other_message,
                target: other_target,
                send_type: other_type,
                id: other_id,
                delay: other_delay,
            },
        ) => {
            match (message, other_message) {
                (
                    SendMessage::Event {
                        event,
                        namelist,
                        params,
                    },
                    SendMessage::Event {
                        event: other_event,
                        namelist: other_namelist,
                        params: other_params,
                    },
                ) => {
                    field(paths, node, "event", event, other_event, next);
                    field(paths, node, "namelist", namelist, other_namelist, next);
                    let list = paths.at(node, Seg::Field("params"));
                    positional(
                        paths,
                        list,
                        params,
                        other_params,
                        |p| format!("{p:?}"),
                        next,
                    );
                }
                (SendMessage::Content(content), SendMessage::Content(other)) => {
                    field(paths, node, "content", content, other, next);
                }
                _ => field(paths, node, "message", message, other_message, next),
            }
            field(paths, node, "target", target, other_target, next);
            field(paths, node, "send_type", send_type, other_type, next);
            field(paths, node, "id", id, other_id, next);
            field(paths, node, "delay", delay, other_delay, next);
        }
        (
            ActionKind::Assign { location, value },
            ActionKind::Assign {
                location: other_location,
                value: other_value,
            },
        ) => {
            field(paths, node, "location", location, other_location, next);
            field(paths, node, "value", value, other_value, next);
        }
        (
            ActionKind::Log { label, expr },
            ActionKind::Log {
                label: other_label,
                expr: other_expr,
            },
        ) => {
            field(paths, node, "label", label, other_label, next);
            field(paths, node, "expr", expr, other_expr, next);
        }
        (ActionKind::Cancel { sendid }, ActionKind::Cancel { sendid: other }) => {
            field(paths, node, "sendid", sendid, other, next);
        }
        (
            ActionKind::If {
                cond,
                actions,
                else_ifs,
                else_actions,
            },
            ActionKind::If {
                cond: other_cond,
                actions: other_actions,
                else_ifs: other_else_ifs,
                else_actions: other_else,
            },
        ) => {
            field(paths, node, "cond", cond, other_cond, next);
            let list = paths.at(node, Seg::Field("actions"));
            next.push(Step::Actions(actions, other_actions, list));
            let branches = paths.at(node, Seg::Field("else_ifs"));
            for (k, (branch, other)) in else_ifs.iter().zip(other_else_ifs).enumerate() {
                let ElseIf { cond, actions } = branch;
                let at = paths.at(branches, Seg::Index(k));
                field(paths, at, "cond", cond, &other.cond, next);
                let list = paths.at(at, Seg::Field("actions"));
                next.push(Step::Actions(actions, &other.actions, list));
            }
            extras(
                paths,
                branches,
                else_ifs,
                other_else_ifs,
                describe_else_if,
                next,
            );
            match (else_actions, other_else) {
                (Some(list_a), Some(list_b)) => {
                    let list = paths.at(node, Seg::Field("else_actions"));
                    next.push(Step::Actions(list_a, list_b, list));
                }
                (Some(list), None) => next.push(Step::Found(
                    paths.at(node, Seg::Field("else_actions")),
                    DiffKind::Removed {
                        value: format!("else=[{}]", describe_actions(list)),
                    },
                )),
                (None, Some(list)) => next.push(Step::Found(
                    paths.at(node, Seg::Field("else_actions")),
                    DiffKind::Added {
                        value: format!("else=[{}]", describe_actions(list)),
                    },
                )),
                (None, None) => {}
            }
        }
        (
            ActionKind::Foreach {
                array,
                item,
                index,
                actions,
            },
            ActionKind::Foreach {
                array: other_array,
                item: other_item,
                index: other_index,
                actions: other_actions,
            },
        ) => {
            field(paths, node, "array", array, other_array, next);
            field(paths, node, "item", item, other_item, next);
            field(paths, node, "index", index, other_index, next);
            let list = paths.at(node, Seg::Field("actions"));
            next.push(Step::Actions(actions, other_actions, list));
        }
        (ActionKind::Script { content }, ActionKind::Script { content: other }) => {
            field(paths, node, "content", content, other, next);
        }
        (
            ActionKind::Custom { name, params },
            ActionKind::Custom {
                name: other_name,
                params: other_params,
            },
        ) => {
            field(paths, node, "name", name, other_name, next);
            field(paths, node, "params", params, other_params, next);
        }
        _ => next.push(Step::Found(
            node,
            DiffKind::Changed {
                old: describe_action(a),
                new: describe_action(b),
            },
        )),
    }
}

/// Two invocations at one position, field by field: `id`,
/// `invoke_type`, `source`, `autoforward`, `data` (`data.namelist` or
/// `data.params[k]` when both pass data the same way), and the steps for
/// their `finalize` actions.
fn compare_invoke<'a>(
    a: &'a Invoke,
    b: &'a Invoke,
    node: usize,
    paths: &mut Paths<'a>,
    next: &mut Vec<Step<'a>>,
) {
    let Invoke {
        id,
        invoke_type,
        source,
        autoforward,
        data,
        finalize,
    } = a;
    field(paths, node, "id", id, &b.id, next);
    field(
        paths,
        node,
        "invoke_type",
        invoke_type,
        &b.invoke_type,
        next,
    );
    field(paths, node, "source", source, &b.source, next);
    field(
        paths,
        node,
        "autoforward",
        autoforward,
        &b.autoforward,
        next,
    );
    match (data, &b.data) {
        (InvokeData::Namelist(x), InvokeData::Namelist(y)) => {
            if x != y {
                let at = paths.at(node, Seg::Field("data"));
                field(paths, at, "namelist", x, y, next);
            }
        }
        (InvokeData::Params(x), InvokeData::Params(y)) => {
            if x != y {
                let at = paths.at(node, Seg::Field("data"));
                let list = paths.at(at, Seg::Field("params"));
                positional(paths, list, x, y, |p| format!("{p:?}"), next);
            }
        }
        (x, y) => field(paths, node, "data", x, y, next),
    }
    let list = paths.at(node, Seg::Field("finalize"));
    next.push(Step::Actions(finalize, &b.finalize, list));
}

/// A stable description of an `<elseif>` branch.
fn describe_else_if(branch: &ElseIf) -> String {
    let ElseIf { cond, actions } = branch;
    format!(
        "elseif cond={cond:?} actions=[{}]",
        describe_actions(actions)
    )
}

/// A stable description of an invocation, naming every field.
fn describe_invoke(invoke: &Invoke) -> String {
    let Invoke {
        id,
        invoke_type,
        source,
        autoforward,
        data,
        finalize,
    } = invoke;
    format!(
        "invoke id={id:?} type={invoke_type:?} source={source:?} autoforward={autoforward} \
         data={data:?} finalize=[{}]",
        describe_actions(finalize)
    )
}

/// Transitions of one state. With equal counts they are compared field by
/// field at each position. With different counts they are paired by
/// content: the k-th transition of one side is paired with the k-th equal
/// one on the other, each transition without a partner is reported as
/// removed at `<state>.transitions.old[j]`, its position in `a`, or added at
/// `<state>.transitions.new[k]`, its position in `b` (a removed and an added
/// transition at one position are two elements and get two paths), and when
/// the paired transitions stand in another order
/// on the two sides, a `Changed` entry at `<state>.transitions` gives their
/// positions before and after, in the old order: the standard selects the
/// first enabled transition in document order, so their order is their
/// priority.
///
/// The pairing is linear in the number of transitions on every input: the
/// transitions of `b` are indexed by their descriptions, the text an added
/// or removed transition is reported with, which two equal transitions
/// share, and each one of `a` takes the first entry left under its own
/// description, confirmed by [`same_transition`]. An entry taken leaves its
/// bucket, so no entry is visited twice and no transition is compared with
/// more than one other. Neither the description nor the comparison takes
/// call stack in proportion to the nesting of the actions.
///
/// Each list comes with the places of its transitions ([`places`]), which
/// the comparison and the descriptions use for `children_before`.
fn diff_transitions<'a>(
    (a, places_a): (&'a [Transition], &[Place<'_>]),
    (b, places_b): (&'a [Transition], &[Place<'_>]),
    node: usize,
    found: &mut Found<'a>,
) {
    let list = found.paths.at(node, Seg::Field("transitions"));
    if a.len() == b.len() {
        let pairs = a.iter().zip(places_a).zip(b.iter().zip(places_b));
        for (j, (old, new)) in pairs.enumerate() {
            note_comparison();
            let at = found.paths.at(list, Seg::Index(j));
            diff_transition(old, new, at, found);
        }
        return;
    }
    let mut by_content = buckets::Buckets::new(
        b.iter()
            .zip(places_b)
            .map(|(t, place)| describe_transition(t, place)),
    );
    let mut matched = vec![false; b.len()];
    // (position in a, position in b) of each pair, in the order of a.
    let mut pairs: Vec<(usize, usize)> = Vec::new();
    for (j, (ta, place)) in a.iter().zip(places_a).enumerate() {
        // Equal transitions have equal descriptions, so an equal partner is
        // under this key if there is one. The comparison keeps two unequal
        // transitions with the same description, if there were such, apart.
        let description = describe_transition(ta, place);
        let partner = by_content.take(&description).filter(|&k| {
            note_comparison();
            same_transition((ta, place), (&b[k], &places_b[k]))
        });
        match partner {
            Some(k) => {
                matched[k] = true;
                pairs.push((j, k));
            }
            None => found.push(
                list,
                &[Seg::Old(j)],
                DiffKind::Removed { value: description },
            ),
        }
    }
    for (k, (tb, place)) in b.iter().zip(places_b).enumerate() {
        if !matched[k] {
            found.push(
                list,
                &[Seg::New(k)],
                DiffKind::Added {
                    value: describe_transition(tb, place),
                },
            );
        }
    }
    if !rising(pairs.iter().map(|&(_, k)| k)) {
        let positions = |positions: Vec<String>| positions.join(", ");
        found.push(
            list,
            &[],
            DiffKind::Changed {
                old: positions(pairs.iter().map(|(j, _)| j.to_string()).collect()),
                new: positions(pairs.iter().map(|(_, k)| k.to_string()).collect()),
            },
        );
    }
}

/// Where a transition stands among the children of its state: after `count`
/// of them. Where [`crossed`] gives a child for that number, which stands
/// before the transition in one of the two charts alone, `child` names it,
/// and is true where it stands before.
#[derive(Clone, Copy, PartialEq)]
struct Place<'a> {
    count: u32,
    child: Crossed<'a>,
}

impl fmt::Display for Place<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self { count, child } = self;
        match child {
            None => write!(f, "{count}"),
            Some((id, true)) => write!(f, "{count}, after {id:?}"),
            Some((id, false)) => write!(f, "{count}, before {id:?}"),
        }
    }
}

/// Where each transition of `state` stands among its children, as `resolve`
/// orders it and the XML writer writes it: after the largest
/// `children_before` of it and the transitions written before it, and no
/// later than after the last child. Two counts that place a transition
/// alike compare equal, unless `crossed` gives a child that tells the two
/// places apart. `first` says whether `state` is of the first chart.
fn places<'a>(state: &State, crossed: &[Crossed<'a>], first: bool) -> Vec<Place<'a>> {
    let children = u32::try_from(state.children.len()).unwrap_or(u32::MAX);
    let mut reach = 0;
    state
        .transitions
        .iter()
        .map(|t| {
            reach = reach.max(t.children_before).min(children);
            let child = usize::try_from(reach).ok().and_then(|k| *crossed.get(k)?);
            Place {
                count: reach,
                child: child.map(|(id, in_a)| (id, in_a == first)),
            }
        })
        .collect()
}

/// Whether two transitions are equal, field by field. Their actions are
/// compared by [`same_actions`], and their places ([`places`]) come beside
/// them.
fn same_transition(
    (a, place_a): (&Transition, &Place<'_>),
    (b, place_b): (&Transition, &Place<'_>),
) -> bool {
    let Transition {
        event,
        guard,
        targets,
        transition_type,
        actions,
        delay,
        quorum,
        extensions,
        children_before: _,
    } = a;
    *event == b.event
        && *guard == b.guard
        && *targets == b.targets
        && *transition_type == b.transition_type
        && *delay == b.delay
        && *quorum == b.quorum
        && *extensions == b.extensions
        && place_a == place_b
        && same_actions(actions, &b.actions)
}

/// Whether two lists of actions are equal, compared on a stack of the pairs
/// of lists still to compare, so that actions nested at any depth take no
/// call stack in proportion to their depth. Each action is compared field by
/// field; the lists an `if` or a `foreach` holds go on the stack.
fn same_actions(a: &[Action], b: &[Action]) -> bool {
    let mut lists: Vec<(&[Action], &[Action])> = vec![(a, b)];
    while let Some((xs, ys)) = lists.pop() {
        if xs.len() != ys.len() {
            return false;
        }
        for (x, y) in xs.iter().zip(ys) {
            let same = match &x.kind {
                ActionKind::Raise { event } => {
                    matches!(&y.kind, ActionKind::Raise { event: other } if event == other)
                }
                ActionKind::Send {
                    message,
                    target,
                    send_type,
                    id,
                    delay,
                } => matches!(
                    &y.kind,
                    ActionKind::Send {
                        message: m,
                        target: t,
                        send_type: s,
                        id: i,
                        delay: d,
                    } if message == m && target == t && send_type == s && id == i && delay == d
                ),
                ActionKind::Assign { location, value } => matches!(
                    &y.kind,
                    ActionKind::Assign { location: l, value: v } if location == l && value == v
                ),
                ActionKind::Log { label, expr } => matches!(
                    &y.kind,
                    ActionKind::Log { label: l, expr: e } if label == l && expr == e
                ),
                ActionKind::Cancel { sendid } => {
                    matches!(&y.kind, ActionKind::Cancel { sendid: other } if sendid == other)
                }
                ActionKind::Script { content } => {
                    matches!(&y.kind, ActionKind::Script { content: other } if content == other)
                }
                ActionKind::Custom { name, params } => matches!(
                    &y.kind,
                    ActionKind::Custom { name: n, params: p } if name == n && params == p
                ),
                ActionKind::If {
                    cond,
                    actions,
                    else_ifs,
                    else_actions,
                } => {
                    let ActionKind::If {
                        cond: other_cond,
                        actions: other_actions,
                        else_ifs: other_else_ifs,
                        else_actions: other_else,
                    } = &y.kind
                    else {
                        return false;
                    };
                    if cond != other_cond || else_ifs.len() != other_else_ifs.len() {
                        return false;
                    }
                    lists.push((actions, other_actions));
                    for (branch, other) in else_ifs.iter().zip(other_else_ifs) {
                        let ElseIf { cond, actions } = branch;
                        if *cond != other.cond {
                            return false;
                        }
                        lists.push((actions, &other.actions));
                    }
                    match (else_actions, other_else) {
                        (Some(list), Some(other)) => lists.push((list, other)),
                        (None, None) => {}
                        _ => return false,
                    }
                    true
                }
                ActionKind::Foreach {
                    array,
                    item,
                    index,
                    actions,
                } => {
                    let ActionKind::Foreach {
                        array: other_array,
                        item: other_item,
                        index: other_index,
                        actions: other_actions,
                    } = &y.kind
                    else {
                        return false;
                    };
                    if array != other_array || item != other_item || index != other_index {
                        return false;
                    }
                    lists.push((actions, other_actions));
                    true
                }
            };
            if !same {
                return false;
            }
        }
    }
    true
}

/// Count the segments built into paths in unit tests: every segment of
/// every path a comparison builds; nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_path_segments(_: usize) {}

#[cfg(test)]
thread_local! {
    /// Segments built into paths by `diff` on this thread.
    static PATH_SEGMENTS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_path_segments(segments: usize) {
    PATH_SEGMENTS.with(|v| v.set(v.get() + segments as u64));
}

/// Compare two transitions field by field, each with its place ([`places`])
/// in place of its `children_before`. Two places after one number of
/// children differ by a child alone, and the texts name it.
fn diff_transition<'a>(
    (a, place_a): (&'a Transition, &Place<'_>),
    (b, place_b): (&'a Transition, &Place<'_>),
    node: usize,
    found: &mut Found<'a>,
) {
    let Transition {
        event,
        guard,
        targets,
        transition_type,
        actions,
        delay,
        quorum,
        extensions,
        children_before: _,
    } = a;
    found.changed_debug(node, &[Seg::Field("event")], event, &b.event);
    found.changed_debug(node, &[Seg::Field("guard")], guard, &b.guard);
    found.changed_debug(node, &[Seg::Field("targets")], targets, &b.targets);
    found.changed_debug(
        node,
        &[Seg::Field("transition_type")],
        transition_type,
        &b.transition_type,
    );
    let list = found.paths.at(node, Seg::Field("actions"));
    compare(Step::Actions(actions, &b.actions, list), found);
    found.changed_debug(node, &[Seg::Field("delay")], delay, &b.delay);
    found.changed_debug(node, &[Seg::Field("quorum")], quorum, &b.quorum);
    diff_extensions(node, extensions, &b.extensions, found);
    let field = [Seg::Field("children_before")];
    if place_a.count == place_b.count {
        found.changed(node, &field, place_a, place_b);
    } else {
        found.changed(node, &field, &place_a.count, &place_b.count);
    }
}

/// The extension attributes of one element compared by position at
/// `extensions[i]` of `node`: one changed at `[i]`, and those one list holds
/// past the end of the other.
fn diff_extensions<'a>(node: usize, a: &'a [Extension], b: &'a [Extension], found: &mut Found<'a>) {
    let show = |e: &Extension| format!("gnomes:{}={:?}", e.name, e.value);
    for (i, (x, y)) in a.iter().zip(b).enumerate() {
        if x != y {
            let kind = DiffKind::Changed {
                old: show(x),
                new: show(y),
            };
            found.push(node, &[Seg::Field("extensions"), Seg::Index(i)], kind);
        }
    }
    for (i, x) in a.iter().enumerate().skip(b.len()) {
        let kind = DiffKind::Removed { value: show(x) };
        found.push(node, &[Seg::Field("extensions"), Seg::Index(i)], kind);
    }
    for (i, y) in b.iter().enumerate().skip(a.len()) {
        let kind = DiffKind::Added { value: show(y) };
        found.push(node, &[Seg::Field("extensions"), Seg::Index(i)], kind);
    }
}

fn describe_transition(t: &Transition, place: &Place<'_>) -> String {
    let Transition {
        event,
        guard,
        targets,
        transition_type,
        actions,
        delay,
        quorum,
        extensions,
        children_before: _,
    } = t;
    let mut text = format!(
        "event={event:?} guard={guard:?} targets={targets:?} type={transition_type:?} \
         actions=[{}] delay={delay:?} quorum={quorum:?}",
        describe_actions(actions)
    );
    // Only a transition placed after a child describes its place.
    if place.count > 0 {
        text.push_str(&format!(" children_before={place}"));
    }
    // Only a transition that has extension attributes describes them.
    for (i, e) in extensions.iter().enumerate() {
        text.push_str(if i == 0 { " extensions=[" } else { ", " });
        text.push_str(&format!("gnomes:{}={:?}", e.name, e.value));
        if i + 1 == extensions.len() {
            text.push(']');
        }
    }
    text
}

/// The descriptions of a list of actions, joined by `, `.
fn describe_actions(actions: &[Action]) -> String {
    let mut out = String::new();
    describe_into(&mut out, Part::List(actions));
    out
}

/// A stable description of an action, naming every field.
fn describe_action(action: &Action) -> String {
    let mut out = String::new();
    describe_into(&mut out, Part::Action(action));
    out
}

/// A piece of a description still to write.
enum Part<'a> {
    Text(String),
    Static(&'static str),
    Action(&'a Action),
    /// The descriptions of a list of actions, joined by `, `.
    List(&'a [Action]),
}

/// Write the description of `first` onto `out`, on a stack of the parts
/// still to write, so that an action nested at any depth takes no call
/// stack in proportion to its depth.
fn describe_into(out: &mut String, first: Part<'_>) {
    let mut parts = vec![first];
    while let Some(part) = parts.pop() {
        match part {
            Part::Text(text) => out.push_str(&text),
            Part::Static(text) => out.push_str(text),
            Part::List(actions) => {
                for (i, action) in actions.iter().enumerate().rev() {
                    parts.push(Part::Action(action));
                    if i > 0 {
                        parts.push(Part::Static(", "));
                    }
                }
            }
            Part::Action(action) => {
                // The parts of this action in order, pushed last first.
                let mut next: Vec<Part<'_>> = Vec::new();
                let Action { kind } = action;
                match kind {
                    ActionKind::Raise { event } => out.push_str(&format!("raise event={event:?}")),
                    ActionKind::Send {
                        message,
                        target,
                        send_type,
                        id,
                        delay,
                    } => out.push_str(&format!(
                        "send message={message:?} target={target:?} type={send_type:?} id={id:?} delay={delay:?}"
                    )),
                    ActionKind::Assign { location, value } => {
                        out.push_str(&format!("assign location={location:?} value={value:?}"));
                    }
                    ActionKind::Log { label, expr } => {
                        out.push_str(&format!("log label={label:?} expr={expr:?}"));
                    }
                    ActionKind::Cancel { sendid } => out.push_str(&format!("cancel sendid={sendid:?}")),
                    ActionKind::If {
                        cond,
                        actions,
                        else_ifs,
                        else_actions,
                    } => {
                        next.push(Part::Text(format!("if cond={cond:?} actions=[")));
                        next.push(Part::List(actions));
                        next.push(Part::Static("] else_ifs=["));
                        for (k, branch) in else_ifs.iter().enumerate() {
                            let ElseIf { cond, actions } = branch;
                            if k > 0 {
                                next.push(Part::Static(", "));
                            }
                            next.push(Part::Text(format!("elseif cond={cond:?} actions=[")));
                            next.push(Part::List(actions));
                            next.push(Part::Static("]"));
                        }
                        next.push(Part::Static("] else="));
                        match else_actions {
                            None => next.push(Part::Static("none")),
                            Some(list) => {
                                next.push(Part::Static("["));
                                next.push(Part::List(list));
                                next.push(Part::Static("]"));
                            }
                        }
                    }
                    ActionKind::Foreach {
                        array,
                        item,
                        index,
                        actions,
                    } => {
                        next.push(Part::Text(format!(
                            "foreach array={array:?} item={item:?} index={index:?} actions=["
                        )));
                        next.push(Part::List(actions));
                        next.push(Part::Static("]"));
                    }
                    ActionKind::Script { content } => out.push_str(&format!("script content={content:?}")),
                    ActionKind::Custom { name, params } => {
                        out.push_str(&format!("custom name={name:?} params={params:?}"));
                    }
                }
                parts.extend(next.into_iter().rev());
            }
        }
    }
}

/// The positions of the transitions of one side of the pairing, by their
/// descriptions.
mod buckets {
    use std::collections::{HashMap, VecDeque};

    /// The map is private to this module, so the one way to reach an entry
    /// is [`Buckets::take`], which removes the entry and counts the visit: a
    /// scan of a bucket, counted or not, cannot be written in the pairing
    /// without changing that method.
    pub(super) struct Buckets {
        map: HashMap<String, VecDeque<usize>>,
    }

    impl Buckets {
        /// The positions `0..`, each under its text, in order.
        pub(super) fn new(texts: impl ExactSizeIterator<Item = String>) -> Self {
            let mut map: HashMap<String, VecDeque<usize>> = HashMap::with_capacity(texts.len());
            for (k, text) in texts.enumerate() {
                map.entry(text).or_default().push_back(k);
            }
            Self { map }
        }

        /// The first position left under `text`, removed from its bucket.
        pub(super) fn take(&mut self, text: &str) -> Option<usize> {
            let k = self.map.get_mut(text)?.pop_front();
            if k.is_some() {
                super::note_comparison();
            }
            k
        }
    }
}

/// Count the work of the pairing in unit tests, every bucket entry visited
/// and every transition comparison; nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_comparison() {}

#[cfg(test)]
thread_local! {
    /// Bucket entries taken and transition comparisons made by
    /// `diff_transitions` on this thread.
    static COMPARISONS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_comparison() {
    COMPARISONS.with(|v| v.set(v.get() + 1));
}

/// Returns `true` if two statecharts are structurally equivalent.
pub fn is_equivalent(a: &Statechart, b: &Statechart) -> bool {
    diff(a, b).is_empty()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::Transition;

    fn simple_chart() -> Statechart {
        Statechart::new(
            "a",
            vec![
                {
                    let mut s = State::atomic("a");
                    s.transitions.push(Transition::new("go", "b"));
                    s
                },
                State::final_state("b"),
            ],
        )
    }

    /// Each action differs from every other in one field at least, and is the same as itself alone.
    #[test]
    fn same_actions_reads_every_field() {
        let choice = |cond: &str, event: &str, else_ifs: &[(&str, &str)], other: Option<&str>| {
            let raise = |event: &str| vec![Action::raise(event)];
            let branch = |&(cond, event): &(&str, &str)| ElseIf {
                cond: cond.into(),
                actions: raise(event),
            };
            Action {
                kind: ActionKind::If {
                    cond: cond.into(),
                    actions: raise(event),
                    else_ifs: else_ifs.iter().map(branch).collect(),
                    else_actions: other.map(raise),
                },
            }
        };
        let each = |array: &str, item: &str, index: Option<&str>, event: &str| Action {
            kind: ActionKind::Foreach {
                array: array.into(),
                item: item.into(),
                index: index.map(Into::into),
                actions: vec![Action::raise(event)],
            },
        };
        let mut sent = vec![Action::send("e"); 6];
        for (field, action) in sent.iter_mut().enumerate() {
            let ActionKind::Send {
                message,
                target,
                send_type,
                id,
                delay,
            } = &mut action.kind
            else {
                unreachable!("a send")
            };
            let value = || Some(crate::model::ValueOrExpr::Value("v".into()));
            match field {
                1 => *message = SendMessage::event("f"),
                2 => *target = value(),
                3 => *send_type = value(),
                4 => *id = value(),
                5 => *delay = value(),
                _ => {}
            }
        }
        let mut custom = Action::custom("a");
        if let ActionKind::Custom { params, .. } = &mut custom.kind {
            params.push(("p".into(), "1".into()));
        }
        let mut actions = vec![
            Action::raise("e"),
            Action::raise("f"),
            Action::assign("x", "1"),
            Action::assign("x", "2"),
            Action::assign("y", "1"),
            Action::log(Some("a".into()), None),
            Action::log(Some("a".into()), Some("1".into())),
            Action::log(None, Some("1".into())),
            Action::cancel("a"),
            Action::cancel("b"),
            Action::script("a"),
            Action::script("b"),
            Action::custom("a"),
            Action::custom("b"),
            custom,
            choice("c", "e", &[], None),
            choice("d", "e", &[], None),
            choice("c", "f", &[], None),
            choice("c", "e", &[("d", "e")], None),
            choice("c", "e", &[("e", "e")], None),
            choice("c", "e", &[("d", "f")], None),
            choice("c", "e", &[("d", "e"), ("d", "e")], None),
            choice("c", "e", &[], Some("e")),
            choice("c", "e", &[], Some("f")),
            each("a", "x", None, "e"),
            each("b", "x", None, "e"),
            each("a", "y", None, "e"),
            each("a", "x", Some("i"), "e"),
            each("a", "x", None, "f"),
        ];
        actions.extend(sent);
        for (i, one) in actions.iter().enumerate() {
            for (j, other) in actions.iter().enumerate() {
                let (one, other) = (std::slice::from_ref(one), std::slice::from_ref(other));
                assert_eq!(same_actions(one, other), i == j, "{one:?} and {other:?}");
            }
        }
        assert!(!same_actions(&actions, &actions[1..]));
        assert!(same_actions(&actions, &actions.clone()));
    }

    #[test]
    fn identical_charts_no_diff() {
        let a = simple_chart();
        let b = simple_chart();
        assert!(is_equivalent(&a, &b));
    }

    #[test]
    fn different_initial() {
        let a = simple_chart();
        let mut b = simple_chart();
        b.initial = vec!["b".into()];
        let diffs = diff(&a, &b);
        assert_eq!(diffs.len(), 1);
        assert_eq!(diffs[0].path.to_string(), "initial[0]");
        // Both lists empty, entering different first states by default.
        let (mut a, mut b) = (simple_chart(), simple_chart());
        a.initial.clear();
        b.initial.clear();
        b.states.swap(0, 1);
        let diffs = diff(&a, &b);
        assert!(
            diffs.iter().any(|d| d.path.to_string() == "initial"),
            "{diffs:?}"
        );
    }

    #[test]
    fn added_state() {
        let a = simple_chart();
        let mut b = simple_chart();
        b.states.push(State::atomic("c"));
        let diffs = diff(&a, &b);
        assert!(diffs.iter().any(|d| d.path.to_string() == "states.c"
            && matches!(&d.kind, DiffKind::Added { value } if value == "c")));
    }

    #[test]
    fn changed_guard() {
        let a = simple_chart();
        let mut b = simple_chart();
        b.states[0].transitions[0] = Transition::new("go", "b").with_guard("new_guard");
        let diffs = diff(&a, &b);
        assert!(diffs.iter().any(|d| d.path.to_string().contains("guard")));
    }

    /// A chart of one state with one transition per guard, read through the
    /// untrusted entry with the default limits.
    #[cfg(feature = "xml")]
    fn guarded(guards: impl Iterator<Item = String>) -> Statechart {
        let mut xml = String::from(
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s"><state id="s">"#,
        );
        for guard in guards {
            xml.push_str(&format!(r#"<transition event="e" cond="{guard}"/>"#));
        }
        xml.push_str("</state></scxml>");
        let limits = crate::parse::sanitize::InputLimits::default();
        crate::parse::sanitize::parse_untrusted(&xml, &limits).unwrap()
    }

    /// The comparisons the pairing makes for two charts of one state.
    #[cfg(feature = "xml")]
    fn comparisons(a: &Statechart, b: &Statechart) -> (u64, Vec<Difference>) {
        COMPARISONS.with(|v| v.set(0));
        let diffs = diff(a, b);
        (COMPARISONS.with(std::cell::Cell::get), diffs)
    }

    #[test]
    #[cfg(feature = "xml")]
    fn transition_pairing_is_linear_at_the_default_limits() {
        // A counter shows how often the code it sits in runs and nothing
        // else, so this bounds the bucket entries the pairing visits and the
        // comparisons it makes, not its running time; the count sits in the
        // one method through which an entry can be reached.
        //
        // No transition of one side equals one of the other: 27,000 and
        // 26,999 transitions in one state, under the default byte and
        // transition limits.
        let a = guarded((0..27_000).map(|i| format!("a{i}")));
        let b = guarded((0..26_999).map(|i| format!("b{i}")));
        let n = (27_000 + 26_999) as u64;
        let (count, diffs) = comparisons(&a, &b);
        assert!(count <= n, "{count} comparisons for {n} transitions");
        assert_eq!(diffs.len(), 27_000 + 26_999);

        // One side is the other plus one transition: every transition pairs.
        let a = guarded((0..27_000).map(|i| format!("a{i}")));
        let b = guarded((0..27_001).map(|i| format!("a{i}")));
        let n = (27_000 + 27_001) as u64;
        let (count, diffs) = comparisons(&a, &b);
        assert!(count <= n, "{count} comparisons for {n} transitions");
        assert_eq!(diffs.len(), 1, "{:?}", diffs.first());

        // Every transition equal: one bucket of 27,001 entries. A scan that
        // starts over in the bucket for each transition takes about 3.6e8
        // steps here.
        let a = guarded(std::iter::repeat_n("g".to_string(), 27_000));
        let b = guarded(std::iter::repeat_n("g".to_string(), 27_001));
        let (count, diffs) = comparisons(&a, &b);
        assert!(count <= n, "{count} steps for {n} equal transitions");
        assert_eq!(diffs.len(), 1, "{:?}", diffs.first());
        assert_eq!(diffs[0].path.to_string(), "states.s.transitions.new[27000]");
    }

    #[test]
    fn unequal_transitions_with_one_description_are_not_paired() {
        // An extension name may hold the text that parts two extensions in
        // a description, so these two transitions are described alike and
        // differ: the comparison keeps them apart.
        let extension = |name: &str, value: &str| Extension {
            name: name.into(),
            value: value.into(),
        };
        let mut one = Transition::new("go", "b");
        one.extensions = vec![extension("x", "1"), extension("y", "2")];
        let mut other = Transition::new("go", "b");
        other.extensions = vec![extension("x=\"1\", gnomes:y", "2")];
        let place = Place {
            count: 0,
            child: None,
        };
        assert_eq!(
            describe_transition(&one, &place),
            describe_transition(&other, &place)
        );
        assert_ne!(one, other);
        let chart = |transitions: Vec<Transition>| {
            let mut s = State::atomic("s");
            s.transitions = transitions;
            Statechart::new("s", vec![s, State::final_state("b")])
        };
        let a = chart(vec![one]);
        let b = chart(vec![other, Transition::new("stop", "b")]);
        let found: Vec<(Vec<Segment>, bool)> = diff(&a, &b)
            .into_iter()
            .map(|d| {
                let removed = matches!(d.kind, DiffKind::Removed { .. });
                (d.path.segments().to_vec(), removed)
            })
            .collect();
        let at = |last: Segment| {
            vec![
                Segment::Field("states"),
                Segment::Id("s".into()),
                Segment::Field("transitions"),
                last,
            ]
        };
        assert_eq!(
            found,
            [
                (at(Segment::Old(0)), true),
                (at(Segment::New(0)), false),
                (at(Segment::New(1)), false),
            ]
        );
    }

    #[test]
    #[cfg(all(feature = "xml", feature = "export"))]
    fn roundtrip_is_equivalent() {
        let xml = r#"
            <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
                <state id="a"><transition event="go" target="b"/></state>
                <final id="b"/>
            </scxml>
        "#;
        let chart = crate::parse_xml(xml).unwrap();
        let exported = crate::export::xml::to_xml(&chart).unwrap();
        let chart2 = crate::parse_xml(&exported).unwrap();
        assert!(is_equivalent(&chart, &chart2));
    }

    /// A chain of `levels` states, `s0` (depth 0) to the deepest, whose
    /// deepest state has a transition to `s0` guarded by `guard`.
    fn chain(levels: usize, guard: &str) -> Statechart {
        let mut state = State::atomic(format!("s{}", levels - 1));
        state
            .transitions
            .push(Transition::new("e", "s0").with_guard(guard));
        for i in (0..levels - 1).rev() {
            let child = state.id.clone();
            state = State::compound(format!("s{i}"), child, vec![state]);
        }
        Statechart::new("s0", vec![state])
    }

    #[test]
    fn diff_writes_paths_only_for_what_it_reports() {
        // A counter of the segments built into paths: two chains of 2,000
        // states that differ only in the guard of the deepest transition
        // give one difference, and the segments built into paths are the
        // segments of its path, not a path for every state compared.
        let (a, b) = (chain(2_000, "g"), chain(2_000, "h"));
        PATH_SEGMENTS.with(|v| v.set(0));
        let diffs = diff(&a, &b);
        let built = PATH_SEGMENTS.with(std::cell::Cell::get);
        assert_eq!(diffs.len(), 1, "{:?}", diffs.first());
        let segments = diffs[0].path.segments().len();
        let path = diffs[0].path.to_string();
        assert!(path.starts_with("states.s0.children.s1."), "{path}");
        assert!(path.ends_with(".s1999.transitions[0].guard"), "{path}");
        assert!(built <= segments as u64, "{built} segments for {segments}");
    }
}
