//! A transcription of the algorithm for SCXML interpretation of Appendix D of the W3C
//! Recommendation "State Chart XML (SCXML): State Machine Notation for Control Abstraction" of
//! 1 September 2015, with the definitions it rests on: section 3.10 (history), 3.11 (legal
//! state configurations and specifications), 3.12.1 (event descriptors) and 3.13 (selecting and
//! executing transitions).
//!
//! It is written from the text and shares nothing with the crate but the model of a chart, so
//! that a property can compare what the crate derives (the entry sets of the resolved chart, the
//! runs of the interpreter) with what this file computes. It is naive by design: vectors,
//! ordered sets and maps, linear scans, and every set computed again each time it is asked for.
//!
//! The input is a chart the caller has validated. The oracle builds its own tree of it in
//! document order: the `<scxml>` root, then every state with its kind as the text classifies it
//! (a `<state>` with a child state is compound, without one atomic), its parent and its
//! children. A configuration is a set of state ids in document order, and the history record a
//! map from a history state's id to the states it holds.
//!
//! What a run leaves to the caller, as the crate does: the data model, the chart's script,
//! logs, assigns, cancels, invocations, finalize and autoforward, and every send but one to
//! `#_internal`. A guard, a condition, a quorum and the number of items a `<foreach>` visits are
//! the answers of a [`Host`]. Executable content is reported, not run: each top-level action of
//! a block is one [`Item`], and the oracle walks `<if>`, `<elseif>`, `<else>` and `<foreach>`
//! through the host's answers only to find the events the internal queue receives.
//!
//! Where the text leaves a point open, the reading taken is stated where it is used. Two rules
//! are the crate's own extensions of the standard, each named so where it applies: a row with a
//! quorum, and a row with a delay.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use scxml::model::{
    Action, ActionKind, HistoryKind, SendMessage, State, StateKind, Statechart, TransitionType,
    ValueOrExpr,
};

/// The bound on the microsteps of one macrostep the oracle takes by default.
pub const DEFAULT_MICROSTEP_BOUND: usize = 1000;

/// The type a send names for the SCXML Event I/O Processor (section C.1 of the text).
const SCXML_EVENT_PROCESSOR: &str = "http://www.w3.org/TR/scxml/#SCXMLEventProcessor";

/// A wrong reading the oracle can be built with, for the negative controls. `None` reads the
/// text.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fault {
    /// The text.
    None,
    /// addAncestorStatesToEnter does not fill in the other regions of a parallel ancestor.
    SkipRegionCompletion,
    /// A compound state is entered by its first child state, whatever it declares.
    IgnoreDeclaredInitial,
    /// A history target is read as its parent, entered by default, with nothing substituted.
    EnterHistoryParentByDefault,
    /// exitStates exits in document order.
    ExitInDocumentOrder,
    /// removeConflictingTransitions keeps every transition.
    KeepConflicting,
    /// exitStates records a deep history state as a shallow one.
    RecordDeepAsShallow,
    /// getTransitionDomain reads every transition as external.
    InternalAsExternal,
    /// The macrostep stops when no eventless transition is enabled, leaving the internal queue.
    DropInternalQueue,
    /// enterStates raises no done event.
    NoDoneEvents,
    /// enterStates does not stop at a top-level final state.
    NoHalt,
    /// A descriptor matches only the whole name of an event.
    MatchWholeName,
    /// The microstep bound refuses one microstep early.
    BoundOffByOne,
    /// `is_legal` does not ask for one and only one child of a compound state.
    LaxLegality,
}

/// The answers a run asks of its caller, and nothing else.
pub trait Host {
    /// Whether the guard `text` of a row holds; the text has its ends trimmed.
    fn guard(&self, text: &str) -> bool;
    /// Whether the condition `text` of an `<if>` or `<elseif>` holds; the text has its ends
    /// trimmed.
    fn condition(&self, text: &str) -> bool;
    /// Whether the quorum of `required` approvals of the row at `index` among the rows of the
    /// state `source` is met.
    fn quorum(&self, source: &str, index: usize, required: u32) -> bool;
    /// How many items a `<foreach>` over `array` visits.
    fn items(&self, array: &str) -> usize;
}

/// A host whose every guard, condition and quorum holds, and whose every `<foreach>` visits one
/// item.
#[derive(Debug, Clone, Copy, Default)]
pub struct Holds;

impl Host for Holds {
    fn guard(&self, _: &str) -> bool {
        true
    }
    fn condition(&self, _: &str) -> bool {
        true
    }
    fn quorum(&self, _: &str, _: usize, _: u32) -> bool {
        true
    }
    fn items(&self, _: &str) -> usize {
        1
    }
}

/// Where in a microstep an action runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Phase {
    /// An `<onexit>` handler.
    Exit,
    /// The content of a transition, of an `<initial>` element or of a history default.
    Transition,
    /// An `<onentry>` handler.
    Entry,
}

/// One top-level action of a block, with its phase and the state that owns the block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Item {
    pub phase: Phase,
    pub state: String,
    pub action: Action,
}

/// The answer of a run: what the start or one external event leaves.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Answer {
    /// The active states, in document order. When the run halts, the configuration it halted
    /// in, before exitInterpreter.
    pub configuration: Vec<String>,
    /// The history record: a history state's id and the states recorded for it, in document
    /// order.
    pub history: BTreeMap<String, Vec<String>>,
    /// The actions of the run, in the order the text executes them.
    pub actions: Vec<Item>,
    /// The microsteps taken; the entry of the initial configuration is not one.
    pub microsteps: usize,
    /// A top-level final state was entered, or the configuration was already halted.
    pub halted: bool,
    /// The exit actions exitInterpreter runs when this run halted the machine.
    pub exit_actions: Vec<Item>,
    /// The macrostep would have taken more microsteps than the bound.
    pub livelock: bool,
}

/// The domain of a transition: the state within which it exits and enters.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Domain {
    /// A targetless transition, which exits and enters nothing.
    None,
    /// The `<scxml>` root.
    Root,
    /// A state, by id.
    State(String),
}

/// What taking a transition enters, with nothing recorded in history.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    /// getTransitionDomain.
    pub domain: Domain,
    /// statesToEnter, in document order.
    pub states: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Root,
    Atomic,
    Compound,
    Parallel,
    Final,
    History { deep: bool },
}

/// One element of the oracle's own tree.
struct Node<'a> {
    id: &'a str,
    kind: Kind,
    parent: Option<usize>,
    /// Child states and history states, in document order.
    children: Vec<usize>,
    /// `None` for the root.
    state: Option<&'a State>,
}

/// A transition as the procedures take it: its source, its targets, its type and its content.
/// The chart's initial transition has the root as its source.
#[derive(Clone)]
struct Trans<'a> {
    source: usize,
    /// The row's position among the rows of its source; `None` for the chart's initial
    /// transition and a history default.
    row: Option<usize>,
    targets: Vec<usize>,
    internal: bool,
    actions: &'a [Action],
}

impl Trans<'_> {
    /// Two transitions are one when they are the same row.
    fn same(&self, other: &Trans<'_>) -> bool {
        self.source == other.source && self.row == other.row
    }
}

/// The transcription. Built once per chart; every run starts from the arguments it is given.
pub struct Oracle<'a> {
    chart: &'a Statechart,
    nodes: Vec<Node<'a>>,
    fault: Fault,
    bound: usize,
}

impl<'a> Oracle<'a> {
    /// The oracle of `chart`, reading the text.
    pub fn new(chart: &'a Statechart) -> Self {
        let mut nodes = vec![Node {
            id: "",
            kind: Kind::Root,
            parent: None,
            children: Vec::new(),
            state: None,
        }];
        // Document order: a state, then its children, depth first.
        let mut stack: Vec<(&'a State, usize)> =
            chart.states.iter().rev().map(|s| (s, 0)).collect();
        while let Some((state, parent)) = stack.pop() {
            let index = nodes.len();
            nodes.push(Node {
                id: state.id.as_str(),
                kind: classify(state),
                parent: Some(parent),
                children: Vec::new(),
                state: Some(state),
            });
            nodes[parent].children.push(index);
            stack.extend(state.children.iter().rev().map(|c| (c, index)));
        }
        Oracle {
            chart,
            nodes,
            fault: Fault::None,
            bound: DEFAULT_MICROSTEP_BOUND,
        }
    }

    /// The same oracle with a wrong reading, for a negative control.
    pub fn with_fault(mut self, fault: Fault) -> Self {
        self.fault = fault;
        self
    }

    /// The same oracle with another bound on the microsteps of a macrostep.
    pub fn with_bound(mut self, bound: usize) -> Self {
        self.bound = bound;
        self
    }

    // ── The tree ───────────────────────────────────────────────────────────

    /// The first state in document order with `id`. A chart that passes validation names
    /// each state once.
    fn find(&self, id: &str) -> Option<usize> {
        (1..self.nodes.len()).find(|&i| self.nodes[i].id == id)
    }

    fn ids(&self, set: &BTreeSet<usize>) -> Vec<String> {
        set.iter().map(|&i| self.nodes[i].id.to_owned()).collect()
    }

    fn resolve_all(&self, ids: &[impl AsRef<str>]) -> Vec<usize> {
        let mut out = Vec::new();
        for id in ids {
            if let Some(i) = self.find(id.as_ref())
                && !out.contains(&i)
            {
                out.push(i);
            }
        }
        out
    }

    fn is_atomic(&self, s: usize) -> bool {
        // Appendix D, "atomic state": a <state> with no child states, or a <final>.
        matches!(self.nodes[s].kind, Kind::Atomic | Kind::Final)
    }

    fn is_compound(&self, s: usize) -> bool {
        self.nodes[s].kind == Kind::Compound
    }

    fn is_parallel(&self, s: usize) -> bool {
        self.nodes[s].kind == Kind::Parallel
    }

    fn is_final(&self, s: usize) -> bool {
        self.nodes[s].kind == Kind::Final
    }

    fn is_history(&self, s: usize) -> bool {
        matches!(self.nodes[s].kind, Kind::History { .. })
    }

    /// Appendix D, getChildStates: the `<state>`, `<final>` and `<parallel>` children.
    fn child_states(&self, s: usize) -> Vec<usize> {
        self.nodes[s]
            .children
            .iter()
            .copied()
            .filter(|&c| !self.is_history(c))
            .collect()
    }

    fn parent(&self, s: usize) -> usize {
        self.nodes[s].parent.unwrap_or(0)
    }

    /// Appendix D, getProperAncestors: the ancestors of `s` in ancestry order, up to and not
    /// including `upto`, or up to and including the root when `upto` is `None`.
    fn proper_ancestors(&self, s: usize, upto: Option<usize>) -> Vec<usize> {
        let mut out = Vec::new();
        if Some(s) == upto || upto.is_some_and(|u| self.is_descendant(u, s)) {
            return out;
        }
        let mut at = self.nodes[s].parent;
        while let Some(p) = at {
            if Some(p) == upto {
                break;
            }
            out.push(p);
            at = self.nodes[p].parent;
        }
        out
    }

    /// Appendix D, isDescendant: `a` is a child of `b`, or a child of a child, and so on.
    fn is_descendant(&self, a: usize, b: usize) -> bool {
        let mut at = self.nodes[a].parent;
        while let Some(p) = at {
            if p == b {
                return true;
            }
            at = self.nodes[p].parent;
        }
        false
    }

    /// The state the oracle is built over, for a node that is not the root.
    fn state(&self, s: usize) -> Option<&'a State> {
        self.nodes[s].state
    }

    /// The rows of a state, as transitions; a history state has none.
    fn rows(&self, s: usize) -> Vec<Trans<'a>> {
        let Some(state) = self.state(s) else {
            return Vec::new();
        };
        if self.is_history(s) {
            return Vec::new();
        }
        state
            .transitions
            .iter()
            .enumerate()
            .map(|(i, t)| Trans {
                source: s,
                row: Some(i),
                targets: self.resolve_all(&t.targets),
                internal: t.transition_type == TransitionType::Internal,
                actions: &t.actions,
            })
            .collect()
    }

    /// Where a row stands in document order, as a key that sorts the rows so: it stands
    /// inside its source, after the first `p` of the source's children, `p` the largest
    /// `children_before` of the row and the rows written before it, at most the children. So it
    /// stands right after the last state of the subtree of child `p - 1` (after the source's own
    /// start tag when `p` is 0), and of the rows right after one state the innermost source's
    /// come first, as the end tags close innermost first; then a source's rows in the order
    /// written.
    fn document_place(&self, t: &Trans<'_>) -> (usize, std::cmp::Reverse<usize>, usize) {
        let row = t.row.unwrap_or(0);
        let node = &self.nodes[t.source];
        let place = node.state.map_or(0, |state| {
            let reach = state
                .transitions
                .iter()
                .take(row + 1)
                .map(|t| t.children_before)
                .max()
                .unwrap_or(0);
            (reach as usize).min(node.children.len())
        });
        let mut after = t.source;
        if place > 0 {
            after = node.children[place - 1];
            while let Some(&last) = self.nodes[after].children.last() {
                after = last;
            }
        }
        let mut depth = 0;
        let mut at = node.parent;
        while let Some(p) = at {
            depth += 1;
            at = self.nodes[p].parent;
        }
        (after, std::cmp::Reverse(depth), row)
    }

    fn row(&self, source: usize, index: usize) -> Option<Trans<'a>> {
        self.rows(source).into_iter().nth(index)
    }

    /// The chart's initial transition. An empty initial list means the first top-level state
    /// (the crate's rule: the text gives no `initial` attribute a meaning when it is empty).
    fn initial_transition(&self) -> Trans<'a> {
        let targets = if self.chart.initial.is_empty() {
            self.child_states(0).into_iter().take(1).collect()
        } else {
            self.resolve_all(&self.chart.initial)
        };
        Trans {
            source: 0,
            row: None,
            targets,
            internal: false,
            actions: &[],
        }
    }

    /// The targets of a compound state's initial transition: its declared initial, else its
    /// first child state (section 3.6: "the first child in document order").
    fn initial_targets(&self, s: usize) -> Vec<usize> {
        let declared = self
            .state(s)
            .map(|state| self.resolve_all(&state.initial))
            .unwrap_or_default();
        if declared.is_empty() || self.fault == Fault::IgnoreDeclaredInitial {
            self.child_states(s).into_iter().take(1).collect()
        } else {
            declared
        }
    }

    /// The default transition of a history state: its targets and its content. Without one
    /// written, the crate's reading, which the text does not give (it requires the
    /// transition): the targets of the parent's default entry with no content, that is the
    /// parent's declared initial (its first child state when the initial names a history state
    /// or is empty) for a compound parent, and every child state for a parallel one.
    fn history_default(&self, h: usize) -> (Vec<usize>, &'a [Action]) {
        if let Some(t) = self.state(h).and_then(|s| s.transitions.first()) {
            return (self.resolve_all(&t.targets), &t.actions);
        }
        let p = self.parent(h);
        let targets = if self.is_parallel(p) {
            self.child_states(p)
        } else {
            let declared = self
                .state(p)
                .map(|state| self.resolve_all(&state.initial))
                .unwrap_or_default();
            if declared.is_empty() || declared.iter().any(|&d| self.is_history(d)) {
                self.child_states(p).into_iter().take(1).collect()
            } else {
                declared
            }
        };
        (targets, &[])
    }

    // ── Legal configurations and specifications, section 3.11 ──────────────

    /// Section 3.11: a legal state configuration. Reading: an id that names no `<state>`,
    /// `<parallel>` or `<final>` (a history state, which is a pseudo state, or no state at all)
    /// makes the configuration illegal, and a state's children are its child states.
    pub fn is_legal(&self, configuration: &[impl AsRef<str>]) -> bool {
        let mut set = BTreeSet::new();
        for id in configuration {
            match self.find(id.as_ref()) {
                Some(s) if !self.is_history(s) => {
                    set.insert(s);
                }
                _ => return false,
            }
        }
        self.is_legal_set(&set)
    }

    fn is_legal_set(&self, set: &BTreeSet<usize>) -> bool {
        // "The configuration contains exactly one child of the <scxml> element."
        if self
            .child_states(0)
            .iter()
            .filter(|c| set.contains(c))
            .count()
            != 1
        {
            return false;
        }
        // "The configuration contains one or more atomic states."
        if !set.iter().any(|&s| self.is_atomic(s)) {
            return false;
        }
        for &s in set {
            // "When the configuration contains an atomic state, it contains all of its <state>
            // and <parallel> ancestors."
            if self.is_atomic(s)
                && !self
                    .proper_ancestors(s, Some(0))
                    .iter()
                    .all(|a| set.contains(a))
            {
                return false;
            }
            let active = self
                .child_states(s)
                .into_iter()
                .filter(|c| set.contains(c))
                .count();
            // "When the configuration contains a non-atomic <state>, it contains one and only
            // one of the state's children."
            if self.is_compound(s)
                && active != 1
                && !(self.fault == Fault::LaxLegality && active > 1)
            {
                return false;
            }
            // "If the configuration contains a <parallel> state, it contains all of its
            // children."
            if self.is_parallel(s) && active != self.child_states(s).len() {
                return false;
            }
        }
        true
    }

    /// Section 3.11: a legal state specification, "a set of states such that 1) no state is an
    /// ancestor of any other state on the list, and 2) a full legal state configuration results
    /// when all ancestors and default initial descendants have been added". Reading: a history
    /// state stands for its default stored configuration, nothing being recorded, and the list
    /// is read as written and with each history state so replaced; an id that names no state
    /// makes the list illegal; an empty list is not a specification.
    pub fn is_legal_specification(&self, targets: &[impl AsRef<str>]) -> bool {
        self.is_legal_specification_under(targets, &BTreeMap::new())
    }

    /// [`Self::is_legal_specification`] with each history state replaced by what `record` (a map
    /// from a history state's id to the ids it holds) restores, or by its default when it holds
    /// nothing: section 3.10.2 has a transition into a history state "behave as if" it had taken
    /// that configuration "as its target", and section 3.11 asks a target to be a legal state
    /// specification.
    pub fn is_legal_specification_under(
        &self,
        targets: &[impl AsRef<str>],
        record: &BTreeMap<String, Vec<String>>,
    ) -> bool {
        let mut written = Vec::new();
        for id in targets {
            match self.find(id.as_ref()) {
                Some(s) => written.push(s),
                None => return false,
            }
        }
        if written.is_empty() {
            return false;
        }
        let record: BTreeMap<usize, BTreeSet<usize>> = record
            .iter()
            .filter_map(|(h, states)| {
                let h = self.find(h)?;
                Some((h, states.iter().filter_map(|s| self.find(s)).collect()))
            })
            .collect();
        let mut content = BTreeMap::new();
        let effective = self.substituted(&written, &record, &mut content);
        for list in [&written, &effective] {
            for &a in list.iter() {
                if list.iter().any(|&b| b != a && self.is_descendant(b, a)) {
                    return false;
                }
            }
        }
        let mut entering = Entering::default();
        for &s in &effective {
            self.add_descendant_states_to_enter(s, &record, &mut entering);
        }
        for &s in &effective {
            self.add_ancestor_states_to_enter(s, Some(0), &record, &mut entering);
        }
        self.is_legal_set(&entering.states)
    }

    // ── Transitions and their domains ───────────────────────────────────────

    /// Appendix D, getEffectiveTargetStates: the targets, each history state replaced by its
    /// record, or by the effective targets of its default transition when nothing is recorded.
    fn effective_target_states(
        &self,
        t: &Trans<'_>,
        record: &BTreeMap<usize, BTreeSet<usize>>,
    ) -> Vec<usize> {
        self.substituted(&t.targets, record, &mut BTreeMap::new())
    }

    /// Section 3.13's effective targets of the list `targets`: "the state or set of states
    /// specified by its 'target' attribute, with any history states being replaced by the
    /// corresponding stored state configuration or default stored state configuration", in
    /// the order met, without repeats. Each history state that takes its default adds the
    /// default's content to `content`, keyed by its parent and then by itself. Reading: a
    /// default that names a history state is replaced in turn, as getEffectiveTargetStates
    /// recurses; a chart the oracle runs holds no cycle of defaults.
    fn substituted(
        &self,
        targets: &[usize],
        record: &BTreeMap<usize, BTreeSet<usize>>,
        content: &mut BTreeMap<(usize, usize), &'a [Action]>,
    ) -> Vec<usize> {
        let mut out: Vec<usize> = Vec::new();
        let add = |s: usize, out: &mut Vec<usize>| {
            if !out.contains(&s) {
                out.push(s);
            }
        };
        for &s in targets {
            if !self.is_history(s) {
                add(s, &mut out);
            } else if self.fault == Fault::EnterHistoryParentByDefault {
                add(self.parent(s), &mut out);
            } else if let Some(recorded) = record.get(&s).filter(|r| !r.is_empty()) {
                for &r in recorded {
                    add(r, &mut out);
                }
            } else {
                let (default, actions) = self.history_default(s);
                // Reading: the pseudocode writes defaultHistoryContent[state.parent.id], so a
                // second history state of the same parent would replace the first one's
                // content. Section 3.10.2 has the transition behave as if it had taken each
                // history state's default and "MUST execute any executable content in the
                // transition after the parent state's onentry handlers", so each history
                // state's content is kept, keyed by the parent and then the history state.
                content.insert((self.parent(s), s), actions);
                for r in self.substituted(&default, record, content) {
                    add(r, &mut out);
                }
            }
        }
        out
    }

    /// Appendix D, getTransitionDomain. `None` for a transition without effective targets.
    /// Reading: the chart's initial transition, whose source is the root, has the root as its
    /// domain (findLCCA has no proper ancestor of the root to return).
    fn transition_domain(
        &self,
        t: &Trans<'_>,
        record: &BTreeMap<usize, BTreeSet<usize>>,
    ) -> Option<usize> {
        let tstates = self.effective_target_states(t, record);
        self.domain_over(t, tstates)
    }

    /// getTransitionDomain's rule over the target states `tstates` of `t`.
    fn domain_over(&self, t: &Trans<'_>, tstates: Vec<usize>) -> Option<usize> {
        if tstates.is_empty() {
            return None;
        }
        if t.source == 0 {
            return Some(0);
        }
        if t.internal
            && self.fault != Fault::InternalAsExternal
            && self.is_compound(t.source)
            && tstates.iter().all(|&s| self.is_descendant(s, t.source))
        {
            return Some(t.source);
        }
        let mut list = vec![t.source];
        list.extend(tstates);
        Some(self.find_lcca(&list))
    }

    /// Appendix D, findLCCA: the nearest proper ancestor of the head that is a compound state or
    /// the root and holds every other state of the list.
    fn find_lcca(&self, list: &[usize]) -> usize {
        let Some((&head, tail)) = list.split_first() else {
            return 0;
        };
        for anc in self.proper_ancestors(head, None) {
            if (anc == 0 || self.is_compound(anc))
                && tail.iter().all(|&s| self.is_descendant(s, anc))
            {
                return anc;
            }
        }
        0
    }

    // ── Entering ───────────────────────────────────────────────────────────

    /// Appendix D, addDescendantStatesToEnter, with no history arm: every history state is
    /// replaced before the descent (section 3.13, and see `compute_entry_set`). A compound
    /// state's initial targets are replaced in the same way, as a whole, before they are
    /// descended into.
    fn add_descendant_states_to_enter(
        &self,
        state: usize,
        record: &BTreeMap<usize, BTreeSet<usize>>,
        e: &mut Entering<'a>,
    ) {
        if self.is_history(state) {
            return;
        }
        if self.fault == Fault::EnterHistoryParentByDefault && e.states.contains(&state) {
            // The parent once: its initial may name the history state that stands for it.
            return;
        }
        e.states.insert(state);
        if self.is_compound(state) {
            e.default_entry.insert(state);
            let targets = self.substituted(
                &self.initial_targets(state),
                record,
                &mut e.default_history_content,
            );
            for &s in &targets {
                self.add_descendant_states_to_enter(s, record, e);
            }
            for &s in &targets {
                self.add_ancestor_states_to_enter(s, Some(state), record, e);
            }
        } else if self.is_parallel(state) {
            for child in self.child_states(state) {
                if !e.states.iter().any(|&s| self.is_descendant(s, child)) {
                    self.add_descendant_states_to_enter(child, record, e);
                }
            }
        }
    }

    /// Appendix D, addAncestorStatesToEnter.
    fn add_ancestor_states_to_enter(
        &self,
        state: usize,
        ancestor: Option<usize>,
        record: &BTreeMap<usize, BTreeSet<usize>>,
        e: &mut Entering<'a>,
    ) {
        for anc in self.proper_ancestors(state, ancestor) {
            if anc == 0 {
                // The root is never entered: it is no member of a configuration (Appendix D,
                // "configuration").
                continue;
            }
            e.states.insert(anc);
            if self.is_parallel(anc) && self.fault != Fault::SkipRegionCompletion {
                for child in self.child_states(anc) {
                    if !e.states.iter().any(|&s| self.is_descendant(s, child)) {
                        self.add_descendant_states_to_enter(child, record, e);
                    }
                }
            }
        }
    }

    /// Appendix D, computeEntrySet, with every history state replaced before the set is built.
    ///
    /// Reading: the effective targets (section 3.13), the targets with each history state
    /// replaced by its record or default, are descended into, then their ancestors are added up
    /// to the domain. Sections 3.10.2 and 3.13 have a transition into a history state behave
    /// "as if" it had taken the stored or default configuration "as its target". The
    /// pseudocode as written calls addDescendantStatesToEnter on the targets as written, and its
    /// history arm walks the restored states up to the history state's parent, completing the
    /// parent's parallel states, before the next target is visited: a region completed by
    /// default for one history state then gets a second child from the next, and the result
    /// depends on the order the list is written in.
    ///
    /// Reading: a transition enters only proper descendants of its domain, the subtree its exit
    /// set leaves, as the procedure's prose says: "Then add any ancestors that will be entered
    /// within the domain of the transition. (Ancestors outside of the domain of the transition
    /// will not have been exited.)" Each transition's states are collected apart and kept below
    /// its domain; the domains of the transitions of one microstep never nest, so no
    /// transition's states below its domain depend on another's. A default's content runs only
    /// when the microstep enters the default's parent.
    ///
    /// Reading: the domain is the one computeExitSet took, from `before`, the record as it
    /// stood before exitStates; history states are replaced from `record`, the record
    /// exitStates left. The pseudocode calls getTransitionDomain again here, after exitStates
    /// has recorded the states it exited, and for a row into a history state that has no record
    /// yet the two calls can give two domains. getTransitionDomain's prose names one domain for
    /// all states "exited or entered as a result of taking 'transition'", and section 3.13
    /// defines the exit set and the entry set in the configuration the transition is taken in.
    /// The case: a deep history state of a parallel state of one region, whose default names the
    /// region, and a row into it from inside the region. With no record, the domain lies above
    /// the parallel state, which is exited and records the source; the domain taken again from
    /// that record lies inside the region, and the parallel state would not be entered again.
    fn compute_entry_set(
        &self,
        transitions: &[Trans<'_>],
        before: &BTreeMap<usize, BTreeSet<usize>>,
        record: &BTreeMap<usize, BTreeSet<usize>>,
    ) -> Entering<'a> {
        let mut e = Entering::default();
        for t in transitions {
            let mut one = Entering::default();
            let effective = self.substituted(&t.targets, record, &mut one.default_history_content);
            for &s in &effective {
                self.add_descendant_states_to_enter(s, record, &mut one);
            }
            let ancestor = self.transition_domain(t, before);
            for &s in &effective {
                self.add_ancestor_states_to_enter(s, ancestor, record, &mut one);
            }
            let inside = |s: &usize| ancestor.is_none_or(|d| self.is_descendant(*s, d));
            e.states.extend(one.states.into_iter().filter(inside));
            e.default_entry
                .extend(one.default_entry.into_iter().filter(inside));
            e.default_history_content.extend(
                one.default_history_content
                    .into_iter()
                    .filter(|((parent, _), _)| inside(parent)),
            );
        }
        e
    }

    // ── Entry sets for the IR ───────────────────────────────────────────────

    fn entry(&self, t: &Trans<'_>) -> Entry {
        let empty = BTreeMap::new();
        let domain = match self.transition_domain(t, &empty) {
            None => Domain::None,
            Some(0) => Domain::Root,
            Some(s) => Domain::State(self.nodes[s].id.to_owned()),
        };
        let e = self.compute_entry_set(std::slice::from_ref(t), &empty, &empty);
        Entry {
            domain,
            states: self.ids(&e.states),
        }
    }

    /// The domain and statesToEnter of the row at `index` among the rows of `source`, with
    /// nothing recorded in history. `None` when there is no such row.
    pub fn entry_of(&self, source: &str, index: usize) -> Option<Entry> {
        let s = self.find(source)?;
        Some(self.entry(&self.row(s, index)?))
    }

    /// The domain and statesToEnter of the chart's initial transition.
    pub fn initial_entry(&self) -> Entry {
        self.entry(&self.initial_transition())
    }

    /// What entering `state` by default enters below it (addDescendantStatesToEnter with
    /// nothing recorded, the state itself left out), in document order; `None` for a state that
    /// is neither compound nor parallel.
    pub fn default_entry(&self, state: &str) -> Option<Vec<String>> {
        let s = self.find(state)?;
        if !self.is_compound(s) && !self.is_parallel(s) {
            return None;
        }
        let mut e = Entering::default();
        self.add_descendant_states_to_enter(s, &BTreeMap::new(), &mut e);
        e.states.remove(&s);
        Some(self.ids(&e.states))
    }

    /// What entering the history state `history` enters when nothing is recorded: its default
    /// transition's targets and what they bring, below the history state's parent, in document
    /// order; `None` for a state that is not a history state.
    pub fn history_default_entry(&self, history: &str) -> Option<Vec<String>> {
        let h = self.find(history)?;
        if !self.is_history(h) {
            return None;
        }
        let empty = BTreeMap::new();
        let mut e = Entering::default();
        let effective = self.substituted(&[h], &empty, &mut e.default_history_content);
        for &s in &effective {
            self.add_descendant_states_to_enter(s, &empty, &mut e);
        }
        for &s in &effective {
            self.add_ancestor_states_to_enter(s, Some(self.parent(h)), &empty, &mut e);
        }
        Some(self.ids(&e.states))
    }

    /// The effective targets of the history default of `history` when nothing is recorded, in
    /// document order.
    pub fn history_default_targets(&self, history: &str) -> Option<Vec<String>> {
        let h = self.find(history)?;
        if !self.is_history(h) {
            return None;
        }
        let (targets, _) = self.history_default(h);
        Some(
            targets
                .iter()
                .map(|&t| self.nodes[t].id.to_owned())
                .collect(),
        )
    }

    /// The domain getTransitionDomain gives the row at `index` of `source` with nothing
    /// recorded, a history target standing for its default.
    pub fn domain_of(&self, source: &str, index: usize) -> Option<Domain> {
        self.entry_of(source, index).map(|e| e.domain)
    }

    /// The domain getTransitionDomain's rule gives the row at `index` of `source` over its
    /// targets as written, a history target standing for itself rather than for the states it
    /// restores.
    pub fn domain_as_written(&self, source: &str, index: usize) -> Option<Domain> {
        let s = self.find(source)?;
        let t = self.row(s, index)?;
        Some(match self.domain_over(&t, t.targets.clone()) {
            None => Domain::None,
            Some(0) => Domain::Root,
            Some(d) => Domain::State(self.nodes[d].id.to_owned()),
        })
    }

    // ── Runs ────────────────────────────────────────────────────────────────

    fn start_run<'h>(
        &'h self,
        configuration: &[impl AsRef<str>],
        history: &BTreeMap<String, Vec<String>>,
        host: &'h dyn Host,
    ) -> Run<'h, 'a> {
        let configuration: BTreeSet<usize> = configuration
            .iter()
            .filter_map(|id| self.find(id.as_ref()))
            .collect();
        let history = history
            .iter()
            .filter_map(|(h, states)| {
                let h = self.find(h)?;
                Some((h, states.iter().filter_map(|s| self.find(s)).collect()))
            })
            .collect();
        Run {
            oracle: self,
            host,
            configuration,
            history,
            internal: VecDeque::new(),
            actions: Vec::new(),
            exit_actions: Vec::new(),
            microsteps: 0,
            running: true,
            livelock: false,
        }
    }

    /// Appendix D, interpret: the chart's initial transition entered as enterStates does,
    /// then the macrostep. The data model and the chart's script are the caller's.
    pub fn initial(&self, host: &dyn Host) -> Answer {
        let none: [&str; 0] = [];
        let mut run = self.start_run(&none, &BTreeMap::new(), host);
        run.enter_states(&[self.initial_transition()], &BTreeMap::new());
        run.macrostep();
        run.answer()
    }

    /// Appendix D, mainEventLoop for one external event `event` from `configuration` and the
    /// history record `history`: selectTransitions, the microstep, then the macrostep. A
    /// configuration that holds a top-level final state is halted (reading: the text stops
    /// processing there, so a further event does nothing).
    pub fn step(
        &self,
        configuration: &[impl AsRef<str>],
        history: &BTreeMap<String, Vec<String>>,
        event: &str,
        host: &dyn Host,
    ) -> Answer {
        let mut run = self.start_run(configuration, history, host);
        if run.is_halted() {
            let mut answer = run.answer();
            answer.halted = true;
            return answer;
        }
        let enabled = run.select_transitions(Some(event));
        if !enabled.is_empty() {
            run.microstep(enabled);
        }
        run.macrostep();
        run.answer()
    }

    /// The crate's rule for a row with a delay, which the text does not have: the caller fires
    /// it, and it then runs one microstep of that row alone and the macrostep. `None` when its
    /// source is not active or its guard or quorum does not hold.
    pub fn fire(
        &self,
        configuration: &[impl AsRef<str>],
        history: &BTreeMap<String, Vec<String>>,
        source: &str,
        index: usize,
        host: &dyn Host,
    ) -> Option<Answer> {
        let s = self.find(source)?;
        let row = self.row(s, index)?;
        let mut run = self.start_run(configuration, history, host);
        if run.is_halted() || !run.configuration.contains(&s) || !run.condition_match(&row) {
            return None;
        }
        run.microstep(vec![row]);
        run.macrostep();
        Some(run.answer())
    }
}

/// What computeEntrySet fills: statesToEnter, statesForDefaultEntry and
/// defaultHistoryContent, keyed by the history state's parent and then by the history state
/// that owns the content, so that a parent's contents are read in the document order of its
/// history states.
#[derive(Default)]
struct Entering<'a> {
    states: BTreeSet<usize>,
    default_entry: BTreeSet<usize>,
    default_history_content: BTreeMap<(usize, usize), &'a [Action]>,
}

/// The kind of a state as the text classifies it.
fn classify(state: &State) -> Kind {
    match state.kind {
        StateKind::Parallel => Kind::Parallel,
        StateKind::Final => Kind::Final,
        StateKind::History(kind) => Kind::History {
            deep: kind == HistoryKind::Deep,
        },
        StateKind::Atomic | StateKind::Compound => {
            // Appendix D: "compound state: A state of type <state> with at least one child
            // state"; a history child is a pseudo state.
            if state
                .children
                .iter()
                .any(|c| !matches!(c.kind, StateKind::History(_)))
            {
                Kind::Compound
            } else {
                Kind::Atomic
            }
        }
    }
}

/// The descriptors of an event attribute, split at the four white space characters of XML.
fn descriptors(event: &str) -> Vec<&str> {
    event
        .split([' ', '\t', '\n', '\r'])
        .filter(|d| !d.is_empty())
        .collect()
}

/// Section 3.12.1: a descriptor matches a name when its tokens are the name's tokens or a
/// prefix of them; `*` matches every name, and a trailing `.*` or `.` matches zero or more
/// tokens, as the descriptor without it does.
pub fn descriptor_matches(descriptor: &str, name: &str) -> bool {
    if descriptor == "*" {
        return true;
    }
    let trimmed = descriptor
        .strip_suffix(".*")
        .or_else(|| descriptor.strip_suffix('.'))
        .unwrap_or(descriptor);
    let want: Vec<&str> = trimmed.split('.').collect();
    let have: Vec<&str> = name.split('.').collect();
    want.len() <= have.len() && want.iter().zip(&have).all(|(w, h)| w == h)
}

/// The text a host is asked about: its ends trimmed. A guard empty after trimming is no guard
/// (the crate's reading: the text leaves a guard's form to the data model).
fn trimmed(text: &str) -> &str {
    text.trim()
}

/// One run of the procedures: the global variables of Appendix D that a run changes.
struct Run<'h, 'a> {
    oracle: &'h Oracle<'a>,
    host: &'h dyn Host,
    configuration: BTreeSet<usize>,
    history: BTreeMap<usize, BTreeSet<usize>>,
    internal: VecDeque<String>,
    actions: Vec<Item>,
    exit_actions: Vec<Item>,
    microsteps: usize,
    running: bool,
    livelock: bool,
}

impl<'a> Run<'_, 'a> {
    fn answer(&self) -> Answer {
        let o = self.oracle;
        Answer {
            configuration: o.ids(&self.configuration),
            history: self
                .history
                .iter()
                .map(|(&h, states)| (o.nodes[h].id.to_owned(), o.ids(states)))
                .collect(),
            actions: self.actions.clone(),
            microsteps: self.microsteps,
            halted: !self.running && !self.livelock,
            exit_actions: self.exit_actions.clone(),
            livelock: self.livelock,
        }
    }

    /// A top-level final state is active.
    fn is_halted(&self) -> bool {
        let o = self.oracle;
        o.child_states(0)
            .into_iter()
            .any(|s| o.is_final(s) && self.configuration.contains(&s))
    }

    /// Appendix D, conditionMatch, with the crate's quorum: a row with a quorum is enabled only
    /// when its guard holds and the host also answers that the quorum is met.
    fn condition_match(&self, t: &Trans<'_>) -> bool {
        let o = self.oracle;
        let Some((index, row)) = t
            .row
            .and_then(|i| Some((i, o.state(t.source)?.transitions.get(i)?)))
        else {
            return true;
        };
        let guard = row.guard.as_deref().map(trimmed).unwrap_or("");
        if !guard.is_empty() && !self.host.guard(guard) {
            return false;
        }
        row.quorum
            .is_none_or(|required| self.host.quorum(o.nodes[t.source].id, index, required))
    }

    /// Appendix D, nameMatch: one of the row's descriptors matches the event's name.
    fn name_match(&self, event: &str, name: &str) -> bool {
        descriptors(event).into_iter().any(|d| {
            if self.oracle.fault == Fault::MatchWholeName {
                d == name
            } else {
                descriptor_matches(d, name)
            }
        })
    }

    /// Appendix D, selectEventlessTransitions (`event` is `None`) and selectTransitions.
    /// The crate's delay rule: a row with a delay and no event is never selected as an eventless
    /// transition; a row with a delay and an event is selected by that event.
    fn select_transitions(&self, event: Option<&str>) -> Vec<Trans<'a>> {
        let o = self.oracle;
        let mut enabled: Vec<Trans<'a>> = Vec::new();
        let atomic: Vec<usize> = self
            .configuration
            .iter()
            .copied()
            .filter(|&s| o.is_atomic(s))
            .collect();
        for state in atomic {
            let mut chain = vec![state];
            chain.extend(o.proper_ancestors(state, None));
            'outer: for s in chain {
                for t in o.rows(s) {
                    let Some(row) = t.row.and_then(|i| o.state(s)?.transitions.get(i)) else {
                        continue;
                    };
                    let selected = match (event, row.event.as_deref()) {
                        (None, None) => row.delay.is_none() && self.condition_match(&t),
                        (Some(name), Some(attr)) => {
                            self.name_match(attr, name) && self.condition_match(&t)
                        }
                        _ => false,
                    };
                    if selected {
                        if !enabled.iter().any(|e| e.same(&t)) {
                            enabled.push(t);
                        }
                        break 'outer;
                    }
                }
            }
        }
        self.remove_conflicting_transitions(enabled)
    }

    /// Appendix D, removeConflictingTransitions.
    fn remove_conflicting_transitions(&self, enabled: Vec<Trans<'a>>) -> Vec<Trans<'a>> {
        let o = self.oracle;
        if o.fault == Fault::KeepConflicting {
            return enabled;
        }
        let mut filtered: Vec<Trans<'a>> = Vec::new();
        for t1 in enabled {
            let mut preempted = false;
            let mut remove: Vec<Trans<'a>> = Vec::new();
            let exit1 = self.compute_exit_set(std::slice::from_ref(&t1));
            for t2 in &filtered {
                let exit2 = self.compute_exit_set(std::slice::from_ref(t2));
                if exit1.intersection(&exit2).next().is_some() {
                    if o.is_descendant(t1.source, t2.source) {
                        remove.push(t2.clone());
                    } else {
                        preempted = true;
                        break;
                    }
                }
            }
            if !preempted {
                filtered.retain(|t| !remove.iter().any(|r| r.same(t)));
                filtered.push(t1);
            }
        }
        filtered
    }

    /// Appendix D, computeExitSet.
    fn compute_exit_set(&self, transitions: &[Trans<'_>]) -> BTreeSet<usize> {
        let o = self.oracle;
        let mut exit = BTreeSet::new();
        for t in transitions {
            if t.targets.is_empty() {
                continue;
            }
            if let Some(domain) = o.transition_domain(t, &self.history) {
                for &s in &self.configuration {
                    if o.is_descendant(s, domain) {
                        exit.insert(s);
                    }
                }
            }
        }
        exit
    }

    /// Appendix D, microstep: exitStates, executeTransitionContent, enterStates. The bound on
    /// the microsteps of a macrostep is the crate's (the text lets a macrostep run for ever):
    /// the microstep past it is not taken, and the run answers a livelock.
    fn microstep(&mut self, enabled: Vec<Trans<'a>>) {
        let bound = if self.oracle.fault == Fault::BoundOffByOne {
            self.oracle.bound.saturating_sub(1)
        } else {
            self.oracle.bound
        };
        if self.microsteps >= bound {
            self.livelock = true;
            self.running = false;
            return;
        }
        self.microsteps += 1;
        let before = self.history.clone();
        self.exit_states(&enabled);
        // Appendix D, executeTransitionContent, in the order section 3.13 gives: "execute the
        // executable content contained in the transitions in document order". The pseudocode
        // runs it in the order of `enabled`, the order of selection.
        let mut in_document_order: Vec<&Trans<'a>> = enabled.iter().collect();
        in_document_order.sort_by_key(|t| self.oracle.document_place(t));
        for t in in_document_order {
            let owner = self.oracle.nodes[t.source].id;
            self.execute_content(Phase::Transition, owner, t.actions, false);
        }
        self.enter_states(&enabled, &before);
    }

    /// Appendix D, exitStates: the history record of every state exited first, then each
    /// state's exit actions in exit order (reverse document order), and its removal.
    fn exit_states(&mut self, enabled: &[Trans<'_>]) {
        let o = self.oracle;
        let mut to_exit: Vec<usize> = self.compute_exit_set(enabled).into_iter().collect();
        if o.fault != Fault::ExitInDocumentOrder {
            to_exit.reverse();
        }
        for &s in &to_exit {
            for &h in &o.nodes[s].children {
                let Kind::History { deep } = o.nodes[h].kind else {
                    continue;
                };
                let recorded: BTreeSet<usize> = if deep && o.fault != Fault::RecordDeepAsShallow {
                    self.configuration
                        .iter()
                        .copied()
                        .filter(|&s0| o.is_atomic(s0) && o.is_descendant(s0, s))
                        .collect()
                } else {
                    self.configuration
                        .iter()
                        .copied()
                        .filter(|&s0| o.nodes[s0].parent == Some(s))
                        .collect()
                };
                self.history.insert(h, recorded);
            }
        }
        for &s in &to_exit {
            if let Some(state) = o.state(s) {
                self.execute_content(Phase::Exit, o.nodes[s].id, &state.on_exit, false);
            }
            self.configuration.remove(&s);
        }
    }

    /// Appendix D, enterStates, with `before`, the history record as it stood before the
    /// microstep's exits, from which each transition's domain is taken (see
    /// `Oracle::compute_entry_set`).
    fn enter_states(&mut self, enabled: &[Trans<'_>], before: &BTreeMap<usize, BTreeSet<usize>>) {
        let o = self.oracle;
        let entering = o.compute_entry_set(enabled, before, &self.history);
        for &s in &entering.states {
            self.configuration.insert(s);
            let Some(state) = o.state(s) else {
                continue;
            };
            self.execute_content(Phase::Entry, o.nodes[s].id, &state.on_entry, false);
            if entering.default_entry.contains(&s) {
                // The content of the <initial> element's transition; the crate reads its owner
                // as the state, in the transition phase.
                self.execute_content(
                    Phase::Transition,
                    o.nodes[s].id,
                    &state.initial_actions,
                    false,
                );
            }
            for (&(_, h), &content) in entering.default_history_content.range((s, 0)..(s + 1, 0)) {
                // The content of each history default of `s`, in the document order of the
                // history states; the crate reads its owner as the history state, in the
                // transition phase.
                self.execute_content(Phase::Transition, o.nodes[h].id, content, false);
            }
            if o.is_final(s) {
                let parent = o.parent(s);
                if parent == 0 {
                    if o.fault != Fault::NoHalt {
                        self.running = false;
                    }
                } else if o.fault != Fault::NoDoneEvents {
                    self.internal
                        .push_back(format!("done.state.{}", o.nodes[parent].id));
                    // Appendix D looks at the grandparent only. Section 3.1.3 counts a
                    // parallel state whose children are all final as final itself, and the
                    // crate reads it so: walking up from the parent, each parallel ancestor
                    // whose children are all in final states completes, innermost first, and
                    // the walk stops at the first ancestor that does not.
                    let mut below = parent;
                    loop {
                        let above = o.parent(below);
                        if !o.is_parallel(above)
                            || !o
                                .child_states(above)
                                .into_iter()
                                .all(|c| self.is_in_final_state(c))
                        {
                            break;
                        }
                        self.internal
                            .push_back(format!("done.state.{}", o.nodes[above].id));
                        below = above;
                    }
                }
            }
        }
    }

    /// Appendix D, isInFinalState.
    fn is_in_final_state(&self, s: usize) -> bool {
        let o = self.oracle;
        if o.is_compound(s) {
            o.child_states(s)
                .into_iter()
                .any(|c| o.is_final(c) && self.configuration.contains(&c))
        } else if o.is_parallel(s) {
            o.child_states(s)
                .into_iter()
                .all(|c| self.is_in_final_state(c))
        } else {
            false
        }
    }

    /// The rest of mainEventLoop's macrostep: eventless transitions, then the internal queue,
    /// until no transition is enabled and the queue is empty, or the run halts. When it halts,
    /// exitInterpreter's exit actions, in exit order.
    fn macrostep(&mut self) {
        while self.running {
            let mut enabled = self.select_transitions(None);
            if enabled.is_empty() {
                if self.oracle.fault == Fault::DropInternalQueue {
                    self.internal.clear();
                }
                match self.internal.pop_front() {
                    None => break,
                    Some(event) => enabled = self.select_transitions(Some(&event)),
                }
            }
            if !enabled.is_empty() {
                self.microstep(enabled);
            }
        }
        if !self.running && !self.livelock {
            // Appendix D, exitInterpreter.
            let o = self.oracle;
            let active: Vec<usize> = self.configuration.iter().rev().copied().collect();
            for s in active {
                if let Some(state) = o.state(s) {
                    self.execute_content(Phase::Exit, o.nodes[s].id, &state.on_exit, true);
                }
            }
        }
    }

    /// executeContent: each top-level action of `block` is reported as one item, and the
    /// actions below `<if>` and `<foreach>` are walked through the host's answers to find the
    /// events the internal queue receives.
    fn execute_content(&mut self, phase: Phase, owner: &str, block: &[Action], at_exit: bool) {
        for action in block {
            let item = Item {
                phase,
                state: owner.to_owned(),
                action: action.clone(),
            };
            if at_exit {
                self.exit_actions.push(item);
            } else {
                self.actions.push(item);
            }
            self.walk(action);
        }
    }

    /// The events an action places on the internal queue: a `<raise>` (section 4.2), and a
    /// `<send>` to `#_internal` (section C.1) whose event is written as a value. Readings: a
    /// send with a delay is the caller's, who schedules it; a send that names a type other than
    /// the SCXML Event I/O Processor's is the caller's; a send whose event is an expression is
    /// the caller's, who evaluates it.
    fn walk(&mut self, action: &Action) {
        match &action.kind {
            ActionKind::Raise { event } => self.internal.push_back(event.to_string()),
            ActionKind::Send {
                message:
                    SendMessage::Event {
                        event: ValueOrExpr::Value(name),
                        ..
                    },
                target: Some(ValueOrExpr::Value(target)),
                send_type,
                delay: None,
                ..
            } if target.as_str() == "#_internal"
                && match send_type {
                    None => true,
                    Some(ValueOrExpr::Value(t)) => t.as_str() == SCXML_EVENT_PROCESSOR,
                    Some(ValueOrExpr::Expr(_)) => false,
                } =>
            {
                self.internal.push_back(name.to_string());
            }
            ActionKind::If {
                cond,
                actions,
                else_ifs,
                else_actions,
            } => {
                // Section 4.3: the first branch whose condition holds, else the <else>.
                let chosen: Option<&[Action]> = if self.host.condition(trimmed(cond)) {
                    Some(actions.as_slice())
                } else {
                    else_ifs
                        .iter()
                        .find(|b| self.host.condition(trimmed(&b.cond)))
                        .map(|b| b.actions.as_slice())
                        .or(else_actions.as_deref())
                };
                for inner in chosen.unwrap_or(&[]) {
                    self.walk(inner);
                }
            }
            ActionKind::Foreach { array, actions, .. } => {
                for _ in 0..self.host.items(array) {
                    for inner in actions {
                        self.walk(inner);
                    }
                }
            }
            _ => {}
        }
    }
}
