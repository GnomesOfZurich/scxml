//! A reference explorer of the W3C SCXML entry and exit rules, written from
//! the algorithm of Appendix D of the standard (enterStates, exitStates,
//! computeEntrySet, addDescendantStatesToEnter, addAncestorStatesToEnter,
//! getTransitionDomain, findLCCA, getEffectiveTargetStates and the history
//! record), and nothing else: it does not share code or structure with the
//! rule in `validate`.
//!
//! Every guard is taken as satisfiable and every event as possible in any
//! order, so a transition can be taken in any configuration in which its
//! source is active. Transitions are taken one at a time. The explorer
//! visits every reachable pair of configuration and history record breadth
//! first, and reports the states that some configuration contains and the
//! states that some move exits.
//!
//! Test code only: it is exponential in the size of the chart and meant for
//! small charts.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use scxml::model::{HistoryKind, StateKind, Statechart, TransitionType};

type Id = usize;
/// The history record: history state → the states it restores.
type Record = BTreeMap<Id, BTreeSet<Id>>;
/// A configuration and the history record beside it.
type Pair = (BTreeSet<Id>, Record);

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// The `<scxml>` element.
    Root,
    State,
    Parallel,
    Final,
    History {
        deep: bool,
    },
}

struct Node {
    id: String,
    kind: Kind,
    parent: Option<Id>,
    children: Vec<Id>,
    /// Transitions: targets and whether the type is internal.
    transitions: Vec<(Vec<Id>, bool)>,
    /// The targets of the initial transition (`initial` attribute or
    /// `<initial>` element), empty when none is declared.
    initial: Vec<Id>,
}

/// What the explorer finds: the states some reachable configuration
/// contains, and the states some move from a reachable configuration exits.
pub struct Explored {
    pub entered: BTreeSet<String>,
    pub exited: BTreeSet<String>,
}

/// A chart as the explorer sees it: node 0 is the `<scxml>` element.
pub struct Chart {
    nodes: Vec<Node>,
}

impl Chart {
    /// Build from the model. Ids are taken to be unique; an unknown target
    /// is left out.
    pub fn new(chart: &Statechart) -> Self {
        let mut nodes = vec![Node {
            id: String::from("<scxml>"),
            kind: Kind::Root,
            parent: None,
            children: Vec::new(),
            transitions: Vec::new(),
            initial: Vec::new(),
        }];
        let mut by_id: HashMap<String, Id> = HashMap::new();
        let mut pending: Vec<(Id, &scxml::State)> = Vec::new();
        let mut stack: Vec<(Option<Id>, &scxml::State)> =
            chart.states.iter().rev().map(|s| (Some(0), s)).collect();
        while let Some((parent, state)) = stack.pop() {
            let kind = match state.kind {
                StateKind::Atomic | StateKind::Compound => Kind::State,
                StateKind::Parallel => Kind::Parallel,
                StateKind::Final => Kind::Final,
                StateKind::History(h) => Kind::History {
                    deep: h == HistoryKind::Deep,
                },
            };
            let id = nodes.len();
            nodes.push(Node {
                id: state.id.to_string(),
                kind,
                parent,
                children: Vec::new(),
                transitions: Vec::new(),
                initial: Vec::new(),
            });
            if let Some(p) = parent {
                nodes[p].children.push(id);
            }
            by_id.entry(state.id.to_string()).or_insert(id);
            pending.push((id, state));
            for child in state.children.iter().rev() {
                stack.push((Some(id), child));
            }
        }
        for (id, state) in pending {
            nodes[id].transitions = state
                .transitions
                .iter()
                .map(|t| {
                    let targets = resolve(&by_id, t.targets.iter().map(|x| x.as_str()));
                    (targets, t.transition_type == TransitionType::Internal)
                })
                .collect();
            nodes[id].initial = resolve(&by_id, state.initial.iter().map(|x| x.as_str()));
        }
        nodes[0].initial = resolve(&by_id, chart.initial.iter().map(|i| i.as_str()));
        Chart { nodes }
    }

    fn kind(&self, s: Id) -> Kind {
        self.nodes[s].kind
    }

    fn parent(&self, s: Id) -> Option<Id> {
        self.nodes[s].parent
    }

    /// getChildStates: the `<state>`, `<parallel>` and `<final>` children.
    fn child_states(&self, s: Id) -> impl Iterator<Item = Id> + '_ {
        self.nodes[s]
            .children
            .iter()
            .copied()
            .filter(|&c| !matches!(self.kind(c), Kind::History { .. }))
    }

    /// isCompoundState: a `<state>` with child states.
    fn is_compound(&self, s: Id) -> bool {
        self.kind(s) == Kind::State && self.child_states(s).next().is_some()
    }

    /// isAtomicState: a `<state>` or `<final>` without child states.
    fn is_atomic(&self, s: Id) -> bool {
        matches!(self.kind(s), Kind::State | Kind::Final) && self.child_states(s).next().is_none()
    }

    /// isDescendant(s, anc): `s` lies strictly inside `anc`.
    fn is_descendant(&self, s: Id, anc: Id) -> bool {
        let mut at = self.parent(s);
        while let Some(p) = at {
            if p == anc {
                return true;
            }
            at = self.parent(p);
        }
        false
    }

    /// getProperAncestors(s, stop): the ancestors of `s`, nearest first, up
    /// to and excluding `stop`; with no `stop`, up to and including the
    /// `<scxml>` element.
    fn proper_ancestors(&self, s: Id, stop: Option<Id>) -> Vec<Id> {
        let mut out = Vec::new();
        let mut at = self.parent(s);
        while let Some(p) = at {
            if Some(p) == stop {
                break;
            }
            out.push(p);
            at = self.parent(p);
        }
        out
    }

    /// The targets of a compound state's initial transition: the declared
    /// initial, otherwise the first child state in document order.
    fn initial_targets(&self, s: Id) -> Vec<Id> {
        if !self.nodes[s].initial.is_empty() {
            return self.nodes[s].initial.clone();
        }
        self.child_states(s).take(1).collect()
    }

    /// The targets of a history state's transition (its default).
    fn history_default(&self, h: Id) -> Vec<Id> {
        self.nodes[h]
            .transitions
            .first()
            .map(|(t, _)| t.clone())
            .unwrap_or_default()
    }

    /// getEffectiveTargetStates.
    fn effective_targets(&self, targets: &[Id], record: &Record, seen: &mut Vec<Id>) -> Vec<Id> {
        let mut out: Vec<Id> = Vec::new();
        for &s in targets {
            if matches!(self.kind(s), Kind::History { .. }) {
                if let Some(value) = record.get(&s) {
                    for &v in value {
                        if !out.contains(&v) {
                            out.push(v);
                        }
                    }
                } else if !seen.contains(&s) {
                    seen.push(s);
                    for v in self.effective_targets(&self.history_default(s), record, seen) {
                        if !out.contains(&v) {
                            out.push(v);
                        }
                    }
                }
            } else if !out.contains(&s) {
                out.push(s);
            }
        }
        out
    }

    /// getTransitionDomain, with findLCCA. `None` when the transition has
    /// no effective target.
    fn domain(&self, source: Id, targets: &[Id], internal: bool, record: &Record) -> Option<Id> {
        let tstates = self.effective_targets(targets, record, &mut Vec::new());
        if tstates.is_empty() {
            return None;
        }
        if internal
            && self.is_compound(source)
            && tstates.iter().all(|&s| self.is_descendant(s, source))
        {
            return Some(source);
        }
        for anc in self.proper_ancestors(source, None) {
            let candidate = anc == 0 || self.is_compound(anc);
            if candidate && tstates.iter().all(|&s| self.is_descendant(s, anc)) {
                return Some(anc);
            }
        }
        Some(0)
    }

    /// addDescendantStatesToEnter.
    fn add_descendants(&self, s: Id, to_enter: &mut Vec<Id>, record: &Record, depth: usize) {
        if depth > self.nodes.len() * 4 {
            return;
        }
        if matches!(self.kind(s), Kind::History { .. }) {
            let targets: Vec<Id> = match record.get(&s) {
                Some(value) => value.iter().copied().collect(),
                None => self.history_default(s),
            };
            let parent = self.parent(s);
            for &t in &targets {
                self.add_descendants(t, to_enter, record, depth + 1);
            }
            for &t in &targets {
                self.add_ancestors(t, parent, to_enter, record, depth + 1);
            }
            return;
        }
        if !to_enter.contains(&s) {
            to_enter.push(s);
        }
        if self.is_compound(s) {
            let targets = self.initial_targets(s);
            for &t in &targets {
                self.add_descendants(t, to_enter, record, depth + 1);
            }
            for &t in &targets {
                self.add_ancestors(t, Some(s), to_enter, record, depth + 1);
            }
        } else if self.kind(s) == Kind::Parallel {
            for child in self.child_states(s) {
                if !to_enter.iter().any(|&e| self.is_descendant(e, child)) {
                    self.add_descendants(child, to_enter, record, depth + 1);
                }
            }
        }
    }

    /// addAncestorStatesToEnter. The `<scxml>` element is never entered.
    fn add_ancestors(
        &self,
        s: Id,
        ancestor: Option<Id>,
        to_enter: &mut Vec<Id>,
        record: &Record,
        depth: usize,
    ) {
        for anc in self.proper_ancestors(s, ancestor) {
            if anc == 0 {
                break;
            }
            if !to_enter.contains(&anc) {
                to_enter.push(anc);
            }
            if self.kind(anc) == Kind::Parallel {
                for child in self.child_states(anc) {
                    if !to_enter.iter().any(|&e| self.is_descendant(e, child)) {
                        self.add_descendants(child, to_enter, record, depth + 1);
                    }
                }
            }
        }
    }

    /// computeEntrySet for one transition, keeping only the proper
    /// descendants of the transition's domain: the subtree the transition
    /// exits, as computeEntrySet's prose reads ("Ancestors outside of the
    /// domain of the transition will not have been exited"). The history arm
    /// of addDescendantStatesToEnter, as written, walks a history state's
    /// restored states up to its parent, which may lie above the domain.
    fn entry_set(&self, source: Id, targets: &[Id], internal: bool, record: &Record) -> Vec<Id> {
        let mut to_enter = Vec::new();
        for &t in targets {
            self.add_descendants(t, &mut to_enter, record, 0);
        }
        let domain = self.domain(source, targets, internal, record);
        for t in self.effective_targets(targets, record, &mut Vec::new()) {
            self.add_ancestors(t, domain, &mut to_enter, record, 0);
        }
        if let Some(d) = domain {
            to_enter.retain(|&s| self.is_descendant(s, d));
        }
        to_enter
    }

    /// One microstep: exitStates (with the history record), then
    /// enterStates. Returns the next configuration and record, and the
    /// states the microstep exits.
    fn take(
        &self,
        config: &BTreeSet<Id>,
        record: &Record,
        source: Id,
        targets: &[Id],
        internal: bool,
    ) -> Option<(Pair, Vec<Id>)> {
        let domain = self.domain(source, targets, internal, record)?;
        let exit: Vec<Id> = config
            .iter()
            .copied()
            .filter(|&s| self.is_descendant(s, domain))
            .collect();
        let mut record = record.clone();
        for &s in &exit {
            for &h in &self.nodes[s].children {
                if let Kind::History { deep } = self.kind(h) {
                    let value = config
                        .iter()
                        .copied()
                        .filter(|&c| {
                            if deep {
                                self.is_atomic(c) && self.is_descendant(c, s)
                            } else {
                                self.parent(c) == Some(s)
                            }
                        })
                        .collect();
                    record.insert(h, value);
                }
            }
        }
        let mut next: BTreeSet<Id> = config.clone();
        for s in &exit {
            next.remove(s);
        }
        next.extend(self.entry_set(source, targets, internal, &record));
        Some(((next, record), exit))
    }

    /// Whether the machine has stopped: a top-level final state is active.
    fn halted(&self, config: &BTreeSet<Id>) -> bool {
        config
            .iter()
            .any(|&s| self.kind(s) == Kind::Final && self.parent(s) == Some(0))
    }

    /// The ids of the states (history states left out) that some reachable
    /// configuration contains, or `None` when more than `limit` pairs of
    /// configuration and record are reachable.
    pub fn entered(&self, limit: usize) -> Option<BTreeSet<String>> {
        self.explore(limit).map(|e| e.entered)
    }

    /// The states that some reachable configuration contains and the states
    /// that some move from a reachable configuration exits, each by id with
    /// history states left out, or `None` when more than `limit` pairs of
    /// configuration and record are reachable.
    pub fn explore(&self, limit: usize) -> Option<Explored> {
        let empty = Record::new();
        let mut start = Vec::new();
        for &t in &self.nodes[0].initial {
            self.add_descendants(t, &mut start, &empty, 0);
        }
        for t in self.effective_targets(&self.nodes[0].initial, &empty, &mut Vec::new()) {
            self.add_ancestors(t, Some(0), &mut start, &empty, 0);
        }
        let start: BTreeSet<Id> = start.into_iter().collect();

        let mut ever: HashSet<Id> = start.iter().copied().collect();
        let mut left: HashSet<Id> = HashSet::new();
        let mut seen: HashSet<(BTreeSet<Id>, Record)> = HashSet::new();
        let mut queue = VecDeque::new();
        seen.insert((start.clone(), empty.clone()));
        queue.push_back((start, empty));
        while let Some((config, record)) = queue.pop_front() {
            if self.halted(&config) {
                continue;
            }
            for &source in &config {
                for (targets, internal) in &self.nodes[source].transitions {
                    if targets.is_empty() {
                        continue;
                    }
                    let Some((next, exit)) =
                        self.take(&config, &record, source, targets, *internal)
                    else {
                        continue;
                    };
                    left.extend(exit);
                    if seen.insert(next.clone()) {
                        ever.extend(next.0.iter().copied());
                        if seen.len() > limit {
                            return None;
                        }
                        queue.push_back(next);
                    }
                }
            }
        }
        let ids = |set: &HashSet<Id>| -> BTreeSet<String> {
            self.nodes
                .iter()
                .enumerate()
                .filter(|(i, n)| {
                    set.contains(i) && !matches!(n.kind, Kind::History { .. } | Kind::Root)
                })
                .map(|(_, n)| n.id.clone())
                .collect()
        };
        Some(Explored {
            entered: ids(&ever),
            exited: ids(&left),
        })
    }

    /// The ids of every state that is not a history state, in document order.
    pub fn state_ids(&self) -> Vec<String> {
        self.nodes
            .iter()
            .filter(|n| !matches!(n.kind, Kind::History { .. } | Kind::Root))
            .map(|n| n.id.clone())
            .collect()
    }
}

/// The ids of `names` that name a state.
fn resolve<'x>(by_id: &HashMap<String, Id>, names: impl Iterator<Item = &'x str>) -> Vec<Id> {
    names.filter_map(|n| by_id.get(n).copied()).collect()
}
