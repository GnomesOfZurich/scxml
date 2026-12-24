//! The structural pass shared by `resolve` and validation: the first checks
//! of `validate`, written once for a sink that keeps the first error and for
//! one that collects them.

use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{HashMap, HashSet};

use crate::error::{Field, Limit, Result, ScxmlError, TextFault};
use crate::model::action::nested_lists;
use crate::model::transition::TransitionType;
use crate::model::{
    Action, ActionKind, DoneData, HistoryKind, State, StateKind, Statechart, Visit, is_xml_space,
};

// ── Error sink ─────────────────────────────────────────────────────────────────

/// Most errors a collecting [`Sink`] lists before it stops collecting.
pub(crate) const MAX_COLLECTED_ERRORS: usize = 1000;

/// Returned by [`Sink::push`] when the sink wants no more errors.
pub(crate) struct Stop;

/// Where the rules report: either it keeps the first error and stops the
/// run, or it collects up to [`MAX_COLLECTED_ERRORS`] and counts the rest.
pub(crate) struct Sink {
    first_only: bool,
    errors: Vec<ScxmlError>,
    omitted: usize,
    /// The pre-order position of the state the rules are checking, `None`
    /// for the chart.
    state: Option<usize>,
    /// That position for each error, in a sink that keeps it.
    #[cfg(feature = "xml")]
    states: Option<Vec<Option<usize>>>,
}

impl Sink {
    /// A sink that keeps the first error and stops the run there.
    pub(crate) fn first_error() -> Self {
        Self {
            first_only: true,
            errors: Vec::new(),
            omitted: 0,
            state: None,
            #[cfg(feature = "xml")]
            states: None,
        }
    }

    /// A sink that collects every error, up to the cap.
    #[cfg(feature = "validate")]
    pub(crate) fn collect() -> Self {
        Self {
            first_only: false,
            errors: Vec::new(),
            omitted: 0,
            state: None,
            #[cfg(feature = "xml")]
            states: None,
        }
    }

    /// A sink that collects every error, up to the cap, with the position of
    /// the state it is about, which tells two states with one id apart.
    #[cfg(feature = "xml")]
    pub(crate) fn collect_placed() -> Self {
        Self {
            states: Some(Vec::new()),
            ..Self::collect()
        }
    }

    /// The errors reported from here on are about the state at the pre-order
    /// position `state`, or about the chart.
    pub(crate) fn at(&mut self, state: Option<usize>) {
        self.state = state;
    }

    /// Report one error. `Err(Stop)` tells the rule to stop.
    pub(crate) fn push(&mut self, error: ScxmlError) -> std::result::Result<(), Stop> {
        if self.first_only {
            self.errors.push(error);
            return Err(Stop);
        }
        if self.errors.len() < MAX_COLLECTED_ERRORS {
            self.errors.push(error);
            #[cfg(feature = "xml")]
            if let Some(states) = &mut self.states {
                states.push(self.state);
            }
        } else {
            self.omitted += 1;
        }
        Ok(())
    }

    /// The first error, if any.
    pub(crate) fn into_result(self) -> Result<()> {
        match self.errors.into_iter().next() {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }

    /// The list of [`Self::into_list`] with the position of the state each
    /// error is about, from a sink that keeps it.
    #[cfg(feature = "xml")]
    pub(crate) fn into_placed_list(mut self) -> Vec<(ScxmlError, Option<usize>)> {
        let states = self.states.take().unwrap_or_default();
        let states = states.into_iter().chain(std::iter::repeat(None));
        self.into_list().into_iter().zip(states).collect()
    }

    /// The collected errors, with one closing line when some were omitted.
    #[cfg(feature = "validate")]
    pub(crate) fn into_list(mut self) -> Vec<ScxmlError> {
        if self.omitted > 0 {
            self.errors.push(ScxmlError::ErrorsOmitted {
                listed: MAX_COLLECTED_ERRORS,
                omitted: self.omitted,
            });
        }
        self.errors
    }
}

// ── Pre-order numbering ────────────────────────────────────────────────────────

/// One state in pre-order, with its depth, its parent and the end of its
/// subtree.
pub(crate) struct Node<'a> {
    pub(crate) state: &'a State,
    /// Nesting depth (0 = top level).
    pub(crate) depth: usize,
    /// One past the index of the last state of this state's subtree.
    pub(crate) end: usize,
    /// The index of the parent, `None` at the top level.
    pub(crate) parent: Option<usize>,
}

/// Every state of a chart numbered once in pre-order (document order, the
/// order of [`Statechart::walk`]), with the end of each subtree, so that "is
/// a proper descendant of" is a range test.
pub(crate) struct PreOrder<'a> {
    pub(crate) nodes: Vec<Node<'a>>,
    /// Id → index of its first occurrence.
    first: HashMap<&'a str, usize>,
    /// What the history rows of [`illegal_set`] read, built the first time
    /// a list names a history state.
    facts: OnceCell<ListFacts>,
    /// The most steps [`illegal_set`] may take through the defaults of
    /// history states, over every list of the chart.
    max_history_steps: usize,
}

impl<'a> PreOrder<'a> {
    /// The same states, with a bound on the steps through the defaults of
    /// history states: [`check_structure`] refuses a chart that needs more.
    pub(crate) fn with_max_history_steps(mut self, value: usize) -> Self {
        self.max_history_steps = value;
        self
    }

    /// Reports the steps past the bound, before the answer for a list that
    /// was given up.
    fn check_history_steps(&self, sink: &mut Sink) -> std::result::Result<(), Stop> {
        if self.facts.get().is_none_or(ListFacts::within) {
            return Ok(());
        }
        sink.push(ScxmlError::LimitExceeded {
            what: Limit::HistorySteps,
            limit: self.max_history_steps,
            actual: self.max_history_steps.saturating_add(1),
        })?;
        Err(Stop)
    }

    /// Number the states of `chart`, from its walk, which keeps its own
    /// stack, so a deep chart cannot overflow the call stack.
    pub(crate) fn new(chart: &'a Statechart) -> Self {
        let mut order = PreOrder {
            nodes: Vec::new(),
            first: HashMap::new(),
            facts: OnceCell::new(),
            max_history_steps: usize::MAX,
        };
        let mut open: Vec<usize> = Vec::new();
        for visit in chart.walk() {
            match visit {
                Visit::Enter {
                    state,
                    depth,
                    index,
                    ..
                } => {
                    order.nodes.push(Node {
                        state,
                        depth,
                        end: index + 1,
                        parent: open.last().copied(),
                    });
                    order.first.entry(state.id.as_str()).or_insert(index);
                    open.push(index);
                }
                Visit::Leave { index, .. } => {
                    open.pop();
                    let end = order.nodes.len();
                    if let Some(node) = order.nodes.get_mut(index) {
                        node.end = end;
                    }
                }
            }
        }
        order
    }

    /// Index of the first state with this id.
    pub(crate) fn first_index(&self, id: &str) -> Option<usize> {
        self.first.get(id).copied()
    }

    /// Whether the first state named `id` lies strictly inside the subtree
    /// of the state at `ancestor`.
    pub(crate) fn is_proper_descendant(&self, ancestor: usize, id: &str) -> bool {
        note_descendant_visit();
        match self.first_index(id) {
            Some(i) => self.contains(ancestor, i),
            None => false,
        }
    }

    /// Whether the state at `inner` lies strictly inside the subtree of the
    /// state at `outer`.
    fn contains(&self, outer: usize, inner: usize) -> bool {
        self.nodes
            .get(outer)
            .is_some_and(|node| inner > outer && inner < node.end)
    }

    /// The first two ids of `ids`, in the order the list writes them, that
    /// are not a legal state specification at `site`, by [`illegal_set`]. An
    /// id that names no state is left to the rule that reports it, and a
    /// repeated id is one state.
    pub(crate) fn illegal_pair<'s>(
        &self,
        ids: &[&'s str],
        site: Site,
    ) -> Option<(&'s str, &'s str)> {
        let mut listed: Vec<(usize, usize)> = ids
            .iter()
            .enumerate()
            .filter_map(|(written, id)| self.first_index(id).map(|index| (index, written)))
            .collect();
        illegal_set(self, &mut listed, site).map(|(first, second)| (ids[first], ids[second]))
    }
}

impl SetTree for PreOrder<'_> {
    fn state_count(&self) -> usize {
        self.nodes.len()
    }

    fn holds(&self, outer: usize, inner: usize) -> bool {
        self.contains(outer, inner)
    }

    fn parent_of(&self, state: usize) -> Option<usize> {
        self.nodes.get(state).and_then(|node| node.parent)
    }

    fn kind(&self, state: usize) -> Option<StateKind> {
        self.nodes.get(state).map(|node| node.state.kind)
    }

    fn written(&self, state: usize, out: &mut Vec<usize>) -> bool {
        let Some(node) = self.nodes.get(state) else {
            return false;
        };
        let ids = match node.state.kind {
            StateKind::History(_) => match node.state.transitions.first() {
                Some(default) => &default.targets,
                None => return false,
            },
            StateKind::Compound => &node.state.initial,
            _ => return false,
        };
        out.extend(ids.iter().filter_map(|id| self.first_index(id)));
        true
    }

    fn resting_children(&self, state: usize, out: &mut Vec<usize>) {
        let Some(end) = self.nodes.get(state).map(|node| node.end) else {
            return;
        };
        let mut child = state + 1;
        while child < end {
            let Some(node) = self.nodes.get(child) else {
                return;
            };
            if !matches!(node.state.kind, StateKind::History(_)) {
                out.push(child);
            }
            child = node.end.max(child + 1);
        }
    }

    fn facts(&self) -> &ListFacts {
        self.facts
            .get_or_init(|| ListFacts::new(self, self.max_history_steps))
    }

    fn note_parent_step(&self) {
        note_parent_step();
    }
}

// ── Legal state specifications ─────────────────────────────────────────────────

/// The states of a chart numbered in pre-order, as [`illegal_set`] reads
/// them: the model's [`PreOrder`] and the resolved chart's index each give
/// one, so that the structural pass and the full tier of the resolved
/// chart's check hold a list to one rule.
pub(crate) trait SetTree {
    /// The number of states.
    fn state_count(&self) -> usize;
    /// Whether the state at `inner` lies strictly inside the subtree of the
    /// state at `outer`.
    fn holds(&self, outer: usize, inner: usize) -> bool;
    /// The parent of the state at `state`, `None` at the top level. Each
    /// parent comes before its child.
    fn parent_of(&self, state: usize) -> Option<usize>;
    /// The kind of the state at `state`, `None` for a position out of range.
    fn kind(&self, state: usize) -> Option<StateKind>;
    /// Pushes onto `out` the positions of the list the state at `state`
    /// writes: a history state's default targets, a compound state's initial
    /// list. Returns whether the state is a history state that writes a
    /// default, or a compound state. A name that names no state is left out.
    fn written(&self, state: usize, out: &mut Vec<usize>) -> bool;
    /// Pushes onto `out` the positions of the children of the state at
    /// `state` that are not history states, in document order.
    fn resting_children(&self, state: usize, out: &mut Vec<usize>);
    /// What the history rows of [`illegal_set`] read, built once.
    fn facts(&self) -> &ListFacts;
    /// Counts one step of the legal-set test, for the tests of the work.
    fn note_parent_step(&self);

    /// Whether the state at `state` is a parallel state.
    fn is_parallel(&self, state: usize) -> bool {
        self.kind(state) == Some(StateKind::Parallel)
    }

    /// The kind of history the state at `state` keeps, `None` when it is not
    /// a history state.
    fn history(&self, state: usize) -> Option<HistoryKind> {
        match self.kind(state) {
            Some(StateKind::History(kind)) => Some(kind),
            _ => None,
        }
    }

    /// Whether the state at `state` is an atomic or a final state.
    fn is_atomic(&self, state: usize) -> bool {
        matches!(self.kind(state), Some(StateKind::Atomic | StateKind::Final))
    }
}

/// What the history rows of [`illegal_set`] read about a chart, built in
/// one pass over its states and one sort of the lists they write, so that
/// each question a row asks costs one look-up, one binary search or a walk
/// up the tree.
pub(crate) struct ListFacts {
    /// For each state, the nearest of the state and its ancestors that is a
    /// compound state with two or more children that are not history states.
    fork: Vec<Option<usize>>,
    /// For each state, the number of its children that are not history
    /// states, 2 standing for two or more.
    resting: Vec<u8>,
    /// For each state, whether it is a history state that writes a default.
    own_default: Vec<bool>,
    /// For each state, the range of `targets` that holds its list: the
    /// default a history state writes, or the default entry of a compound or
    /// parallel state, which a history child that writes no default takes.
    spans: Vec<(usize, usize)>,
    /// The lists, each sorted by position, without repeats and without
    /// history states.
    targets: Vec<usize>,
    /// For each state, whether a compound state at or below it has two or
    /// more children that are not history states.
    choice_at_or_below: Vec<bool>,
    /// For each state, whether one of its children that are not history
    /// states is not atomic.
    nonatomic_child: Vec<bool>,
    /// For each state, the nearest of the state and its ancestors that an
    /// active parent does not force active: whose parent is neither a
    /// parallel state nor a compound state of one child that is not a
    /// history state, or which is at the top level.
    unforced: Vec<usize>,
    /// For each history state that writes a default, whether a state it
    /// stands for when nothing is recorded, its default followed through
    /// the history states it names, is not atomic or lies below a compound
    /// state of two or more children inside the parent; built on demand.
    loose: RefCell<HashMap<usize, bool>>,
    /// Whether the members of two defaults can stand together, by the
    /// owners of the defaults; built on demand.
    agree: RefCell<HashMap<(usize, usize), bool>>,
    /// The steps taken through the defaults of history states, and the most
    /// that may be: past it the answer for a list is not read.
    steps: Cell<usize>,
    max_steps: usize,
}

impl ListFacts {
    /// The facts of the states of `tree`. A compound state's default entry
    /// is read as `resolve` reads it for a history child that writes no
    /// default: its initial states inside it, or its first child that is
    /// not a history state when the list is empty or names a history state;
    /// a parallel state's is every region.
    pub(crate) fn new<T: SetTree + ?Sized>(tree: &T, max_steps: usize) -> Self {
        let n = tree.state_count();
        let parent = |i: usize| tree.parent_of(i).filter(|&p| p < i);
        let mut resting = vec![0_u8; n];
        let mut first_rest: Vec<Option<usize>> = vec![None; n];
        let mut own_default = vec![false; n];
        let mut read_by_history = vec![false; n];
        let mut nonatomic_child = vec![false; n];
        let mut pairs: Vec<(usize, usize)> = Vec::new();
        let mut written = Vec::new();
        for (i, own) in own_default.iter_mut().enumerate() {
            tree.note_parent_step();
            if tree.history(i).is_some() {
                written.clear();
                if tree.written(i, &mut written) {
                    *own = true;
                    pairs.extend(written.iter().map(|&t| (i, t)));
                } else if let Some(p) = parent(i) {
                    read_by_history[p] = true;
                }
            } else if let Some(p) = parent(i) {
                resting[p] = resting[p].saturating_add(1).min(2);
                first_rest[p].get_or_insert(i);
                if !tree.is_atomic(i) {
                    nonatomic_child[p] = true;
                }
                if tree.is_parallel(p) {
                    pairs.push((p, i));
                }
            }
        }
        for p in (0..n).filter(|&p| read_by_history[p]) {
            tree.note_parent_step();
            if tree.kind(p) != Some(StateKind::Compound) {
                continue;
            }
            written.clear();
            tree.written(p, &mut written);
            written.retain(|&t| tree.holds(p, t));
            if written.is_empty() || written.iter().any(|&t| tree.history(t).is_some()) {
                pairs.extend(first_rest[p].map(|c| (p, c)));
            } else {
                pairs.extend(written.iter().map(|&t| (p, t)));
            }
        }
        pairs.retain(|&(_, t)| t < n && tree.history(t).is_none());
        pairs.sort_unstable();
        pairs.dedup();
        let mut spans = vec![(0, 0); n];
        let mut targets = Vec::with_capacity(pairs.len());
        for run in pairs.chunk_by(|a, b| a.0 == b.0) {
            tree.note_parent_step();
            let start = targets.len();
            targets.extend(run.iter().map(|&(_, t)| t));
            if let Some(span) = run.first().and_then(|&(owner, _)| spans.get_mut(owner)) {
                *span = (start, targets.len());
            }
        }
        let mut fork: Vec<Option<usize>> = vec![None; n];
        let mut unforced: Vec<usize> = (0..n).collect();
        for i in 0..n {
            let choice = tree.kind(i) == Some(StateKind::Compound) && resting[i] >= 2;
            fork[i] = if choice {
                Some(i)
            } else {
                parent(i).and_then(|p| fork[p])
            };
            if let Some(p) = parent(i) {
                let forced = tree.is_parallel(p)
                    || (tree.kind(p) == Some(StateKind::Compound) && resting[p] == 1);
                if forced && tree.history(i).is_none() {
                    unforced[i] = unforced[p];
                }
            }
        }
        let below = choices_below(tree, &resting);
        let choice_at_or_below = (0..n)
            .map(|i| below[i] || (tree.kind(i) == Some(StateKind::Compound) && resting[i] >= 2))
            .collect();
        Self {
            fork,
            resting,
            own_default,
            spans,
            targets,
            choice_at_or_below,
            nonatomic_child,
            unforced,
            loose: RefCell::new(HashMap::new()),
            agree: RefCell::new(HashMap::new()),
            steps: Cell::new(0),
            max_steps,
        }
    }

    /// Counts `steps` more, and returns whether the test may go on.
    fn take_steps(&self, steps: usize) -> bool {
        self.steps.set(self.steps.get().saturating_add(steps));
        self.within()
    }

    /// Whether the steps taken are within their bound.
    pub(crate) fn within(&self) -> bool {
        self.steps.get() <= self.max_steps
    }

    /// The nearest of the state at `state` and its ancestors that is a
    /// compound state with two or more children that are not history states.
    fn fork(&self, state: usize) -> Option<usize> {
        self.fork.get(state).copied().flatten()
    }

    /// Whether the state at `state` is a compound state with two or more
    /// children that are not history states.
    fn choice<T: SetTree + ?Sized>(&self, tree: &T, state: usize) -> bool {
        tree.kind(state) == Some(StateKind::Compound)
            && self.resting.get(state).is_some_and(|&r| r >= 2)
    }

    /// Whether a compound state at or below the state at `state` has two or
    /// more children that are not history states.
    fn choice_at_or_below(&self, state: usize) -> bool {
        self.choice_at_or_below.get(state).copied().unwrap_or(false)
    }

    /// Whether a child of the state at `state` that is not a history state
    /// is not atomic.
    fn nonatomic_child(&self, state: usize) -> bool {
        self.nonatomic_child.get(state).copied().unwrap_or(false)
    }

    /// The nearest of the state at `state` and its ancestors whose parent,
    /// once active, does not force it active.
    fn unforced(&self, state: usize) -> usize {
        self.unforced.get(state).copied().unwrap_or(state)
    }

    /// Whether the history state at `history` writes its own default.
    fn own_default(&self, history: usize) -> bool {
        self.own_default.get(history).copied().unwrap_or(false)
    }

    /// The owner of the default of the history state at `history`, whose
    /// parent is at `parent`: the history state when it writes its default,
    /// else the parent, whose default entry the history children that write
    /// none share.
    fn owner(&self, history: usize, parent: usize) -> usize {
        if self.own_default(history) {
            history
        } else {
            parent
        }
    }

    /// The states that are not history states among the list of `owner`,
    /// sorted: the default a history state writes, or a state's default
    /// entry.
    fn members(&self, owner: usize) -> &[usize] {
        self.spans
            .get(owner)
            .and_then(|&(start, end)| self.targets.get(start..end))
            .unwrap_or(&[])
    }
}

/// Where a list stands, which decides the records its history states can
/// hold when the list is taken.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Site {
    /// A compound state's initial list: taken when the state is entered by
    /// default, its subtree inactive.
    Initial,
    /// The chart's initial list: taken only by the first entry, before any
    /// history state holds a record.
    Chart,
    /// The default a history state writes: taken when its parent holds no
    /// record, so neither does any history state below the parent.
    Default,
    /// The targets of a transition of the state at `source`; `internal`
    /// when the transition's type is internal.
    Row {
        /// The position of the state that defines the transition.
        source: usize,
        /// Whether the transition's type is internal.
        internal: bool,
    },
}

/// The first two states of `listed`, each a position in pre-order with its
/// place in the written list, that are not a legal state specification
/// (W3C SCXML 3.11) for some records the history states of the list can
/// hold when the list is taken at `site`, as their places in written order.
///
/// # Reading
///
/// A transition into a history state "MUST behave as if" it had taken the
/// stored state configuration, or the default one, "as its target" (3.10.2),
/// and a target "MUST either be empty or contain a legal state
/// specification" (3.11), a set of states no one of which is an ancestor of
/// another, whose ancestors and default descendants form a legal
/// configuration. So the list is refused exactly when some records make the
/// list, with each history state replaced by its record or its default
/// (followed through the history states a default names), break either
/// condition. The order the list is written in plays no part.
///
/// A record of a history state is read from one configuration of its
/// parent's subtree: its parent's children in it (shallow) or its atomic
/// states (deep). Every exit of a parent records all of its history children
/// and every active history parent inside it, from one configuration, and a
/// parent inside an inactive one changes its record only once that one is
/// entered again. So the history children of one parent all hold records of
/// one configuration or none, and below a parent that is not active a
/// parent holds no record when the outer one holds none, and the part of the
/// outer record that lies inside it when the outer record passes through it.
/// The rule reads the records any such tree of records allows, whatever the
/// chart's transitions write; a refusal can name records no run of the chart
/// leaves.
///
/// # Regimes
///
/// What a history parent of the list can hold when the list is taken:
///
/// - **Outside.** For a compound state's initial list, and for a row whose
///   source does not lie in the parent's subtree: no record, or a record of any
///   configuration, and below it the records that agree with it. When the
///   source being active forces the parent active (through parallel states
///   and compound states of one child), the row exits the parent and it
///   holds the record of that configuration: never none.
/// - **Kept.** For a row from inside a compound parent whose domain, with
///   each history state standing for itself, is the parent: no record or a
///   record of any configuration, and the parents inside it hold theirs
///   whatever it holds. A parallel parent is kept only with no record, and
///   only when the domain, its history states replaced by their defaults,
///   lies inside it, since a record of it spans its regions.
/// - **Pinned.** For a row from inside the parent that exits it: the record
///   of a configuration that holds the source, so that each compound state
///   above the source holds only the child the source lies in.
/// - **A default.** For the default a history state writes, and for the
///   chart's initial list, which only the first entry takes: no record,
///   below the parent too. A default can also be read while its parent
///   stays active and states below the parent have left records, which this
///   does not judge.
///
/// # Rule
///
/// 1. Condition 1 on the list as written, each history state standing for
///    itself; condition 2 on each pair of states across the boundary of a
///    history state's parent, the history state standing for its parent,
///    since every value of it lies inside the parent.
/// 2. Both conditions on the list with every history state whose parent can
///    hold no record replaced by its default, the defaults followed through
///    the history states they name. A history state whose parent always
///    holds a record stands for the parent, and the parents inside it are
///    left out.
/// 3. The records, pair by pair, each with the configuration that breaks
///    the pair when there is one:
///    - a record beside a listed state inside its parent, or beside a state
///      of the default of a kept parent above it: a deep record beside a
///      state that is not atomic, or beside a state that a compound state of
///      two or more children between the parent and the state lets a
///      configuration miss; a shallow record of a compound parent beside a
///      state that is not its child, or beside a child when the parent has
///      another; a shallow record of a parallel parent beside a state that
///      is not a region;
///    - a shallow and a deep history state of one parent, when a
///      configuration holds a child of the parent that is not atomic;
///    - the history states of nested parents, the inner parent's nearest
///      enclosing one in the list: when the outer record passes through the
///      inner parent, a shallow outer record, or a shallow inner record of a
///      child that is not atomic beside a deep outer one; when a
///      configuration of the outer parent misses the inner one, any outer
///      record; below a kept parent, whose inner parents hold their own
///      records, a shallow outer record, a deep outer one beside a deep inner
///      record when a compound state at or below the inner parent offers a
///      choice, beside a shallow inner record when the inner parent offers a
///      choice or a child that is not atomic, and beside an inner default
///      whose states a configuration can miss or that are not atomic.
///
/// Each step refuses only with a record state that makes the list illegal,
/// so the rule refuses no list that every record state leaves legal. It is
/// exact for initial lists, for defaults read with no record below their
/// parent, and for rows that pin no parent and whose source forces no
/// parent of the list active. It admits, and leaves to the run, four cases
/// where some record states make the list illegal: below a pinned parent, or
/// one the source forces active, the defaults of the parents nested inside
/// it, which step 2 leaves out; a parent that the
/// domain keeps only for some records, which the domain with each history
/// state standing for itself does not show, such as a compound parent whose
/// list also holds a history state of a parent above it; two parents
/// nested inside a kept parent whose records a pair of the rows does not
/// relate; and a default read while its parent stays active and holds
/// records below it.
///
/// # Cost
///
/// The states are sorted by position, and checking each one against the one
/// before it is enough for the list as written. The rows read facts built
/// once per chart, in time linear in the chart and the lists it writes, with
/// one sort of those lists: a fork or a choice is one look-up, and a
/// common ancestor a walk up the tree. A listed state is compared with each
/// default of the list by a walk up from it and a binary search of the
/// default at each step; two defaults are compared once per chart. So the
/// work of a list is the sort plus the states times the depth, times the
/// defaults it names, plus the defaults of the kept parents it names.
pub(crate) fn illegal_set<T: SetTree + ?Sized>(
    tree: &T,
    listed: &mut Vec<(usize, usize)>,
    site: Site,
) -> Option<(usize, usize)> {
    listed.sort_unstable();
    listed.dedup_by_key(|(position, _)| *position);
    let in_written_order = |a: usize, b: usize| if a < b { (a, b) } else { (b, a) };
    // Condition 1: no listed state is an ancestor of another. Reported as
    // such, before the walk below, which, finding the common ancestor of a
    // state and its descendant, would answer for the parent of the upper
    // state instead.
    for pair in listed.windows(2) {
        let [(earlier, earlier_written), (later, later_written)] = *pair else {
            continue;
        };
        if tree.holds(earlier, later) {
            return Some(in_written_order(earlier_written, later_written));
        }
    }
    let has_history = listed
        .iter()
        .any(|&(position, _)| tree.history(position).is_some());
    if has_history && let Some((a, b)) = Records::new(tree, listed, site).illegal() {
        return Some(in_written_order(a, b));
    }
    // Condition 2 across the boundaries: each history state stands for its
    // parent when nothing else listed lies inside the parent, and is left
    // out otherwise, since the states listed inside then stand for it.
    let walked = boundary_list(tree, listed);
    for pair in walked.windows(2) {
        let [(earlier, earlier_written), (later, later_written)] = *pair else {
            continue;
        };
        if !separated_by_parallel(tree, earlier, later) {
            return Some(in_written_order(earlier_written, later_written));
        }
    }
    None
}

/// The list `listed`, sorted with no state an ancestor of another, as the
/// walk to the common ancestors reads it: each history state replaced by
/// its parent when nothing else listed lies inside the parent, and left out
/// otherwise; neither puts a state beside its ancestor. A history state
/// without a parent is left out.
fn boundary_list<T: SetTree + ?Sized>(tree: &T, listed: &[(usize, usize)]) -> Vec<(usize, usize)> {
    let mut walked: Vec<(usize, usize)> = Vec::with_capacity(listed.len());
    let mut parents: Vec<(usize, usize)> = Vec::new();
    for &(position, written) in listed {
        if tree.history(position).is_none() {
            walked.push((position, written));
        } else if let Some(p) = tree.parent_of(position).filter(|&p| p < position) {
            parents.push((p, written));
        }
    }
    parents.sort_unstable();
    for run in parents.chunk_by(|a, b| a.0 == b.0) {
        let Some(&(parent, _)) = run.first() else {
            continue;
        };
        let written = run.iter().map(|&(_, w)| w).min().unwrap_or(0);
        let start = listed.partition_point(|&(position, _)| position <= parent);
        let inside = listed
            .get(start..)
            .unwrap_or(&[])
            .iter()
            .take_while(|&&(position, _)| tree.holds(parent, position))
            .count();
        if inside == run.len() {
            walked.push((parent, written));
        }
    }
    walked.sort_unstable();
    walked.dedup_by_key(|(position, _)| *position);
    walked
}

/// What a history parent of a list can hold when the list is taken, by the
/// regimes of [`illegal_set`].
#[derive(Debug, Clone, Copy)]
struct Hold {
    /// Whether it can hold no record; `Some(true)` when the parents inside
    /// it then hold their own records whatever (a kept parent),
    /// `Some(false)` when they then hold none either.
    none: Option<bool>,
    /// Whether it can hold a record; `Some(true)` when the record holds the
    /// row's source (pinned), `Some(false)` when it is of any
    /// configuration.
    record: Option<bool>,
    /// Whether, when it holds a record, the parents inside it hold records
    /// that agree with it (outside and pinned), rather than their own
    /// (kept).
    agrees: bool,
}

/// One history state of a list's world: written in the list, or named by
/// a default taken.
#[derive(Debug, Clone, Copy)]
struct Member {
    /// The history state.
    history: usize,
    /// Its parent.
    parent: usize,
    /// The written place of the listed state it stands for.
    origin: usize,
    /// The parent whose default, taken with no record, named it; `None` for
    /// a history state the list names.
    root: Option<usize>,
}

/// A default of the list's world, taken with no record: the owner of its
/// list, the written place it stands for, and the parents taken with no
/// record on the way to it.
struct Taken {
    /// The history state that writes the default, or the parent whose
    /// default entry it takes.
    owner: usize,
    /// The written place of the listed state it stands for.
    origin: usize,
    /// The parents taken with no record on the way, each with whether it is
    /// kept, so that the parents inside it hold their own records.
    via: Vec<(usize, bool)>,
    /// Whether the parent of the default is kept.
    kept: bool,
    /// The parent of the history state whose default it is.
    parent: usize,
}

/// The records rows of [`illegal_set`] for one list.
struct Records<'t, T: SetTree + ?Sized> {
    tree: &'t T,
    facts: &'t ListFacts,
    listed: &'t [(usize, usize)],
    /// The listed states that are not history states, sorted by position.
    states: Vec<(usize, usize)>,
    /// The ancestors of the source, nearest first, with the source first.
    path: Vec<usize>,
    /// The domain with each history state standing for itself, `None` for
    /// the root; meaningful for a row only.
    domain: Option<usize>,
    site: Site,
    holds: HashMap<usize, Hold>,
}

impl<'t, T: SetTree + ?Sized> Records<'t, T> {
    fn new(tree: &'t T, listed: &'t [(usize, usize)], site: Site) -> Self {
        let states: Vec<(usize, usize)> = listed
            .iter()
            .copied()
            .filter(|&(position, _)| tree.history(position).is_none())
            .collect();
        let (source, internal) = match site {
            Site::Row { source, internal } => (Some(source), internal),
            _ => (None, false),
        };
        let mut path = Vec::new();
        if let Some(s) = source {
            path.push(s);
            let mut at = s;
            while let Some(p) = tree.parent_of(at).filter(|&p| p < at) {
                tree.note_parent_step();
                path.push(p);
                at = p;
            }
        }
        let mut records = Self {
            tree,
            facts: tree.facts(),
            listed,
            states,
            path,
            domain: None,
            site,
            holds: HashMap::new(),
        };
        if let Some(s) = source {
            let positions: Vec<usize> = listed.iter().map(|&(p, _)| p).collect();
            records.domain = records.lcca(s, internal, &positions);
        }
        records
    }

    /// Whether the state at `inner` lies at or below the state at `outer`.
    fn at_or_below(&self, inner: usize, outer: usize) -> bool {
        inner == outer || self.tree.holds(outer, inner)
    }

    /// The nearest state that is `a`, `b` or an ancestor of both; `None`
    /// when they lie under two top-level states.
    fn common(&self, a: usize, b: usize) -> Option<usize> {
        if self.at_or_below(b, a) {
            return Some(a);
        }
        let mut at = b;
        loop {
            self.tree.note_parent_step();
            if self.at_or_below(a, at) {
                return Some(at);
            }
            at = self.tree.parent_of(at).filter(|&p| p < at)?;
        }
    }

    /// The domain of a transition from `source` to the positions `targets`:
    /// the source for an internal transition of a compound source that holds
    /// every target, else the nearest compound proper ancestor of the source
    /// that holds every target, `None` for the root.
    fn lcca(&self, source: usize, internal: bool, targets: &[usize]) -> Option<usize> {
        let (Some(&first), Some(&last)) = (targets.iter().min(), targets.iter().max()) else {
            return None;
        };
        let holds_all = |a: usize| self.tree.holds(a, first) && self.tree.holds(a, last);
        if internal && self.tree.kind(source) == Some(StateKind::Compound) && holds_all(source) {
            return Some(source);
        }
        self.path.iter().skip(1).copied().find(|&a| {
            self.tree.note_parent_step();
            self.tree.kind(a) == Some(StateKind::Compound) && holds_all(a)
        })
    }

    /// Whether the source lies strictly inside the state at `z`.
    fn holds_source(&self, z: usize) -> bool {
        self.path.first().is_some_and(|&s| self.tree.holds(z, s))
    }

    /// The child of `z`, a proper ancestor of the source, that holds the
    /// source or is it.
    fn toward_source(&self, z: usize) -> Option<usize> {
        let at = self.path.iter().position(|&a| a == z)?;
        at.checked_sub(1).and_then(|i| self.path.get(i).copied())
    }

    /// What the history parent at `p` can hold when the list is taken.
    fn hold(&mut self, p: usize) -> Hold {
        if let Some(&hold) = self.holds.get(&p) {
            return hold;
        }
        let hold = self.hold_of(p);
        self.holds.insert(p, hold);
        hold
    }

    fn hold_of(&self, p: usize) -> Hold {
        let outside = Hold {
            none: Some(false),
            record: Some(false),
            agrees: true,
        };
        let (source, internal) = match self.site {
            Site::Initial => return outside,
            Site::Default | Site::Chart => {
                return Hold {
                    none: Some(false),
                    record: None,
                    agrees: true,
                };
            }
            Site::Row { source, internal } => (source, internal),
        };
        if !self.at_or_below(source, p) {
            if self.forced(p, source) {
                return Hold {
                    none: None,
                    record: Some(false),
                    agrees: true,
                };
            }
            return outside;
        }
        let pinned = Hold {
            none: None,
            record: Some(true),
            agrees: true,
        };
        match self.tree.kind(p) {
            Some(StateKind::Compound) if self.domain == Some(p) => Hold {
                none: Some(true),
                record: Some(false),
                agrees: false,
            },
            Some(StateKind::Parallel) if self.kept_without_record(p, source, internal) => Hold {
                none: Some(true),
                ..pinned
            },
            _ => pinned,
        }
    }

    /// Whether the source being active forces the state at `p`, which does
    /// not hold it, active: below their nearest common state, the source
    /// itself or a parallel state, each state down to `p` is forced by its
    /// parent.
    fn forced(&self, p: usize, source: usize) -> bool {
        let Some(a) = self.common(p, source) else {
            return false;
        };
        (a == source || self.tree.is_parallel(a)) && !self.tree.holds(a, self.facts.unforced(p))
    }

    /// Whether the parallel state at `p`, which holds the source, is kept
    /// with no record: the domain, its history states of the list replaced
    /// by the lists of their defaults, lies inside it.
    fn kept_without_record(&self, p: usize, source: usize, internal: bool) -> bool {
        let mut targets = Vec::new();
        let mut list = Vec::new();
        for &(position, _) in self.listed {
            if self.tree.history(position).is_some() && self.tree.parent_of(position) == Some(p) {
                list.clear();
                if !self.tree.written(position, &mut list) {
                    default_of_history_child(self.tree, p, &mut list);
                }
                targets.extend(list.iter().copied());
            } else {
                targets.push(position);
            }
        }
        self.facts.take_steps(targets.len())
            && self
                .lcca(source, internal, &targets)
                .is_some_and(|d| self.tree.holds(p, d))
    }
}

/// A history state's kinds among a group, each with the first written place.
#[derive(Default, Clone, Copy)]
struct Kinds {
    shallow: Option<usize>,
    deep: Option<usize>,
}

impl Kinds {
    fn add(&mut self, kind: Option<HistoryKind>, origin: usize) {
        let slot = match kind {
            Some(HistoryKind::Shallow) => &mut self.shallow,
            Some(HistoryKind::Deep) => &mut self.deep,
            None => return,
        };
        *slot = Some(slot.map_or(origin, |o| o.min(origin)));
    }
}

impl<'t, T: SetTree + ?Sized> Records<'t, T> {
    /// The written places of two listed states that some record state makes
    /// illegal, by steps 2 and 3 of [`illegal_set`].
    fn illegal(&mut self) -> Option<(usize, usize)> {
        let tree = self.tree;
        let mut written: Vec<Member> = Vec::new();
        for &(position, origin) in self.listed {
            if tree.history(position).is_none() {
                continue;
            }
            if let Some(parent) = tree.parent_of(position).filter(|&p| p < position) {
                written.push(Member {
                    history: position,
                    parent,
                    origin,
                    root: None,
                });
            }
        }
        let (taken, placeholders, reached) = self.world(&written);
        if let Some(pair) = self.defaults_disagree(&taken, &placeholders) {
            return Some(pair);
        }
        let mut members: Vec<Member> = Vec::new();
        for m in written {
            if self.hold(m.parent).record.is_some() {
                members.push(m);
            }
        }
        members.extend(reached);
        if members.is_empty() {
            return None;
        }
        members.sort_by_key(|m| (m.parent, m.origin));
        self.records_disagree(&members, &taken)
    }

    /// The defaults the list takes with no record, the parents a history
    /// state stands for when its parent always holds a record, and the
    /// history states that defaults of kept parents name and that can hold
    /// a record.
    fn world(&mut self, written: &[Member]) -> (Vec<Taken>, Vec<(usize, usize)>, Vec<Member>) {
        let tree = self.tree;
        let mut taken: Vec<Taken> = Vec::new();
        let mut placeholders: Vec<(usize, usize)> = Vec::new();
        let mut reached: Vec<Member> = Vec::new();
        let mut seen: HashSet<usize> = HashSet::new();
        let mut owners: HashSet<usize> = HashSet::new();
        // The history states to replace by their defaults: the state, its
        // parent, the written place, the parents taken with no record on the
        // way (with whether each is kept), whether the parents inside are
        // free of it, and the kept parent the chain started at.
        type Work = (usize, usize, usize, Vec<(usize, bool)>, bool, Option<usize>);
        let mut work: Vec<Work> = Vec::new();
        for m in written.iter().rev() {
            match self.hold(m.parent).none {
                Some(kept) => work.push((
                    m.history,
                    m.parent,
                    m.origin,
                    vec![(m.parent, kept)],
                    kept,
                    kept.then_some(m.parent),
                )),
                None => placeholders.push((m.parent, m.origin)),
            }
        }
        let mut list = Vec::new();
        while let Some((h, p, origin, via, kept, root)) = work.pop() {
            tree.note_parent_step();
            if !seen.insert(h) {
                continue;
            }
            // History children that share their parent's default share its
            // members: the default is taken once.
            let owner = self.facts.owner(h, p);
            if owner == p && !owners.insert(owner) {
                continue;
            }
            taken.push(Taken {
                owner,
                origin,
                via: via.clone(),
                kept,
                parent: p,
            });
            list.clear();
            let writes = tree.written(h, &mut list);
            if !self.facts.take_steps(via.len() + list.len()) {
                break;
            }
            if !writes {
                continue;
            }
            for &x in list.iter().rev() {
                if tree.history(x).is_none() {
                    continue;
                }
                let Some(q) = tree.parent_of(x).filter(|&q| q < x) else {
                    continue;
                };
                if q == p || !kept {
                    // The same parent holds no record; below a parent that
                    // holds none and is inactive, no parent holds one.
                    let mut via = via.clone();
                    if q != p {
                        via.push((q, false));
                    }
                    work.push((x, q, origin, via, kept && q == p, root));
                    continue;
                }
                let hold = self.hold(q);
                if hold.record.is_some() {
                    reached.push(Member {
                        history: x,
                        parent: q,
                        origin,
                        root,
                    });
                }
                match hold.none {
                    Some(_) => {
                        let mut via = via.clone();
                        via.push((q, false));
                        work.push((x, q, origin, via, false, root));
                    }
                    None => placeholders.push((q, origin)),
                }
            }
        }
        (taken, placeholders, reached)
    }

    /// Step 2: the written places of a listed state and a default, two
    /// defaults, or a parent that stands for a history state and a state or
    /// a default, that cannot stand together.
    fn defaults_disagree(
        &self,
        taken: &[Taken],
        placeholders: &[(usize, usize)],
    ) -> Option<(usize, usize)> {
        let tree = self.tree;
        for &(state, written) in &self.states {
            if !self.facts.take_steps(taken.len()) {
                return None;
            }
            for t in taken {
                if self.beside(state, self.facts.members(t.owner), false) {
                    return Some((written, t.origin));
                }
            }
        }
        if self.listed.len() == 1 {
            // All that follows compares what two listed states stand for.
            return None;
        }
        // The defaults one listed state stands for are not compared.
        let several = taken.windows(2).any(|t| t[0].origin != t[1].origin);
        for (i, a) in taken.iter().enumerate().filter(|_| several) {
            if !self.facts.take_steps(taken.len() - i) {
                return None;
            }
            for b in taken.get(i + 1..).unwrap_or(&[]) {
                if a.origin != b.origin && a.owner != b.owner && !self.agree(a.owner, b.owner) {
                    return Some((a.origin, b.origin));
                }
            }
        }
        for (i, &(q, origin)) in placeholders.iter().enumerate() {
            let others = self.states.len() + taken.len() + placeholders.len();
            if !self.facts.take_steps(others) {
                return None;
            }
            for &(state, written) in &self.states {
                if self.at_or_below(q, state)
                    || (!tree.holds(q, state)
                        && !separated_by_parallel(tree, q.min(state), q.max(state)))
                {
                    return Some((written, origin));
                }
            }
            for t in taken {
                if t.origin != origin && self.beside(q, self.facts.members(t.owner), true) {
                    return Some((origin, t.origin));
                }
            }
            for &(r, other) in placeholders.get(i + 1..).unwrap_or(&[]) {
                if other != origin
                    && !self.at_or_below(q, r)
                    && !self.at_or_below(r, q)
                    && !separated_by_parallel(tree, q.min(r), q.max(r))
                {
                    return Some((origin, other));
                }
            }
        }
        None
    }

    /// Whether the state at `x` cannot stand beside every state of
    /// `members`, a sorted list that is itself legal: the nearest of `x` and
    /// its ancestors that holds or is a member decides. With `placeholder`,
    /// `x` stands for any state below it, and a member below it is left to
    /// the records rows.
    fn beside(&self, x: usize, members: &[usize], placeholder: bool) -> bool {
        let tree = self.tree;
        if members.is_empty() {
            return false;
        }
        let mut at = x;
        loop {
            tree.note_parent_step();
            let i = members.partition_point(|&m| m < at);
            let member = members.get(i).copied();
            let is_member = member == Some(at);
            let holds_member = member.is_some_and(|m| m == at || tree.holds(at, m));
            if holds_member {
                if at == x {
                    return is_member == placeholder;
                }
                return is_member || !tree.is_parallel(at);
            }
            match tree.parent_of(at).filter(|&p| p < at) {
                Some(p) => at = p,
                None => return true,
            }
        }
    }

    /// Whether the members of the lists of the owners `a` and `b`, each
    /// legal on its own, stand together: the sorted union, each state
    /// checked against the one before it from the other list. Built once
    /// per chart for each pair.
    fn agree(&self, a: usize, b: usize) -> bool {
        let key = (a.min(b), a.max(b));
        if let Some(&known) = self.facts.agree.borrow().get(&key) {
            return known;
        }
        let tree = self.tree;
        let mut merged: Vec<(usize, u8)> = Vec::new();
        merged.extend(self.facts.members(a).iter().map(|&m| (m, 1)));
        merged.extend(self.facts.members(b).iter().map(|&m| (m, 2)));
        if !self.facts.take_steps(merged.len()) {
            return true;
        }
        merged.sort_unstable();
        let mut runs: Vec<(usize, u8)> = Vec::with_capacity(merged.len());
        for (m, tag) in merged {
            match runs.last_mut() {
                Some(last) if last.0 == m => last.1 |= tag,
                _ => runs.push((m, tag)),
            }
        }
        let fine = runs.windows(2).all(|pair| {
            tree.note_parent_step();
            let [(x, tx), (y, ty)] = *pair else {
                return true;
            };
            if tx == ty && tx != 3 {
                return true;
            }
            !tree.holds(x, y) && separated_by_parallel(tree, x, y)
        });
        self.facts.agree.borrow_mut().insert(key, fine);
        fine
    }

    /// Step 3: the written places of two listed states whose records, or a
    /// record and a listed state or a default, some record state breaks.
    fn records_disagree(&mut self, members: &[Member], taken: &[Taken]) -> Option<(usize, usize)> {
        let tree = self.tree;
        // Each parent with whether the list itself names a child of it.
        let mut parents: Vec<(usize, Kinds, bool)> = Vec::new();
        for m in members {
            let kind = tree.history(m.history);
            let named = m.root.is_none();
            match parents.last_mut() {
                Some((p, kinds, listed)) if *p == m.parent => {
                    kinds.add(kind, m.origin);
                    *listed |= named;
                }
                _ => {
                    let mut kinds = Kinds::default();
                    kinds.add(kind, m.origin);
                    parents.push((m.parent, kinds, named));
                }
            }
        }
        for &(p, kinds, _) in &parents {
            let pin = self.hold(p).record == Some(true);
            if let Some(pair) = self.beside_records(p, kinds, pin, taken) {
                return Some(pair);
            }
            if let (Some(shallow), Some(deep)) = (kinds.shallow, kinds.deep)
                && self.nonatomic(p, pin)
            {
                return Some((shallow, deep));
            }
        }
        // Each parent against the enclosing ones up to the nearest the list
        // names: one that only a default names holds its records beside the
        // others only while the parent of that default holds none, so it
        // stands for no parent above it. The parents are in document order,
        // so the enclosing ones are on a stack.
        let mut stack: Vec<(usize, Kinds, bool)> = Vec::new();
        for &(q, kinds, listed) in &parents {
            while stack.last().is_some_and(|&(p, _, _)| !tree.holds(p, q)) {
                stack.pop();
            }
            for &(p, outer, listed) in stack.iter().rev() {
                if let Some(pair) = self.nested(p, outer, q, members) {
                    return Some(pair);
                }
                if listed {
                    break;
                }
            }
            stack.push((q, kinds, listed));
        }
        None
    }

    /// The records of the history children `kinds` of `p` beside the listed
    /// states inside `p`, and beside the states inside `p` of the defaults
    /// of kept parents above it.
    fn beside_records(
        &self,
        p: usize,
        kinds: Kinds,
        pin: bool,
        taken: &[Taken],
    ) -> Option<(usize, usize)> {
        let tree = self.tree;
        let start = self.states.partition_point(|&(position, _)| position <= p);
        for &(w, written) in self
            .states
            .get(start..)
            .unwrap_or(&[])
            .iter()
            .take_while(|&&(position, _)| tree.holds(p, position))
        {
            if let Some(origin) = self.record_beside(p, kinds, pin, w) {
                return Some((origin, written));
            }
        }
        if !self.facts.take_steps(taken.len()) {
            return None;
        }
        for t in taken {
            let free = t.kept
                && tree.holds(t.parent, p)
                && !t
                    .via
                    .iter()
                    .any(|&(v, kept)| !kept && self.at_or_below(p, v));
            if !free {
                continue;
            }
            let list = self.facts.members(t.owner);
            let start = list.partition_point(|&m| m <= p);
            for &w in list
                .get(start..)
                .unwrap_or(&[])
                .iter()
                .take_while(|&&m| tree.holds(p, m))
            {
                if let Some(origin) = self.record_beside(p, kinds, pin, w) {
                    return Some((origin, t.origin));
                }
            }
        }
        None
    }

    /// The written place of the first of the history children `kinds` of
    /// `p` whose record some configuration makes break beside the state at
    /// `w` inside `p`.
    fn record_beside(&self, p: usize, kinds: Kinds, pin: bool, w: usize) -> Option<usize> {
        let tree = self.tree;
        let mut first: Option<usize> = None;
        let mut note = |origin: usize| first = Some(first.map_or(origin, |o: usize| o.min(origin)));
        if let Some(origin) = kinds.shallow {
            let child = tree.parent_of(w) == Some(p);
            let breaks = if tree.is_parallel(p) {
                !child
            } else if pin && self.holds_source(p) {
                self.toward_source(p) != Some(w)
            } else {
                !child || self.facts.choice(tree, p)
            };
            if breaks {
                note(origin);
            }
        }
        if let Some(origin) = kinds.deep
            && (!tree.is_atomic(w) || self.misses(p, w, pin))
        {
            note(origin);
        }
        first
    }

    /// Whether a configuration of the subtree of `p` misses the state at
    /// `w` inside it: a compound state of two or more children from `p`
    /// down to `w`; with `pin`, a configuration that holds the source, so
    /// that each compound state above the source offers only its child
    /// toward it.
    fn misses(&self, p: usize, w: usize, pin: bool) -> bool {
        let tree = self.tree;
        let fork_from = |top: usize, strict: bool| {
            tree.parent_of(w)
                .and_then(|up| self.facts.fork(up))
                .is_some_and(|f| {
                    if strict {
                        tree.holds(top, f)
                    } else {
                        self.at_or_below(f, top)
                    }
                })
        };
        if !pin {
            return fork_from(p, false);
        }
        let Some(&s) = self.path.first() else {
            return false;
        };
        if self.at_or_below(s, w) {
            return false;
        }
        match self.common(w, s) {
            Some(y) if y == s => fork_from(s, false),
            Some(y) if tree.kind(y) == Some(StateKind::Compound) => true,
            Some(y) => fork_from(y, true),
            None => true,
        }
    }

    /// Whether some configuration of the subtree of `p` holds the state at
    /// `q` inside it; with `pin`, one that holds the source.
    fn reaches(&self, q: usize, pin: bool) -> bool {
        if !pin {
            return true;
        }
        let Some(&s) = self.path.first() else {
            return true;
        };
        if self.at_or_below(s, q) {
            return true;
        }
        match self.common(q, s) {
            Some(y) => y == s || self.tree.is_parallel(y),
            None => false,
        }
    }

    /// Whether some configuration that holds the state at `q` holds a child
    /// of it that is not atomic; with `pin`, one that holds the source.
    fn nonatomic(&self, q: usize, pin: bool) -> bool {
        let tree = self.tree;
        if pin && tree.kind(q) == Some(StateKind::Compound) && self.holds_source(q) {
            return self.toward_source(q).is_some_and(|c| !tree.is_atomic(c));
        }
        self.facts.nonatomic_child(q)
    }

    /// The history children `outer` of `p` against the history children
    /// `inner` of `q`, a parent inside `p`.
    fn nested(
        &mut self,
        p: usize,
        outer: Kinds,
        q: usize,
        members: &[Member],
    ) -> Option<(usize, usize)> {
        let tree = self.tree;
        let hp = self.hold(p);
        let hq = self.hold(q);
        // An inner history state named by a default of `p` stands only
        // when `p` holds no record.
        let mut inner = Kinds::default();
        for m in members
            .iter()
            .filter(|m| m.parent == q && m.root != Some(p))
        {
            inner.add(tree.history(m.history), m.origin);
        }
        let outer_first = [outer.shallow, outer.deep].into_iter().flatten().min()?;
        let inner_first = [inner.shallow, inner.deep].into_iter().flatten().min()?;
        let pin = hp.record == Some(true);
        hp.record?;
        if hp.agrees {
            if self.misses(p, q, pin) {
                return Some((outer_first, inner_first));
            }
            if self.reaches(q, pin) {
                if let Some(shallow) = outer.shallow {
                    return Some((shallow, inner_first));
                }
                if let (Some(deep), Some(shallow)) = (outer.deep, inner.shallow)
                    && self.nonatomic(q, pin)
                {
                    return Some((deep, shallow));
                }
            }
            return None;
        }
        if let Some(shallow) = outer.shallow {
            return Some((shallow, inner_first));
        }
        let deep = outer.deep?;
        if self.misses(p, q, false) {
            return Some((deep, inner_first));
        }
        if let Some(pin_q) = hq.record {
            if let Some(d) = inner.deep
                && self.facts.choice_at_or_below(q)
            {
                return Some((deep, d));
            }
            if let Some(s) = inner.shallow
                && (self.facts.choice(tree, q) || self.nonatomic(q, pin_q))
            {
                return Some((deep, s));
            }
        }
        if hq.none.is_some() {
            for m in members
                .iter()
                .filter(|m| m.parent == q && m.root != Some(p))
            {
                if self.loose(m.history, q) {
                    return Some((deep, m.origin));
                }
            }
        }
        None
    }

    /// Whether some state the history state at `h`, a child of `q`, stands
    /// for with nothing recorded below `q` is not atomic, or lies below a
    /// compound state of two or more children from `q` down. Built once per
    /// chart for each history state.
    fn loose(&self, h: usize, q: usize) -> bool {
        if let Some(&known) = self.facts.loose.borrow().get(&h) {
            return known;
        }
        let tree = self.tree;
        let mut seen: HashSet<usize> = HashSet::new();
        let mut work = vec![h];
        let mut list = Vec::new();
        let mut found = false;
        while let Some(x) = work.pop() {
            tree.note_parent_step();
            if !seen.insert(x) {
                continue;
            }
            let Some(px) = tree.parent_of(x).filter(|&p| p < x) else {
                continue;
            };
            let members = self.facts.members(self.facts.owner(x, px));
            if !self.facts.take_steps(1 + members.len()) {
                break;
            }
            if members.iter().any(|&w| {
                !tree.is_atomic(w)
                    || tree
                        .parent_of(w)
                        .and_then(|up| self.facts.fork(up))
                        .is_some_and(|f| self.at_or_below(f, q))
            }) {
                found = true;
                break;
            }
            list.clear();
            if tree.written(x, &mut list) {
                work.extend(list.iter().copied().filter(|&y| tree.history(y).is_some()));
            }
        }
        self.facts.loose.borrow_mut().insert(h, found);
        found
    }
}

/// Whether the states at `earlier` and `later` (later in pre-order, and
/// neither an ancestor of the other) can be active together: whether their
/// nearest common ancestor is a parallel state.
fn separated_by_parallel<T: SetTree + ?Sized>(tree: &T, earlier: usize, later: usize) -> bool {
    let mut ancestor = tree.parent_of(later);
    while let Some(index) = ancestor {
        tree.note_parent_step();
        if tree.holds(index, earlier) {
            return tree.is_parallel(index);
        }
        ancestor = tree.parent_of(index).filter(|&parent| parent < index);
    }
    false
}

/// For each state of `tree`, whose children that are not history states
/// `resting` counts (2 standing for two or more), whether a compound state
/// strictly inside it has two or more such children: one pass from the
/// last state to the first, each child before its parent, like the pass of
/// [`ListFacts::new`] that finds each state's fork.
fn choices_below<T: SetTree + ?Sized>(tree: &T, resting: &[u8]) -> Vec<bool> {
    let n = tree.state_count();
    let mut below = vec![false; n];
    for i in (0..n).rev() {
        let choice = tree.kind(i) == Some(StateKind::Compound) && resting.get(i) >= Some(&2);
        if (choice || below[i])
            && let Some(p) = tree.parent_of(i).filter(|&p| p < i)
        {
            below[p] = true;
        }
    }
    below
}

/// Pushes onto `out` the default of a history child of the state at
/// `parent` that writes no default, as [`ListFacts::new`] reads it: for a
/// compound parent its initial states inside it, or its first child that is
/// not a history state when that list is empty or names a history state;
/// for a parallel parent every region.
fn default_of_history_child<T: SetTree + ?Sized>(tree: &T, parent: usize, out: &mut Vec<usize>) {
    if tree.kind(parent) == Some(StateKind::Compound) {
        tree.written(parent, out);
        out.retain(|&t| tree.holds(parent, t));
        if !out.is_empty() && out.iter().all(|&t| tree.history(t).is_none()) {
            return;
        }
        out.clear();
        let mut children = Vec::new();
        tree.resting_children(parent, &mut children);
        out.extend(children.first());
    } else {
        tree.resting_children(parent, out);
    }
}

/// The history states of `tree` from which a cycle of defaults can be
/// reached: a history state's default names another history state, whose
/// default names another in turn, until one comes back. Replacing such a
/// history state by its default never ends (W3C SCXML 3.13 replaces each
/// history state by its default, which may name a history state again), so
/// the default is no "valid state specification" (3.10.2), whatever other
/// states it also names. In document order; one depth-first walk over the
/// history states and the history states their defaults name, which finds
/// the strongly connected ones, then one pass that marks each history state
/// that names one marked or lies on a cycle.
pub(crate) fn histories_reaching_a_cycle<T: SetTree + ?Sized>(tree: &T) -> Vec<usize> {
    let n = tree.state_count();
    let mut edges: Vec<(usize, usize)> = Vec::new();
    let mut list = Vec::new();
    for h in 0..n {
        if tree.history(h).is_none() || tree.parent_of(h).is_none() {
            continue;
        }
        tree.note_parent_step();
        list.clear();
        if tree.written(h, &mut list) {
            edges.extend(
                list.iter()
                    .copied()
                    .filter(|&t| t < n && tree.history(t).is_some())
                    .map(|t| (h, t)),
            );
        }
    }
    if edges.is_empty() {
        return Vec::new();
    }
    edges.sort_unstable();
    edges.dedup();
    let next = |h: usize| -> &[(usize, usize)] {
        let start = edges.partition_point(|&(from, _)| from < h);
        let end = edges.partition_point(|&(from, _)| from <= h);
        edges.get(start..end).unwrap_or(&[])
    };
    // Tarjan's walk, on a stack of its own: each history state gets an
    // index when first met and the lowest index it reaches; a component is
    // complete when a state's lowest index is its own, and components
    // complete after every component they reach.
    const NONE: usize = usize::MAX;
    let mut index = vec![NONE; n];
    let mut low = vec![NONE; n];
    let mut on_stack = vec![false; n];
    let mut stack: Vec<usize> = Vec::new();
    let mut reaches = vec![false; n];
    let mut counter = 0;
    for start in 0..n {
        if index[start] != NONE || next(start).is_empty() {
            continue;
        }
        let mut calls: Vec<(usize, usize)> = vec![(start, 0)];
        index[start] = counter;
        low[start] = counter;
        counter += 1;
        stack.push(start);
        on_stack[start] = true;
        while let Some(top) = calls.last_mut() {
            tree.note_parent_step();
            let v = top.0;
            if let Some(&(_, w)) = next(v).get(top.1) {
                top.1 += 1;
                if index[w] == NONE {
                    index[w] = counter;
                    low[w] = counter;
                    counter += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    calls.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
                continue;
            }
            calls.pop();
            if let Some(&(u, _)) = calls.last() {
                low[u] = low[u].min(low[v]);
            }
            if low[v] != index[v] {
                continue;
            }
            let mut component = Vec::new();
            while let Some(w) = stack.pop() {
                on_stack[w] = false;
                component.push(w);
                if w == v {
                    break;
                }
            }
            // The components it reaches are complete and marked already.
            let cyclic = component.len() > 1
                || next(v).iter().any(|&(_, w)| w == v)
                || component
                    .iter()
                    .any(|&w| next(w).iter().any(|&(_, x)| reaches[x]));
            if cyclic {
                for &w in &component {
                    reaches[w] = true;
                }
            }
        }
    }
    (0..n).filter(|&h| reaches[h]).collect()
}

/// Whether a state holds done data: a content or at least one param.
fn has_donedata(state: &State) -> bool {
    !matches!(&state.donedata, DoneData::Params(params) if params.is_empty())
}

// ── The structural rules ───────────────────────────────────────────────────────

/// The structural rules, written once for both sinks, with `max_depth` the
/// greatest depth of a state that is kept.
///
/// Checks, in this order: per state, no empty id and no id repeated from an
/// earlier state; the chart's initial list (a chart with no state is
/// refused, every id of a non-empty list names a state, and the list is a
/// legal set by [`illegal_set`]); per state, in
/// document order, the depth limit, then the rules of its kind; then each
/// history state from which a cycle of defaults can be reached
/// ([`ScxmlError::HistoryDefaultCycle`]); then every transition target
/// names a state, and the targets of each transition, a history state's
/// default among them, are a legal set at their site ([`Site`]). A state
/// deeper than `max_depth` is reported and its subtree is not checked.
///
/// The rules of a kind: a final state is not the child of a parallel state
/// and has no transitions, children, initial, data model or invoke; an
/// atomic state has no children and no initial; a compound state has a
/// child that is not a history state, and each id of its initial list names
/// a proper descendant, the list a legal set; a parallel state has a region
/// (a child that is not a history state) and no initial; a history state
/// has a parent, no children, initial, entry or exit actions, invoke, data
/// model or done data, and at most one transition, without event or cond,
/// whose targets lie inside its parent (children of it for a shallow
/// history). Done data stands only on a final state. After the rules of its
/// kind, each condition of an `<if>` or an `<elseif>` among the state's
/// actions that is empty or only white space is
/// [`ScxmlError::BlankIfCondition`]: white space as `resolve` trims it from
/// a condition (Unicode's `White_Space`, XML's four characters among them),
/// so that `resolve` never writes an empty condition.
pub(crate) fn check_structure(
    chart: &Statechart,
    order: &PreOrder<'_>,
    max_depth: usize,
    sink: &mut Sink,
) -> std::result::Result<(), Stop> {
    // Per state in pre-order: an empty id, an id that holds XML white space
    // (the readers split targets and initial lists at white space, so none
    // can name it), and each repeat of an id after its first.
    for (i, node) in order.nodes.iter().enumerate() {
        sink.at(Some(i));
        if node.state.id.is_empty() {
            sink.push(ScxmlError::EmptyStateId { index: i })?;
        }
        if let Some(c) = node.state.id.chars().find(|&c| is_xml_space(c)) {
            sink.push(ScxmlError::UnsafeIdentifier {
                context: Field::StateId,
                state: Some(node.state.id.to_string()),
                transition: None,
                id: node.state.id.to_string(),
                fault: TextFault::Character(c),
            })?;
        }
        if order.first_index(&node.state.id) != Some(i) {
            sink.push(ScxmlError::DuplicateStateId {
                id: node.state.id.to_string(),
                index: i,
            })?;
        }
    }

    // The chart's initial list: a chart with no state has nothing to enter,
    // and each id of a non-empty list names a state. An empty list on a
    // chart with states is the default entry, its first top-level state.
    sink.at(None);
    if chart.states.is_empty() {
        let first = chart.initial.first().map_or("", |id| id.as_str());
        sink.push(ScxmlError::InvalidInitial(first.to_string()))?;
    } else {
        for id in &chart.initial {
            if order.first_index(id).is_none() {
                sink.push(ScxmlError::InvalidInitial(id.to_string()))?;
            }
        }
        let ids: Vec<&str> = chart.initial.iter().map(|id| id.as_str()).collect();
        let illegal = order.illegal_pair(&ids, Site::Chart);
        order.check_history_steps(sink)?;
        if let Some((first, second)) = illegal {
            sink.push(ScxmlError::IllegalInitialSet {
                state: None,
                first: first.to_string(),
                second: second.to_string(),
            })?;
        }
    }

    // Per-state rules. A state deeper than the limit is reported and its
    // subtree is not checked.
    let mut i = 0;
    while let Some(node) = order.nodes.get(i) {
        sink.at(Some(i));
        if node.depth > max_depth {
            sink.push(ScxmlError::DepthLimitExceeded {
                state: node.state.id.to_string(),
                limit: max_depth,
            })?;
            i = node.end;
            continue;
        }
        check_state(order, i, node, sink)?;
        check_blank_conditions(node.state, sink)?;
        i += 1;
    }
    check_history_defaults_enter(order, max_depth, sink)?;

    // Transition targets, and each transition's targets as a legal set.
    for (i, node) in order.nodes.iter().enumerate() {
        sink.at(Some(i));
        for (transition, t) in node.state.transitions.iter().enumerate() {
            for target in &t.targets {
                if order.first_index(target).is_none() {
                    sink.push(ScxmlError::UnknownTarget {
                        state: node.state.id.to_string(),
                        transition,
                        target: target.to_string(),
                    })?;
                }
            }
            let ids: Vec<&str> = t.targets.iter().map(|id| id.as_str()).collect();
            let site = if matches!(node.state.kind, StateKind::History(_)) {
                Site::Default
            } else {
                Site::Row {
                    source: i,
                    internal: t.transition_type == TransitionType::Internal,
                }
            };
            let illegal = order.illegal_pair(&ids, site);
            order.check_history_steps(sink)?;
            if let Some((first, second)) = illegal {
                sink.push(ScxmlError::IllegalTargetSet {
                    state: node.state.id.to_string(),
                    transition,
                    first: first.to_string(),
                    second: second.to_string(),
                })?;
            }
        }
    }

    Ok(())
}

/// A condition of an `<if>` or an `<elseif>` of `state` that is empty or
/// only white space as `resolve` trims it, once per such condition, with
/// the transition whose actions hold it (`None` for the state's own
/// content), in the order of the state's action lists (entry, initial and
/// exit actions, each transition's actions, each invocation's `<finalize>`)
/// and in pre-order within each. The walk keeps its own stack, so a deep
/// tree of actions costs no call depth, and it visits each action once.
fn check_blank_conditions(state: &State, sink: &mut Sink) -> std::result::Result<(), Stop> {
    let lists = [
        (state.on_entry.as_slice(), None),
        (state.initial_actions.as_slice(), None),
        (state.on_exit.as_slice(), None),
    ]
    .into_iter()
    .chain(
        state
            .transitions
            .iter()
            .enumerate()
            .map(|(i, t)| (t.actions.as_slice(), Some(i))),
    )
    .chain(
        state
            .invokes
            .iter()
            .map(|invoke| (invoke.finalize.as_slice(), None)),
    );
    let mut stack: Vec<std::slice::Iter<'_, Action>> = Vec::new();
    for (list, transition) in lists {
        stack.push(list.iter());
        while let Some(iter) = stack.last_mut() {
            let Some(action) = iter.next() else {
                stack.pop();
                continue;
            };
            if let ActionKind::If { cond, else_ifs, .. } = &action.kind {
                let conds = std::iter::once(cond).chain(else_ifs.iter().map(|b| &b.cond));
                for cond in conds {
                    if cond.trim().is_empty() {
                        sink.push(ScxmlError::BlankIfCondition {
                            state: state.id.to_string(),
                            transition,
                        })?;
                    }
                }
            }
            // Pushed last first, so the lists are visited in order.
            let nested: Vec<&[Action]> = nested_lists(action).collect();
            stack.extend(nested.into_iter().rev().map(<[Action]>::iter));
        }
    }
    Ok(())
}

/// The rules of one state's kind, for the state at position `i`.
fn check_state(
    order: &PreOrder<'_>,
    i: usize,
    node: &Node<'_>,
    sink: &mut Sink,
) -> std::result::Result<(), Stop> {
    let state = node.state;
    let id = || state.id.to_string();
    let not_allowed = |element: &'static str| ScxmlError::ContentNotAllowed {
        state: state.id.to_string(),
        element,
    };
    let declares_initial = !state.initial.is_empty() || !state.initial_actions.is_empty();
    match state.kind {
        StateKind::Final => {
            if let Some(parent) = node.parent.and_then(|p| order.nodes.get(p))
                && matches!(parent.state.kind, StateKind::Parallel)
            {
                sink.push(ScxmlError::FinalInParallel {
                    state: id(),
                    parallel: parent.state.id.to_string(),
                })?;
            }
            if !state.transitions.is_empty() {
                sink.push(ScxmlError::FinalHasTransitions(id()))?;
            }
            if !state.children.is_empty() {
                sink.push(ScxmlError::ChildrenNotAllowed(id()))?;
            }
            if declares_initial {
                sink.push(ScxmlError::InitialNotAllowed(id()))?;
            }
            if !state.datamodel.items.is_empty() {
                sink.push(not_allowed("datamodel"))?;
            }
            if !state.invokes.is_empty() {
                sink.push(not_allowed("invoke"))?;
            }
        }
        StateKind::Atomic => {
            if !state.children.is_empty() {
                sink.push(ScxmlError::ChildrenNotAllowed(id()))?;
            }
            if declares_initial {
                sink.push(ScxmlError::InitialNotAllowed(id()))?;
            }
        }
        StateKind::Compound => {
            // A child that is not a history state, for a default entry to
            // rest in, whether or not an initial is declared: a history
            // state holds no state of its own. A declared initial may name
            // any proper descendant, as the standard allows; without one,
            // default entry goes to the first such child.
            let rests = state
                .children
                .iter()
                .any(|c| !matches!(c.kind, StateKind::History(_)));
            if !rests {
                sink.push(ScxmlError::CompoundNoInitial(id()))?;
            }
            // SCXML writes initial actions only inside the transition of
            // `<initial>`, which needs a target: beside an empty initial
            // list they have no document and no defined meaning.
            if state.initial.is_empty() && !state.initial_actions.is_empty() {
                sink.push(ScxmlError::InitialActionsWithoutTarget(id()))?;
            }
            for initial in &state.initial {
                if order.first_index(initial).is_none() {
                    sink.push(ScxmlError::UnknownInitial {
                        state: id(),
                        initial: initial.to_string(),
                    })?;
                } else if !order.is_proper_descendant(i, initial) {
                    sink.push(ScxmlError::InitialNotDescendant {
                        state: id(),
                        initial: initial.to_string(),
                    })?;
                }
            }
            let ids: Vec<&str> = state.initial.iter().map(|id| id.as_str()).collect();
            let illegal = order.illegal_pair(&ids, Site::Initial);
            order.check_history_steps(sink)?;
            if let Some((first, second)) = illegal {
                sink.push(ScxmlError::IllegalInitialSet {
                    state: Some(id()),
                    first: first.to_string(),
                    second: second.to_string(),
                })?;
            }
        }
        // One region or more. A region is a child that is not a history
        // state: a history state holds no state of its own, so a parallel
        // state's entry rests in its other children only, and without one
        // the parallel state would be active with no atomic state below it.
        StateKind::Parallel => {
            if state
                .children
                .iter()
                .all(|c| matches!(c.kind, StateKind::History(_)))
            {
                sink.push(ScxmlError::ParallelWithoutRegion(id()))?;
            }
            if declares_initial {
                sink.push(ScxmlError::InitialNotAllowed(id()))?;
            }
        }
        StateKind::History(kind) => {
            if node.depth == 0 {
                sink.push(ScxmlError::OrphanHistory(id()))?;
            }
            if !state.children.is_empty() {
                sink.push(ScxmlError::ChildrenNotAllowed(id()))?;
            }
            if declares_initial {
                sink.push(ScxmlError::InitialNotAllowed(id()))?;
            }
            if !state.on_entry.is_empty() || !state.on_exit.is_empty() {
                sink.push(ScxmlError::HistoryHasActions(id()))?;
            }
            if !state.invokes.is_empty() {
                sink.push(not_allowed("invoke"))?;
            }
            if !state.datamodel.items.is_empty() {
                sink.push(not_allowed("datamodel"))?;
            }
            check_history_default(order, node, kind, sink)?;
        }
    }
    if state.kind != StateKind::Final && has_donedata(state) {
        sink.push(not_allowed("donedata"))?;
    }
    Ok(())
}

/// The default transition of a history state: at most one, with no event or
/// cond, naming at least one target (W3C SCXML 3.10), whose targets lie
/// inside the parent, and for a shallow history are children of it. A target
/// that names no state is left to the target rule.
fn check_history_default(
    order: &PreOrder<'_>,
    node: &Node<'_>,
    kind: crate::model::HistoryKind,
    sink: &mut Sink,
) -> std::result::Result<(), Stop> {
    let state = node.state;
    if state.transitions.len() > 1 {
        sink.push(ScxmlError::HistorySeveralTransitions(state.id.to_string()))?;
    }
    let Some(default) = state.transitions.first() else {
        return Ok(());
    };
    if default.event.is_some() || default.guard.is_some() {
        sink.push(ScxmlError::HistoryTransitionConditional(
            state.id.to_string(),
        ))?;
    }
    if default.targets.is_empty() {
        sink.push(ScxmlError::HistoryTransitionWithoutTarget(
            state.id.to_string(),
        ))?;
    }
    let Some(parent) = node.parent else {
        return Ok(());
    };
    for target in &default.targets {
        let Some(index) = order.first_index(target) else {
            continue;
        };
        let inside = match kind {
            crate::model::HistoryKind::Deep => order.contains(parent, index),
            crate::model::HistoryKind::Shallow => {
                order.nodes.get(index).and_then(|n| n.parent) == Some(parent)
            }
        };
        if !inside {
            sink.push(ScxmlError::HistoryTargetOutsideParent {
                state: state.id.to_string(),
                target: target.to_string(),
            })?;
        }
    }
    Ok(())
}

/// Each history state no deeper than `max_depth` from which a cycle of
/// defaults can be reached, by [`histories_reaching_a_cycle`], in document
/// order, as [`ScxmlError::HistoryDefaultCycle`].
fn check_history_defaults_enter(
    order: &PreOrder<'_>,
    max_depth: usize,
    sink: &mut Sink,
) -> std::result::Result<(), Stop> {
    for h in histories_reaching_a_cycle(order) {
        if let Some(node) = order.nodes.get(h).filter(|node| node.depth <= max_depth) {
            sink.at(Some(h));
            sink.push(ScxmlError::HistoryDefaultCycle(node.state.id.to_string()))?;
        }
    }
    Ok(())
}

/// Counts descendant tests in unit tests; nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_descendant_visit() {}

/// Counts the parent steps of the legal-set test in unit tests; nothing
/// outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_parent_step() {}

#[cfg(test)]
thread_local! {
    /// Parent steps the legal-set test took on this thread.
    pub(crate) static PARENT_STEPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_parent_step() {
    PARENT_STEPS.with(|v| v.set(v.get() + 1));
}

#[cfg(test)]
thread_local! {
    /// Descendant tests made on this thread. Thread-local, since the unit
    /// tests of one binary run in parallel.
    pub(crate) static DESCENDANT_VISITS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_descendant_visit() {
    DESCENDANT_VISITS.with(|v| v.set(v.get() + 1));
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::Transition;

    /// The parallel state `p` of `n` deep history states and `n` atomic
    /// regions. With `chained`, each default names the region of its number
    /// and the next history state; without, the last names every other
    /// history state, each of which names its region, and `s` has `n`
    /// transitions to that last one beside the first region.
    fn defaults_to_follow(n: usize, chained: bool) -> Statechart {
        let mut s = State::atomic("s");
        let mut children: Vec<State> = Vec::new();
        for i in 0..n {
            let mut default = Transition::eventless(format!("r{i}"));
            if chained && i + 1 < n {
                default.targets.push(format!("h{}", i + 1).into());
            }
            if !chained && i + 1 == n {
                default.targets = (0..i).map(|j| format!("h{j}").into()).collect();
            }
            let mut h = State::history(format!("h{i}"), HistoryKind::Deep);
            h.transitions.push(default);
            children.push(h);
            let mut row = Transition::new("go", format!("h{}", n - 1));
            row.targets.push("r0".into());
            s.transitions.extend((!chained).then_some(row));
        }
        children.extend((0..n).map(|i| State::atomic(format!("r{i}"))));
        Statechart::new("s", vec![s, State::parallel("p", children)])
    }

    #[test]
    fn the_steps_through_history_defaults_stop_at_their_bound() {
        const MOST: usize = 1_000_000;
        // The steps of the structural pass under a bound, and its answer.
        let steps = |chart: &Statechart, most: usize| {
            let order = PreOrder::new(chart).with_max_history_steps(most);
            let mut sink = Sink::first_error();
            let _ = check_structure(chart, &order, crate::DEFAULT_MAX_DEPTH, &mut sink);
            let taken = order.facts.get().map_or(0, |facts| facts.steps.get());
            (taken, sink.into_result())
        };
        for chained in [true, false] {
            let [short, long] = [500, 1_000].map(|n| defaults_to_follow(n, chained));
            let (few, answer) = steps(&short, usize::MAX);
            assert_eq!(answer, Ok(()));
            let (many, answer) = steps(&long, usize::MAX);
            assert_eq!(answer, Ok(()));
            // As many states as the untrusted readers take by default.
            let (stopped, answer) = steps(&defaults_to_follow(4_999, chained), MOST);
            eprintln!("{few} steps, {many} for twice the chart, stopped at {stopped}");
            assert!(many > MOST && many > 3 * few, "{few} then {many} steps");
            assert!((MOST..MOST + 10_000).contains(&stopped), "{stopped}");
            let refusal = ScxmlError::LimitExceeded {
                what: Limit::HistorySteps,
                limit: MOST,
                actual: MOST + 1,
            };
            assert_eq!(answer, Err(refusal));
            assert_eq!(
                steps(&long, many),
                (many, Ok(())),
                "the bound is reached, not passed"
            );
        }
    }

    /// A parallel state of `regions` regions, each holding one atomic
    /// state, and a state whose transition targets every one of them.
    fn spread(regions: usize) -> Statechart {
        let leaves: Vec<State> = (0..regions)
            .map(|i| {
                State::compound(
                    format!("r{i}"),
                    format!("l{i}"),
                    vec![State::atomic(format!("l{i}"))],
                )
            })
            .collect();
        let mut s = State::atomic("s");
        let mut t = Transition::new("go", "l0");
        t.targets = (0..regions).rev().map(|i| format!("l{i}").into()).collect();
        s.transitions.push(t);
        Statechart::new("s", vec![s, State::parallel("q", leaves)])
    }

    #[test]
    fn the_set_test_is_linear() {
        for regions in [1_000, 8_000] {
            let chart = spread(regions);
            let order = PreOrder::new(&chart);
            let mut sink = Sink::first_error();
            PARENT_STEPS.with(|steps| steps.set(0));
            let _ = check_structure(&chart, &order, crate::DEFAULT_MAX_DEPTH, &mut sink);
            assert!(sink.into_result().is_ok());
            let steps = PARENT_STEPS.with(std::cell::Cell::get);
            assert!(
                steps <= 3 * regions as u64,
                "{steps} parent steps for {regions} targets"
            );
        }
    }

    /// The parallel state `q` of `regions` regions, each a compound state
    /// `ri` of one atomic state `li`, holding a shallow history `hs`, which
    /// writes no default, and a deep history `hd`, which defaults to `l0`;
    /// and `s`, whose transitions each name a history state beside one
    /// state of `q`: `hs` beside each region, which every shallow record
    /// holds; `hs` beside each `li`, below a region; and `hd` beside each
    /// `li`, which every deep record holds, against the default.
    fn histories_beside(regions: usize) -> Statechart {
        let mut deep = State::history("hd", crate::model::HistoryKind::Deep);
        deep.transitions.push(Transition::eventless("l0"));
        let mut children = vec![
            State::history("hs", crate::model::HistoryKind::Shallow),
            deep,
        ];
        children.extend((0..regions).map(|i| {
            State::compound(
                format!("r{i}"),
                format!("l{i}"),
                vec![State::atomic(format!("l{i}"))],
            )
        }));
        let mut s = State::atomic("s");
        for (history, prefix) in [("hs", 'r'), ("hs", 'l'), ("hd", 'l')] {
            for i in 0..regions {
                let mut t = Transition::new("go", history);
                t.targets.push(format!("{prefix}{i}").into());
                s.transitions.push(t);
            }
        }
        Statechart::new("s", vec![s, State::parallel("q", children)])
    }

    #[test]
    fn the_set_test_with_history_states_is_linear() {
        for regions in [1_000, 8_000] {
            let chart = histories_beside(regions);
            let order = PreOrder::new(&chart);
            PARENT_STEPS.with(|steps| steps.set(0));
            let mut refused = 0_usize;
            for t in &chart.states[0].transitions {
                let ids: Vec<&str> = t.targets.iter().map(|id| id.as_str()).collect();
                if order
                    .illegal_pair(
                        &ids,
                        Site::Row {
                            source: 0,
                            internal: false,
                        },
                    )
                    .is_some()
                {
                    refused += 1;
                }
            }
            let steps = PARENT_STEPS.with(std::cell::Cell::get);
            eprintln!(
                "{steps} parent steps for {} lists of {regions} regions",
                3 * regions
            );
            assert_eq!(
                refused, regions,
                "only the lists below a region are refused"
            );
            assert!(
                steps <= 16 * regions as u64,
                "{steps} parent steps for {} lists of {regions} regions",
                3 * regions
            );
        }
    }

    /// The parallel state `q` of `n` shallow history children and `n` deep
    /// history children, none of which writes a default, and `n` atomic
    /// regions; and `s`, whose one transition names every child of `q`.
    fn many_histories_beside_regions(n: usize) -> Statechart {
        let shallow = (0..n).map(|i| State::history(format!("hs{i}"), HistoryKind::Shallow));
        let deep = (0..n).map(|i| State::history(format!("hd{i}"), HistoryKind::Deep));
        let regions = (0..n).map(|i| State::atomic(format!("r{i}")));
        let children: Vec<State> = shallow.chain(deep).chain(regions).collect();
        let mut s = State::atomic("s");
        let mut t = Transition::new("go", "q");
        t.targets = children.iter().map(|c| c.id.clone()).collect();
        s.transitions.push(t);
        Statechart::new("s", vec![s, State::parallel("q", children)])
    }

    #[test]
    fn the_set_test_of_many_history_children_in_one_list_is_linear() {
        // Every history child of `q` stands beside each region: a shallow
        // record holds every region, and a deep one each atomic region, as
        // the parallel state's default entry does.
        let steps = |n: usize| {
            let chart = many_histories_beside_regions(n);
            let order = PreOrder::new(&chart);
            let ids: Vec<&str> = chart.states[0].transitions[0]
                .targets
                .iter()
                .map(|id| id.as_str())
                .collect();
            PARENT_STEPS.with(|steps| steps.set(0));
            assert_eq!(
                order.illegal_pair(
                    &ids,
                    Site::Row {
                        source: 0,
                        internal: false
                    }
                ),
                None,
                "{n} regions"
            );
            PARENT_STEPS.with(std::cell::Cell::get)
        };
        let (short, long) = (steps(1_000), steps(8_000));
        eprintln!("one list of 3,000 states: {short} parent steps; of 24,000: {long}");
        assert!(long <= 8 * short + 64, "{short} then {long} parent steps");
        assert!(long <= 16 * 8_000, "{long} parent steps for 24,000 states");
    }
}
