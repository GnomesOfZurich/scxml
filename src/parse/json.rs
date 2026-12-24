//! The chart JSON reader.
//!
//! The text is read in four passes, none of which keeps a call depth per
//! level of states or of actions: a counter scan bounds the nesting of the
//! text; serde skips the whole text once, so a text that is not JSON is
//! refused with serde's fault and place; a structure pass with a stack of its
//! own finds the chart, every state and every action, and the lists each of
//! them holds directly; and each of those nodes is read by its derived
//! `Deserialize` from its own text, the node with the content of its lists
//! left out, so that no derived read nests deeper than a fixed number of
//! levels. The values read are then moved into the lists of the nodes that
//! hold them, the deepest first.

use std::borrow::Cow;

use crate::error::{Limit, Result, ScxmlError, bounded, serde_message};
use crate::model::action::{MAX_ACTION_DEPTH, nested_lists, state_action_lists};
use crate::model::{
    Action, ActionKind, DoneData, InvokeData, Param, SendMessage, State, Statechart, Visit,
    is_xml_space,
};
use crate::parse::sanitize::{InputLimits, check_input_bytes};

/// Parse a JSON representation of a statechart into a [`Statechart`].
///
/// The JSON schema matches the serde serialization of [`Statechart`]:
/// a direct JSON mapping of the Rust model types.
///
/// An unknown key is refused at every level (the chart, a state, a
/// transition, a data model and its items, an action and its kind, an
/// `elseif` branch, a send's message and its params, an invocation), as is a
/// value of the wrong JSON type, as [`ScxmlError::Json`] with a bounded
/// message. Every transition field but `event` has a default, and so has
/// every list of a state. A repeated data id is read, and left to
/// [`validate`](crate::validate::validate), which refuses it as
/// [`ScxmlError::DuplicateId`]. The chart's `name`, the `name` of each
/// param of a send, an invocation and done data, and a custom action's name
/// and parameter names are read without the XML white space around them,
/// as `parse_xml` reads them.
///
/// The reader keeps no call depth per level of states or of actions, and it
/// bounds both:
/// - a text whose arrays and objects nest deeper than any chart within
///   the two bounds below needs is refused, before anything else reads it,
///   as [`ScxmlError::LimitExceeded`] of
///   [`Limit::JsonNesting`]: 301 levels, two for each of the 64 state levels
///   past the top, five for each of the [`MAX_ACTION_DEPTH`] levels an
///   action may nest, and 13 for the chart, a transition's action list and
///   the deepest form inside an action;
/// - a state deeper than [`DEFAULT_MAX_DEPTH`](crate::DEFAULT_MAX_DEPTH) (a
///   top-level state stands at depth 0) is
///   [`ScxmlError::DepthLimitExceeded`], naming the first such state in
///   document order and the limit;
/// - actions nested past [`MAX_ACTION_DEPTH`] levels through `if` (its own,
///   its `else_ifs` branches' and its `else_actions`) and `foreach` are
///   [`ScxmlError::LimitExceeded`] of [`Limit::ActionNesting`].
///
/// Of a text with several faults the first is named in this order: the
/// nesting bound; a fault of JSON syntax anywhere in the text; the chart's
/// own fields, before or after `states`; then the states and actions in
/// document order, each with its own fields first and the states and
/// actions its lists hold after it. A fault inside an action that another
/// action holds is placed inside the innermost action that holds it.
///
/// For input from an untrusted source use
/// [`parse_json_untrusted`](crate::parse::sanitize::parse_json_untrusted),
/// which reads the same way, and also applies its limits and checks the
/// chart. [`parse_json_with`] reads under the depth limit and the byte
/// bound of an [`InputLimits`] and checks nothing more.
pub fn parse_json(json: &str) -> Result<Statechart> {
    read_chart_json(json, crate::DEFAULT_MAX_DEPTH, MAX_ACTION_DEPTH)
}

/// Parse chart JSON as [`parse_json`] does, under the byte bound and the
/// depth limit of `limits`, and run no check of its own beyond the reader's.
///
/// A text longer than [`InputLimits::max_input_bytes`] is refused before it
/// is read, as [`ScxmlError::LimitExceeded`] of [`Limit::InputBytes`]. A
/// state deeper than [`InputLimits::max_depth`], which may lie anywhere up
/// to [`Depth::CEILING`](crate::Depth::CEILING), is
/// [`ScxmlError::DepthLimitExceeded`], and the nesting bound of the text is
/// the one [`parse_json`] describes with that depth in place of
/// [`DEFAULT_MAX_DEPTH`](crate::DEFAULT_MAX_DEPTH): 13 + 2 x `max_depth` +
/// 5 x [`MAX_ACTION_DEPTH`] levels. The other bounds of `limits`, the
/// counts and the length of a text, are applied to the chart by
/// [`check`](crate::parse::sanitize::check) and
/// [`check_draft`](crate::parse::sanitize::check_draft);
/// [`parse_json_untrusted`](crate::parse::sanitize::parse_json_untrusted)
/// is this function followed by `check`.
///
/// ```rust
/// use scxml::sanitize::InputLimits;
/// use scxml::{Depth, ScxmlError, parse_json, parse_json_with, stats};
///
/// // A chain of 81 states, the innermost at depth 80.
/// let levels = 81;
/// let mut json = String::from(r#"{"initial":["s0"],"states":["#);
/// for level in 1..levels {
///     json.push_str(&format!(
///         r#"{{"id":"s{}","kind":"compound","initial":["s{level}"],"children":["#,
///         level - 1
///     ));
/// }
/// json.push_str(&format!(r#"{{"id":"s{}","kind":"atomic"}}"#, levels - 1));
/// json.push_str(&"]}".repeat(levels - 1));
/// json.push_str("]}");
///
/// assert!(matches!(
///     parse_json(&json),
///     Err(ScxmlError::DepthLimitExceeded { limit: 64, .. })
/// ));
/// let deep = InputLimits::default().with_max_depth(Depth::new(100).unwrap());
/// let chart = parse_json_with(&json, &deep).unwrap();
/// assert_eq!(stats(&chart).max_depth, 80);
/// ```
pub fn parse_json_with(json: &str, limits: &InputLimits) -> Result<Statechart> {
    check_input_bytes(json.len(), limits)?;
    read_chart_json(json, limits.max_depth().get(), MAX_ACTION_DEPTH)
}

/// The deepest nesting of arrays and objects in a chart whose states stand
/// at most `max_depth` levels below the top and whose actions nest at most
/// `max_action_depth` levels below a top-level action, the chart's object
/// counting one:
///
/// - 3 down to a top-level state: the chart, `states` and the state.
/// - 2 for each of the `max_depth` levels below that one: `children` and
///   the child.
/// - 4 down to an action that a state's list holds, by the deepest way a
///   state holds one: `transitions`, a transition, its `actions` and the
///   action (an invocation's `finalize` is as deep, `on_entry`, `on_exit`
///   and `initial_actions` 2).
/// - 5 for each of the `max_action_depth` levels an action may nest, by the
///   deepest way one action holds another: the outer action's `kind`, an
///   `if`'s `else_ifs`, a branch, its `actions` and the inner action. The
///   other ways, an `if`'s own `actions`, its `else_actions` and a
///   `foreach`'s `actions`, take 3.
/// - 6 for the deepest form inside an action: its `kind`, a `send`'s
///   `message`, its `event` form, the `params`, a parameter and the
///   parameter's `value`.
///
/// Every other path is shallower: below a state, an invocation's params end
/// 6 levels down, its source, the data model and the done data 4; the
/// chart's data model ends 5 levels down. So 13 + 2 x `max_depth` + 5 x
/// `max_action_depth` in all, 301 for `parse_json`.
fn max_nesting(max_depth: usize, max_action_depth: usize) -> usize {
    max_depth
        .saturating_mul(2)
        .saturating_add(max_action_depth.saturating_mul(5))
        .saturating_add(3 + 4 + 6)
}

/// Read a chart from JSON text, admitting states down to `max_depth` and
/// actions nested down to `max_action_depth`.
fn read_chart_json(json: &str, max_depth: usize, max_action_depth: usize) -> Result<Statechart> {
    scan(json, max_nesting(max_depth, max_action_depth))?;
    // serde's skip keeps a stack of its own: a text that is not JSON is
    // refused here, with serde's fault and place, so the passes below meet
    // matched brackets and closed strings only.
    serde_json::from_str::<serde::de::IgnoredAny>(json)
        .map_err(|e| ScxmlError::Json(serde_message(&e)))?;
    let mut nodes = structure(json);
    let mut values = read_nodes(json, &nodes, max_depth, max_action_depth)?;
    let mut chart = assemble(&mut nodes, &mut values)?;
    bound_states_and_actions(&chart, max_depth, max_action_depth)?;
    trim_names(&mut chart);
    Ok(chart)
}

/// Remove the XML white space around the names the XML reader reads
/// without it: the chart's name, the name of each param of a send, an
/// invocation and done data, and a custom action's name and parameter
/// names, so that the two readers read one text alike. The walk keeps
/// stacks of its own, so a deep chart costs no call depth.
fn trim_names(chart: &mut Statechart) {
    if let Some(name) = &mut chart.name {
        trim(name);
    }
    let mut states: Vec<&mut State> = chart.states.iter_mut().collect();
    let mut actions: Vec<&mut Action> = Vec::new();
    while let Some(state) = states.pop() {
        let State {
            children,
            transitions,
            on_entry,
            on_exit,
            initial_actions,
            invokes,
            donedata,
            ..
        } = state;
        if let DoneData::Params(params) = donedata {
            trim_params(params);
        }
        for invoke in invokes.iter_mut() {
            if let InvokeData::Params(params) = &mut invoke.data {
                trim_params(params);
            }
            actions.extend(invoke.finalize.iter_mut());
        }
        actions.extend(on_entry.iter_mut());
        actions.extend(initial_actions.iter_mut());
        actions.extend(on_exit.iter_mut());
        for transition in transitions.iter_mut() {
            actions.extend(transition.actions.iter_mut());
        }
        states.extend(children.iter_mut());
        while let Some(action) = actions.pop() {
            match &mut action.kind {
                ActionKind::Send {
                    message: SendMessage::Event { params, .. },
                    ..
                } => trim_params(params),
                ActionKind::Custom { name, params } => {
                    trim(name);
                    for (key, _) in params.iter_mut() {
                        trim(key);
                    }
                }
                ActionKind::If {
                    actions: own,
                    else_ifs,
                    else_actions,
                    ..
                } => {
                    actions.extend(own.iter_mut());
                    for branch in else_ifs.iter_mut() {
                        actions.extend(branch.actions.iter_mut());
                    }
                    if let Some(list) = else_actions {
                        actions.extend(list.iter_mut());
                    }
                }
                ActionKind::Foreach { actions: own, .. } => actions.extend(own.iter_mut()),
                _ => {}
            }
        }
    }
}

/// The names of `params` without the XML white space around them.
fn trim_params(params: &mut [Param]) {
    for param in params {
        trim(&mut param.name);
    }
}

/// `text` without the XML white space around it.
fn trim(text: &mut compact_str::CompactString) {
    let trimmed = text.trim_matches(is_xml_space);
    if trimmed.len() != text.len() {
        *text = compact_str::CompactString::from(trimmed);
    }
}

// ── The scan ───────────────────────────────────────────────────────────

/// Where a scan of JSON text stands: inside a string, just after a
/// backslash in one, or outside every string.
#[derive(Default)]
struct Lexer {
    in_string: bool,
    escaped: bool,
}

impl Lexer {
    /// Take the next byte; return it when it lies outside every string and
    /// is no quote. The bytes the scan looks for are ASCII, which never
    /// occur inside the encoding of another character.
    fn outside(&mut self, byte: u8) -> Option<u8> {
        if self.in_string {
            if self.escaped {
                self.escaped = false;
            } else if byte == b'\\' {
                self.escaped = true;
            } else if byte == b'"' {
                self.in_string = false;
            }
            None
        } else if byte == b'"' {
            self.in_string = true;
            None
        } else {
            Some(byte)
        }
    }
}

/// Refuse a text whose arrays and objects nest deeper than `limit`. The scan
/// keeps a counter, not a stack.
fn scan(json: &str, limit: usize) -> Result<()> {
    let mut lexer = Lexer::default();
    let mut depth = 0usize;
    for byte in json.bytes() {
        match lexer.outside(byte) {
            Some(b'[' | b'{') => {
                depth += 1;
                if depth > limit {
                    return Err(ScxmlError::LimitExceeded {
                        what: Limit::JsonNesting,
                        limit,
                        actual: depth,
                    });
                }
            }
            Some(b']' | b'}') => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    Ok(())
}

// ── The structure pass ─────────────────────────────────────────────────

/// What a node is read as.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum NodeKind {
    Chart,
    State,
    Action,
}

/// The list of a node that a list of nodes fills.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Slot {
    /// The chart's `states`.
    States,
    /// A state's `children`.
    Children,
    /// A state's `on_entry`.
    OnEntry,
    /// A state's `on_exit`.
    OnExit,
    /// A state's `initial_actions`.
    InitialActions,
    /// The `actions` of a state's transition at this index.
    TransitionActions(usize),
    /// The `finalize` of a state's invocation at this index.
    InvokeFinalize(usize),
    /// An `if`'s or a `foreach`'s own `actions`.
    KindActions,
    /// An `if`'s `else_actions`.
    ElseActions,
    /// The `actions` of an `if`'s `else_ifs` branch at this index.
    ElseIfActions(usize),
}

/// A list a node holds directly: its slot, the offsets of its brackets, and
/// the nodes it holds, in document order.
#[derive(Debug)]
struct List {
    slot: Slot,
    open: usize,
    close: usize,
    items: Vec<usize>,
}

/// The chart, a state or an action: its span in the text, its depth (a
/// state's below the top, an action's below a top-level action), and the
/// lists it holds directly. A node that is not written as an object holds
/// no list, and serde reads it whole.
#[derive(Debug)]
struct Node {
    kind: NodeKind,
    start: usize,
    end: usize,
    depth: usize,
    lists: Vec<List>,
}

/// What the structure pass expects of a value, by where it stands.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Role {
    /// The chart.
    Chart,
    /// A list of states at this depth.
    States(usize, Slot),
    /// A state at this depth.
    State(usize),
    /// A state's `transitions`.
    Transitions,
    /// A transition at this index.
    Transition(usize),
    /// A state's `invokes`.
    Invokes,
    /// An invocation at this index.
    Invoke(usize),
    /// A list of actions at this depth.
    Actions(usize, Slot),
    /// An action at this depth.
    Action(usize),
    /// The `kind` of an action at this depth.
    Kind(usize),
    /// The `else_ifs` of an `if` at this depth.
    ElseIfs(usize),
    /// A branch at this index of an `if` at this depth.
    ElseIf(usize, usize),
    /// A value the structure pass leaves to serde.
    Other,
}

impl Role {
    /// The role of the value of `key` in an object of this role.
    fn of_key(self, key: &str) -> Self {
        match (self, key) {
            (Self::Chart, "states") => Self::States(0, Slot::States),
            (Self::State(depth), "children") => Self::States(depth + 1, Slot::Children),
            (Self::State(_), "on_entry") => Self::Actions(0, Slot::OnEntry),
            (Self::State(_), "on_exit") => Self::Actions(0, Slot::OnExit),
            (Self::State(_), "initial_actions") => Self::Actions(0, Slot::InitialActions),
            (Self::State(_), "transitions") => Self::Transitions,
            (Self::State(_), "invokes") => Self::Invokes,
            (Self::Transition(index), "actions") => {
                Self::Actions(0, Slot::TransitionActions(index))
            }
            (Self::Invoke(index), "finalize") => Self::Actions(0, Slot::InvokeFinalize(index)),
            (Self::Action(depth), "kind") => Self::Kind(depth),
            (Self::Kind(depth), "actions") => Self::Actions(depth + 1, Slot::KindActions),
            (Self::Kind(depth), "else_actions") => Self::Actions(depth + 1, Slot::ElseActions),
            (Self::Kind(depth), "else_ifs") => Self::ElseIfs(depth),
            (Self::ElseIf(depth, index), "actions") => {
                Self::Actions(depth + 1, Slot::ElseIfActions(index))
            }
            _ => Self::Other,
        }
    }

    /// The role of the element at `index` of an array of this role.
    const fn of_element(self, index: usize) -> Self {
        match self {
            Self::States(depth, _) => Self::State(depth),
            Self::Actions(depth, _) => Self::Action(depth),
            Self::Transitions => Self::Transition(index),
            Self::Invokes => Self::Invoke(index),
            Self::ElseIfs(depth) => Self::ElseIf(depth, index),
            _ => Self::Other,
        }
    }
}

/// An open array or object of the structure pass.
#[derive(Debug)]
struct Frame {
    role: Role,
    object: bool,
    /// The node whose lists a list found inside this container joins.
    owner: usize,
    /// The node this container is, if it is one.
    node: Option<usize>,
    /// The list of `owner` this array is, if it is one.
    list: Option<usize>,
    /// In an object: whether the next string is a key.
    expect_key: bool,
    /// In an object: the role of the value of the last key.
    pending: Role,
    /// In an array: the elements met so far.
    count: usize,
}

/// The nodes of a text that serde has read as JSON, in document order, the
/// chart first. One pass with a stack of its own, as deep as the text.
fn structure(json: &str) -> Vec<Node> {
    let bytes = json.as_bytes();
    let mut nodes: Vec<Node> = Vec::new();
    let mut stack: Vec<Frame> = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        match bytes[at] {
            b' ' | b'\t' | b'\n' | b'\r' | b':' => at += 1,
            b',' => {
                if let Some(top) = stack.last_mut() {
                    top.expect_key = top.object;
                }
                at += 1;
            }
            b'}' | b']' => {
                if let Some(frame) = stack.pop() {
                    if let Some(node) = frame.node {
                        nodes[node].end = at + 1;
                    }
                    if let Some(list) = frame.list {
                        nodes[frame.owner].lists[list].close = at;
                    }
                }
                at += 1;
            }
            b'"' => {
                let end = string_end(bytes, at);
                match stack.last_mut() {
                    Some(top) if top.object && top.expect_key => {
                        top.expect_key = false;
                        top.pending = top.role.of_key(&key(&json[at..end]));
                    }
                    _ => {
                        let role = next_role(&mut stack);
                        scalar(&mut nodes, &stack, role, at, end);
                    }
                }
                at = end;
            }
            open @ (b'{' | b'[') => {
                let role = next_role(&mut stack);
                let frame = open_frame(&mut nodes, &stack, role, open == b'{', at);
                stack.push(frame);
                at += 1;
            }
            _ => {
                let end = bytes[at..]
                    .iter()
                    .position(|b| matches!(b, b',' | b'}' | b']' | b' ' | b'\t' | b'\n' | b'\r'))
                    .map_or(bytes.len(), |n| at + n);
                let role = next_role(&mut stack);
                scalar(&mut nodes, &stack, role, at, end);
                at = end;
            }
        }
    }
    nodes
}

/// The offset just past the string that starts at `start`.
fn string_end(bytes: &[u8], start: usize) -> usize {
    let mut at = start + 1;
    while at < bytes.len() {
        match bytes[at] {
            b'\\' => at += 2,
            b'"' => return at + 1,
            _ => at += 1,
        }
    }
    bytes.len()
}

/// A key as serde compares it, its escapes decoded.
fn key(quoted: &str) -> Cow<'_, str> {
    let inner = &quoted[1..quoted.len() - 1];
    if inner.contains('\\') {
        serde_json::from_str::<String>(quoted).map_or(Cow::Borrowed(inner), Cow::Owned)
    } else {
        Cow::Borrowed(inner)
    }
}

/// The role of the value that starts now, from the container it stands in.
fn next_role(stack: &mut [Frame]) -> Role {
    match stack.last_mut() {
        None => Role::Chart,
        Some(top) if top.object => std::mem::replace(&mut top.pending, Role::Other),
        Some(top) => {
            let role = top.role.of_element(top.count);
            top.count += 1;
            role
        }
    }
}

/// A new node of `kind` at `start`, joined to the list the innermost array
/// is, if it is a list of nodes.
fn new_node(
    nodes: &mut Vec<Node>,
    stack: &[Frame],
    kind: NodeKind,
    depth: usize,
    start: usize,
) -> usize {
    let index = nodes.len();
    nodes.push(Node {
        kind,
        start,
        end: start,
        depth,
        lists: Vec::new(),
    });
    if let Some(Frame {
        owner,
        list: Some(list),
        ..
    }) = stack.last()
    {
        nodes[*owner].lists[*list].items.push(index);
    }
    index
}

/// The kind and depth of a node that a value of `role` is.
const fn node_of(role: Role) -> Option<(NodeKind, usize)> {
    match role {
        Role::Chart => Some((NodeKind::Chart, 0)),
        Role::State(depth) => Some((NodeKind::State, depth)),
        Role::Action(depth) => Some((NodeKind::Action, depth)),
        _ => None,
    }
}

/// A value that is no array or object: a node that serde reads whole if it
/// stands where a node does, and nothing for this pass otherwise.
fn scalar(nodes: &mut Vec<Node>, stack: &[Frame], role: Role, start: usize, end: usize) {
    if let Some((kind, depth)) = node_of(role) {
        let node = new_node(nodes, stack, kind, depth, start);
        nodes[node].end = end;
    }
}

/// The frame of an array or object of `role` that opens at `at`.
fn open_frame(
    nodes: &mut Vec<Node>,
    stack: &[Frame],
    role: Role,
    object: bool,
    at: usize,
) -> Frame {
    let inherited = stack.last().map_or(0, |top| top.owner);
    let mut frame = Frame {
        role: Role::Other,
        object,
        owner: inherited,
        node: None,
        list: None,
        expect_key: object,
        pending: Role::Other,
        count: 0,
    };
    if let Some((kind, depth)) = node_of(role) {
        let node = new_node(nodes, stack, kind, depth, at);
        frame.node = Some(node);
        // A node written as an array is read whole by serde.
        if object {
            frame.role = role;
            frame.owner = node;
        }
        return frame;
    }
    match role {
        Role::States(_, slot) | Role::Actions(_, slot) if !object => {
            frame.role = role;
            frame.list = Some(nodes[inherited].lists.len());
            nodes[inherited].lists.push(List {
                slot,
                open: at,
                close: at,
                items: Vec::new(),
            });
        }
        Role::Transitions | Role::Invokes | Role::ElseIfs(_) if !object => frame.role = role,
        Role::Transition(_) | Role::Invoke(_) | Role::Kind(_) | Role::ElseIf(..) if object => {
            frame.role = role;
        }
        _ => {}
    }
    frame
}

// ── The read of every node ─────────────────────────────────────────────

/// A value read from a node's own text.
#[derive(Debug)]
enum Value {
    Chart(Statechart),
    State(State),
    Action(Action),
    /// Moved into the node that holds it.
    Taken,
}

#[cfg(test)]
thread_local! {
    /// The bytes copied into own texts on this thread.
    static COPIED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Where one piece of an own text starts there and in the text it was
/// copied from; it runs to the start of the next piece.
#[derive(Debug, Clone, Copy)]
struct Segment {
    own: usize,
    text: usize,
}

/// Write the own text of `node` into `own`: its span with the content of
/// each list it holds directly left out and the brackets kept.
fn own_text(json: &str, node: &Node, own: &mut String, segments: &mut Vec<Segment>) {
    own.clear();
    segments.clear();
    let mut from = node.start;
    let mut push = |own: &mut String, from: usize, to: usize| {
        segments.push(Segment {
            own: own.len(),
            text: from,
        });
        own.push_str(&json[from..to]);
        #[cfg(test)]
        COPIED.with(|copied| copied.set(copied.get() + (to - from)));
    };
    for list in &node.lists {
        push(own, from, list.open + 1);
        from = list.close;
    }
    push(own, from, node.end);
}

/// Read every node from its own text, in document order, and refuse a state
/// past `max_depth` or an action past `max_action_depth` when it is read.
fn read_nodes(
    json: &str,
    nodes: &[Node],
    max_depth: usize,
    max_action_depth: usize,
) -> Result<Vec<Value>> {
    let mut own = String::new();
    let mut segments = Vec::new();
    let mut values = Vec::with_capacity(nodes.len());
    for node in nodes {
        own_text(json, node, &mut own, &mut segments);
        let fault = |e: serde_json::Error| own_fault(&e, &own, &segments, json);
        let value = match node.kind {
            NodeKind::Chart => Value::Chart(serde_json::from_str(&own).map_err(fault)?),
            NodeKind::State => {
                let state: State = serde_json::from_str(&own).map_err(fault)?;
                if node.depth > max_depth {
                    return Err(ScxmlError::DepthLimitExceeded {
                        state: state.id.to_string(),
                        limit: max_depth,
                    });
                }
                Value::State(state)
            }
            NodeKind::Action => {
                let action: Action = serde_json::from_str(&own).map_err(fault)?;
                if node.depth > max_action_depth {
                    return Err(too_deep(max_action_depth));
                }
                Value::Action(action)
            }
        };
        values.push(value);
    }
    Ok(values)
}

/// The refusal of actions nested past `limit`.
const fn too_deep(limit: usize) -> ScxmlError {
    ScxmlError::LimitExceeded {
        what: Limit::ActionNesting,
        limit,
        actual: limit + 1,
    }
}

/// serde's fault in an own text, placed at the line and column of the text
/// it was copied from.
fn own_fault(error: &serde_json::Error, own: &str, segments: &[Segment], json: &str) -> ScxmlError {
    let text = error.to_string();
    let suffix = format!(" at line {} column {}", error.line(), error.column());
    let Some(message) = text.strip_suffix(suffix.as_str()) else {
        return ScxmlError::Json(bounded(&text).to_string());
    };
    // serde's column counts the bytes after the last line break before the fault.
    let line_start = own
        .match_indices('\n')
        .nth(error.line().saturating_sub(2))
        .map_or(0, |(at, _)| at + 1);
    let at = if error.line() <= 1 {
        error.column()
    } else {
        line_start + error.column()
    };
    let in_text = segments
        .iter()
        .rev()
        .find(|segment| segment.own <= at)
        .map_or(at, |segment| segment.text + (at - segment.own));
    // The place can lie inside a character, so the text before it is bytes.
    let before = &json.as_bytes()[..in_text.min(json.len())];
    let line = 1 + before.iter().filter(|b| **b == b'\n').count();
    let column = before
        .iter()
        .rposition(|b| *b == b'\n')
        .map_or(before.len(), |nl| before.len() - nl - 1);
    ScxmlError::Json(format!(
        "{} at line {line} column {column}",
        bounded(message)
    ))
}

// ── The assembly ───────────────────────────────────────────────────────

/// Move every value into the lists of the node that holds it, the last node
/// first, so that each value is whole when it moves; the chart is the
/// first node.
fn assemble(nodes: &mut [Node], values: &mut [Value]) -> Result<Statechart> {
    for index in (0..nodes.len()).rev() {
        let lists = std::mem::take(&mut nodes[index].lists);
        let mut value = std::mem::replace(&mut values[index], Value::Taken);
        for list in lists {
            fill(&mut value, &list, values)?;
        }
        values[index] = value;
    }
    match values
        .first_mut()
        .map(|value| std::mem::replace(value, Value::Taken))
    {
        Some(Value::Chart(chart)) => Ok(chart),
        _ => Err(ScxmlError::Json("the text holds no chart".into())),
    }
}

/// The states a list holds, moved out of `values`.
fn states_of(list: &List, values: &mut [Value]) -> Result<Vec<State>> {
    list.items
        .iter()
        .map(
            |item| match std::mem::replace(&mut values[*item], Value::Taken) {
                Value::State(state) => Ok(state),
                _ => Err(ScxmlError::Json("a state list holds another value".into())),
            },
        )
        .collect()
}

/// The actions a list holds, moved out of `values`.
fn actions_of(list: &List, values: &mut [Value]) -> Result<Vec<Action>> {
    list.items
        .iter()
        .map(
            |item| match std::mem::replace(&mut values[*item], Value::Taken) {
                Value::Action(action) => Ok(action),
                _ => Err(ScxmlError::Json(
                    "an action list holds another value".into(),
                )),
            },
        )
        .collect()
}

/// The refusal of a list whose slot the value read does not have, which
/// serde's read of the own text, with unknown keys refused, rules out.
fn no_slot(key: &str) -> ScxmlError {
    ScxmlError::Json(format!("unknown field `{key}`"))
}

/// Move the values of `list` into its slot of `value`.
fn fill(value: &mut Value, list: &List, values: &mut [Value]) -> Result<()> {
    match (value, list.slot) {
        (Value::Chart(chart), Slot::States) => chart.states.append(&mut states_of(list, values)?),
        (Value::State(state), Slot::Children) => {
            state.children.append(&mut states_of(list, values)?);
        }
        (Value::State(state), Slot::OnEntry) => {
            state.on_entry.append(&mut actions_of(list, values)?);
        }
        (Value::State(state), Slot::OnExit) => state.on_exit.append(&mut actions_of(list, values)?),
        (Value::State(state), Slot::InitialActions) => {
            state.initial_actions.append(&mut actions_of(list, values)?);
        }
        (Value::State(state), Slot::TransitionActions(index)) => state
            .transitions
            .get_mut(index)
            .ok_or_else(|| no_slot("actions"))?
            .actions
            .append(&mut actions_of(list, values)?),
        (Value::State(state), Slot::InvokeFinalize(index)) => state
            .invokes
            .get_mut(index)
            .ok_or_else(|| no_slot("finalize"))?
            .finalize
            .append(&mut actions_of(list, values)?),
        (Value::Action(action), slot) => {
            let mut read = actions_of(list, values)?;
            match (&mut action.kind, slot) {
                (
                    ActionKind::If { actions, .. } | ActionKind::Foreach { actions, .. },
                    Slot::KindActions,
                ) => actions.append(&mut read),
                (
                    ActionKind::If {
                        else_actions: Some(actions),
                        ..
                    },
                    Slot::ElseActions,
                ) => actions.append(&mut read),
                (ActionKind::If { else_ifs, .. }, Slot::ElseIfActions(index)) => else_ifs
                    .get_mut(index)
                    .ok_or_else(|| no_slot("actions"))?
                    .actions
                    .append(&mut read),
                (_, Slot::ElseActions) => return Err(no_slot("else_actions")),
                _ => return Err(no_slot("actions")),
            }
        }
        (_, Slot::States) => return Err(no_slot("states")),
        (_, Slot::Children) => return Err(no_slot("children")),
        (_, Slot::OnEntry) => return Err(no_slot("on_entry")),
        (_, Slot::OnExit) => return Err(no_slot("on_exit")),
        (_, Slot::InitialActions) => return Err(no_slot("initial_actions")),
        (_, Slot::InvokeFinalize(_)) => return Err(no_slot("finalize")),
        (_, Slot::TransitionActions(_) | Slot::KindActions | Slot::ElseIfActions(_)) => {
            return Err(no_slot("actions"));
        }
        (_, Slot::ElseActions) => return Err(no_slot("else_actions")),
    }
    Ok(())
}

/// Refuse a state past `max_depth` or actions past `max_action_depth`
/// anywhere in the chart: serde reads a node written as an array, and the
/// lists inside it, whole, and this walk, with stacks of its own, bounds
/// what such a read holds as the read of the nodes bounds the rest.
fn bound_states_and_actions(
    chart: &Statechart,
    max_depth: usize,
    max_action_depth: usize,
) -> Result<()> {
    let mut lists: Vec<(&[Action], usize)> = Vec::new();
    for visit in chart.walk() {
        let Visit::Enter { state, depth, .. } = visit else {
            continue;
        };
        if depth > max_depth {
            return Err(ScxmlError::DepthLimitExceeded {
                state: state.id.to_string(),
                limit: max_depth,
            });
        }
        lists.extend(state_action_lists(state).map(|list| (list, 0)));
        while let Some((list, depth)) = lists.pop() {
            if list.is_empty() {
                continue;
            }
            if depth > max_action_depth {
                return Err(too_deep(max_action_depth));
            }
            for action in list {
                lists.extend(nested_lists(action).map(|inner| (inner, depth + 1)));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_simple_json() {
        let json = r#"{
            "initial": ["draft"],
            "states": [
                {
                    "id": "draft",
                    "kind": "atomic",
                    "transitions": [
                        { "event": "submit", "targets": ["review"], "actions": [] }
                    ],
                    "on_entry": [],
                    "on_exit": [],
                    "children": []
                },
                {
                    "id": "review",
                    "kind": "atomic",
                    "transitions": [
                        { "event": "approve", "targets": ["approved"], "actions": [] }
                    ],
                    "on_entry": [],
                    "on_exit": [],
                    "children": []
                },
                {
                    "id": "approved",
                    "kind": "final",
                    "transitions": [],
                    "on_entry": [],
                    "on_exit": [],
                    "children": []
                }
            ]
        }"#;

        let chart = parse_json(json).unwrap();
        assert_eq!(chart.initial, ["draft"]);
        assert_eq!(chart.states.len(), 3);
    }

    /// `levels` of `if` around a raise, each in the `else_ifs` branch of the
    /// one above it.
    fn ifs_in_branches(levels: usize) -> String {
        let open = r#"{"kind": {"type": "if", "cond": "c", "actions": [], "else_ifs": [{"cond": "d", "actions": ["#;
        let close = "]}]}}";
        let mut text = open.repeat(levels);
        text.push_str(r#"{"kind": {"type": "raise", "event": "deepest"}}"#);
        text.push_str(&close.repeat(levels));
        text
    }

    /// A chain of `levels` states, `s0` at the top, whose states at the
    /// depths in `with_actions` hold `actions` on entry. Built as text, with
    /// no model value written.
    fn chain(levels: usize, with_actions: &[usize], actions: &str) -> String {
        let mut json = String::from(r#"{"initial": ["s0"], "states": ["#);
        for depth in 0..levels {
            let kind = if depth + 1 == levels {
                "atomic"
            } else {
                "compound"
            };
            json.push_str(&format!(r#"{{"id": "s{depth}", "kind": "{kind}""#));
            if with_actions.contains(&depth) {
                json.push_str(&format!(r#", "on_entry": [{actions}]"#));
            }
            if depth + 1 < levels {
                json.push_str(r#", "children": ["#);
            }
        }
        for depth in (0..levels).rev() {
            if depth + 1 < levels {
                json.push(']');
            }
            json.push('}');
        }
        json.push_str("]}");
        json
    }

    /// The depth of the deepest state, by the walk.
    fn deepest(chart: &Statechart) -> usize {
        chart
            .walk()
            .filter_map(|visit| match visit {
                crate::model::Visit::Enter { depth, .. } => Some(depth),
                crate::model::Visit::Leave { .. } => None,
            })
            .max()
            .unwrap_or(0)
    }

    #[test]
    fn reading_chart_json_at_the_depth_ceiling_fits_a_small_stack() {
        let levels = crate::ceiling_factor() * crate::Depth::CEILING;
        let json = chain(
            levels,
            &[crate::DEFAULT_MAX_DEPTH, levels - 1],
            &ifs_in_branches(MAX_ACTION_DEPTH),
        );
        let read = std::thread::Builder::new()
            .stack_size(crate::CEILING_STACK)
            .spawn(move || {
                read_chart_json(&json, levels, MAX_ACTION_DEPTH)
                    .map(|chart| (chart.states.len(), deepest(&chart)))
            })
            .unwrap()
            .join()
            .unwrap();
        assert_eq!(read, Ok((1, levels - 1)));
    }

    /// Run `f` on a thread of 256 KiB.
    fn on_a_small_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(f)
            .unwrap()
            .join()
            .unwrap()
    }

    #[test]
    fn the_json_reader_keeps_no_call_depth() {
        const LEVELS: usize = 10_000;
        let states = chain(LEVELS, &[], "");
        let read = on_a_small_stack(move || {
            read_chart_json(&states, LEVELS, MAX_ACTION_DEPTH).map(|chart| deepest(&chart))
        });
        assert_eq!(read, Ok(LEVELS - 1));

        let actions = chain(1, &[0], &ifs_in_branches(LEVELS));
        let read = on_a_small_stack(move || {
            read_chart_json(&actions, crate::DEFAULT_MAX_DEPTH, LEVELS)
                .map(|chart| chart.states[0].on_entry.len())
        });
        assert_eq!(read, Ok(1));
    }

    #[test]
    fn the_scan_refuses_deep_text_without_recursion() {
        let limit = max_nesting(crate::DEFAULT_MAX_DEPTH, MAX_ACTION_DEPTH);
        assert_eq!(limit, 301);
        let brackets = "[".repeat(1_000_000);
        let deep = brackets.clone();
        let read = on_a_small_stack(move || parse_json(&deep).map(|_| ()));
        assert_eq!(
            read,
            Err(ScxmlError::LimitExceeded {
                what: Limit::JsonNesting,
                limit,
                actual: limit + 1,
            })
        );
        // Inside a string the brackets are text: the chart is a string,
        // which serde refuses.
        let quoted = format!("\"{brackets}\"");
        let read = on_a_small_stack(move || parse_json(&quoted).map(|_| ()));
        assert!(
            matches!(&read, Err(ScxmlError::Json(text)) if text.contains("invalid type: string")),
            "{read:?}"
        );
    }

    /// The bytes copied into own texts while `f` runs.
    fn copied(f: impl FnOnce()) -> usize {
        COPIED.with(|copied| copied.set(0));
        f();
        COPIED.with(std::cell::Cell::get)
    }

    #[test]
    fn the_json_reader_copies_each_byte_once() {
        let state = |id: &str, children: &str| {
            format!(
                r#"{{"id": "{id}", "kind": "atomic", "on_entry": [{{"kind": {{"type": "raise", "event": "e"}}}}], "transitions": [{{"event": "go", "targets": ["{id}"], "actions": [{{"kind": {{"type": "raise", "event": "f"}}}}]}}]{children}}}"#
            )
        };
        // A chain of 64 states.
        let mut chain = String::from(r#"{"initial": ["s0"], "states": ["#);
        let mut lists = 1;
        for depth in 0..64 {
            let text = state(&format!("s{depth}"), r#", "children": ["#);
            chain.push_str(&text[..text.len() - 1]);
            lists += 3;
        }
        for _ in 0..64 {
            chain.push_str("]}");
        }
        chain.push_str("]}");
        assert!(parse_json(&chain).is_ok());
        let count = copied(|| {
            parse_json(&chain).unwrap();
        });
        assert!(
            count <= chain.len() + 2 * lists,
            "{count} of {}",
            chain.len()
        );

        // 10,000 sibling states.
        let siblings: Vec<String> = (0..10_000).map(|i| state(&format!("s{i}"), "")).collect();
        let wide = format!(
            r#"{{"initial": ["s0"], "states": [{}]}}"#,
            siblings.join(",")
        );
        let lists = 1 + 2 * 10_000;
        let count = copied(|| {
            parse_json(&wide).unwrap();
        });
        assert!(count <= wide.len() + 2 * lists, "{count} of {}", wide.len());
    }

    #[test]
    fn a_node_written_as_an_array_is_bounded_too() {
        // serde reads a state written as an array whole, by position; the
        // walk after the read bounds what it holds.
        let deep_positional = chain(3, &[], "");
        assert!(read_chart_json(&deep_positional, 2, MAX_ACTION_DEPTH).is_ok());
        assert_eq!(
            read_chart_json(&deep_positional, 1, MAX_ACTION_DEPTH),
            Err(ScxmlError::DepthLimitExceeded {
                state: "s2".to_string(),
                limit: 1,
            })
        );
        let written = serde_json::to_value(parse_json(&deep_positional).unwrap()).unwrap();
        let mut top = written["states"][0].clone();
        let order = [
            "id",
            "kind",
            "transitions",
            "on_entry",
            "on_exit",
            "children",
            "initial",
            "initial_actions",
            "invokes",
            "datamodel",
            "donedata",
        ];
        let as_array: Vec<serde_json::Value> = order.iter().map(|key| top[*key].take()).collect();
        let text = format!(
            r#"{{"initial": ["s0"], "states": [{}]}}"#,
            serde_json::Value::Array(as_array)
        );
        assert!(
            serde_json::from_str::<Statechart>(&text).is_ok(),
            "the derived read takes a state by position"
        );
        assert!(read_chart_json(&text, 2, MAX_ACTION_DEPTH).is_ok());
        assert_eq!(
            read_chart_json(&text, 1, MAX_ACTION_DEPTH),
            Err(ScxmlError::DepthLimitExceeded {
                state: "s2".to_string(),
                limit: 1,
            })
        );
    }
}
