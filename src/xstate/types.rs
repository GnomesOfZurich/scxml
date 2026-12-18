//! The serde types of XState v5 machine JSON that the exporter writes.
//!
//! [`super::export`] builds them from a
//! [`Statechart`](crate::model::statechart::Statechart) and serde writes
//! them as JSON. The importer reads the JSON text into a tree of its own
//! (`super::json`), which keeps the order of the keys and refuses a
//! repeated key.

use serde::ser::SerializeMap;
use serde::{Serialize, Serializer};

/// A JSON object whose entries keep the order they were inserted in.
///
/// XState gives the order of `states`, `on` and `after` a meaning (the order
/// of child states, and the order in which transitions are tried), so the
/// exporter writes these maps in the order of the chart.
#[derive(Debug, Clone, PartialEq)]
pub struct OrderedMap<V> {
    entries: Vec<(String, V)>,
}

impl<V> Default for OrderedMap<V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
        }
    }
}

impl<V> OrderedMap<V> {
    /// An empty map.
    pub fn new() -> Self {
        Self::default()
    }

    /// Whether the map has no entry.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Append an entry. The caller keeps the keys distinct.
    pub(crate) fn push(&mut self, key: String, value: V) {
        self.entries.push((key, value));
    }
}

impl<V> FromIterator<(String, V)> for OrderedMap<V> {
    fn from_iter<I: IntoIterator<Item = (String, V)>>(iter: I) -> Self {
        Self {
            entries: iter.into_iter().collect(),
        }
    }
}

impl<V: Serialize> Serialize for OrderedMap<V> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.entries.len()))?;
        for (k, v) in &self.entries {
            map.serialize_entry(k, v)?;
        }
        map.end()
    }
}

/// The target of a transition or of a history node: one state, or several
/// (a transition into several regions of a parallel state).
#[derive(Debug, Clone, PartialEq, Serialize)]
#[serde(untagged)]
pub enum XTarget {
    /// One target.
    One(String),
    /// Several targets.
    Many(Vec<String>),
}

/// The machine: its id, the key of its initial state, its states and its
/// context. The exporter writes no transition and no action on the
/// machine itself.
#[derive(Debug, Clone, Serialize)]
pub struct XStateMachine {
    /// Machine identifier.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub id: Option<String>,

    /// Initial child state key.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub initial: Option<String>,

    /// Child states keyed by name, in document order.
    #[serde(skip_serializing_if = "OrderedMap::is_empty")]
    pub states: OrderedMap<XStateNode>,

    /// Context (maps to datamodel), in the order of the data items.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub context: Option<OrderedMap<serde_json::Value>>,
}

/// The `initial` of a compound state: the key of the child it enters, or
/// that key with the actions the state runs before entering it.
#[derive(Debug, Clone, Serialize)]
#[serde(untagged)]
pub enum XInitial {
    /// The key of the child.
    Key(String),
    /// The key and the initial actions.
    Object {
        /// The key of the child.
        target: String,
        /// The initial actions.
        actions: Vec<XActionValue>,
    },
}

/// A single state node in XState JSON; its key in the parent's `states` is
/// its name.
#[derive(Debug, Clone, Serialize)]
pub struct XStateNode {
    /// The node's id, which a target names as `#id`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub id: Option<String>,

    /// Initial child state (for compound states).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub initial: Option<XInitial>,

    /// State type: "parallel", "final", "history", or absent.
    #[serde(rename = "type", skip_serializing_if = "Option::is_none")]
    pub state_type: Option<String>,

    /// Child states, in document order.
    #[serde(skip_serializing_if = "OrderedMap::is_empty")]
    pub states: OrderedMap<XStateNode>,

    /// Event-keyed transitions, in the order they are tried.
    #[serde(skip_serializing_if = "OrderedMap::is_empty")]
    pub on: OrderedMap<XTransitionValue>,

    /// Eventless transitions.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub always: Option<XTransitionValue>,

    /// Delayed transitions, keyed by milliseconds or by the name of a delay.
    #[serde(skip_serializing_if = "OrderedMap::is_empty")]
    pub after: OrderedMap<XTransitionValue>,

    /// Entry actions, then the invocations.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub entry: Vec<XActionValue>,

    /// Exit actions.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub exit: Vec<XActionValue>,

    /// History kind for history states: "shallow" or "deep".
    #[serde(skip_serializing_if = "Option::is_none")]
    pub history: Option<String>,

    /// Default target of a history state.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target: Option<XTarget>,
}

/// XState transitions are polymorphic: a string, an object, or an array.
#[derive(Debug, Clone, Serialize)]
#[serde(untagged)]
pub enum XTransitionValue {
    /// Simple target string: `"nextState"`.
    Simple(String),
    /// Single transition object.
    Object(XTransitionObject),
    /// Array of transition objects (multiple transitions for one event).
    Array(Vec<XTransitionItem>),
}

/// A single transition item within an array.
#[derive(Debug, Clone, Serialize)]
#[serde(untagged)]
pub enum XTransitionItem {
    /// Simple target string.
    Simple(String),
    /// Full transition object.
    Object(XTransitionObject),
}

/// A fully specified transition.
#[derive(Debug, Clone, Serialize)]
pub struct XTransitionObject {
    /// Target state or states. If absent, the transition is targetless: it
    /// runs its actions and no state is exited or entered.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target: Option<XTarget>,

    /// Guard name.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub guard: Option<String>,

    /// Actions to execute during the transition.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub actions: Vec<XActionValue>,

    /// Whether the transition exits and enters its source again when its
    /// targets are the source or its descendants. XState's default is false.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reenter: Option<bool>,
}

/// Action can be a string or a typed object.
#[derive(Debug, Clone, Serialize)]
#[serde(untagged)]
pub enum XActionValue {
    /// Simple action name string.
    Simple(String),
    /// Typed action object.
    Object(XActionObject),
}

/// Typed action: `{ type: "actionName", params: { ... } }`.
#[derive(Debug, Clone, Serialize)]
pub struct XActionObject {
    /// Action type/name.
    #[serde(rename = "type")]
    pub action_type: String,

    /// Optional parameters, in the order of the chart.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub params: Option<OrderedMap<XParam>>,
}

/// The value of a param: a string for a custom action, and in the reserved
/// form a string, a flag, a list of strings, of actions, of branches or of
/// params, or a content.
#[derive(Debug, Clone, Serialize)]
#[serde(untagged)]
pub enum XParam {
    /// A string.
    Text(String),
    /// `autoforward`.
    Flag(bool),
    /// A namelist.
    Texts(Vec<String>),
    /// A list of actions: a foreach's body, an invocation's `finalize`.
    Actions(Vec<XActionValue>),
    /// The branches of an if.
    Branches(Vec<XBranch>),
    /// The params of a send or an invocation.
    Params(Vec<XParamItem>),
    /// The content of a send or an invocation.
    Content(XContent),
}

/// A branch of an if: its condition, absent for the else, and its actions.
#[derive(Debug, Clone, Serialize)]
pub struct XBranch {
    /// The condition.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cond: Option<String>,
    /// The actions, written even when there is none.
    pub actions: Vec<XActionValue>,
}

/// A param of a send or an invocation: its name and its expression or its
/// location.
#[derive(Debug, Clone, Serialize)]
pub struct XParamItem {
    /// The name.
    pub name: String,
    /// The expression.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub expr: Option<String>,
    /// The location.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub location: Option<String>,
}

/// A content: an expression or an inline text.
#[derive(Debug, Clone, Serialize)]
pub struct XContent {
    /// The expression.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub expr: Option<String>,
    /// The inline text.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub text: Option<String>,
}
