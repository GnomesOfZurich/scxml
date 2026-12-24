// With the rkyv feature, the derive on `ActionKind` and `SendMessage`
// generates resolver enums whose variants have named fields, written with no
// doc attribute. The module is private and its types are re-exported by name
// from `crate::model`, so the resolvers are not public and the whole module
// is linted.

use compact_str::CompactString;
use serde::{Deserialize, Serialize};

use super::invoke::{Content, Param, ValueOrExpr};
use super::state::State;

/// The number of nested levels of actions allowed below a top-level action:
/// 33 levels in all.
///
/// A top-level action, one directly in a state's entry, exit or initial
/// actions, a transition's actions or an invocation's `<finalize>`, is at
/// depth 0, and each `<if>` branch or `<foreach>` body holding actions adds a
/// level. It is separate from [`crate::DEFAULT_MAX_DEPTH`], which bounds the
/// state tree.
///
/// These entries refuse an action deeper than this: the XML reader
/// (`parse_xml` and `sanitize::parse_untrusted`); the chart JSON reader
/// (`parse_json` and `sanitize::parse_json_untrusted`), while it reads;
/// `sanitize::check`; the XState readers
/// (`xstate::parse_xstate`, `xstate::parse_xstate_with_warnings`,
/// `xstate::parse_xstate_value`, `xstate::parse_xstate_value_with_warnings`
/// and `xstate::parse_xstate_untrusted`), before they read the machine;
/// `validate` and `validate_all`; [`crate::resolve()`] and
/// [`crate::resolve_with`], before they intern an action;
/// `ResolvedChart::from_json`, `from_json_with` and `from_json_unchecked`;
/// `to_xml` and `write_xml`, before they write a byte; `to_json` and
/// `to_json_string`, before they write anything; and the XState writers
/// (`to_xstate` and `xstate::to_xstate_value`), before they write
/// anything. `from_archived_bytes` derives its validation bound from it.
pub const MAX_ACTION_DEPTH: usize = 32;

/// The action lists `action` holds one level below it: an `If`'s own
/// actions, each `ElseIf`'s and the `else` actions, or a `Foreach`'s
/// actions.
pub(crate) fn nested_lists(action: &Action) -> impl Iterator<Item = &[Action]> {
    let (own, branches, other) = match &action.kind {
        ActionKind::If {
            actions,
            else_ifs,
            else_actions,
            ..
        } => (
            Some(actions.as_slice()),
            else_ifs.as_slice(),
            else_actions.as_deref(),
        ),
        ActionKind::Foreach { actions, .. } => (Some(actions.as_slice()), [].as_slice(), None),
        _ => (None, [].as_slice(), None),
    };
    own.into_iter()
        .chain(branches.iter().map(|branch| branch.actions.as_slice()))
        .chain(other)
}

/// The top-level action lists of `state`: its entry, initial and exit
/// actions, the actions of each of its transitions and the `<finalize>` of
/// each of its invocations.
pub(crate) fn state_action_lists(state: &State) -> impl Iterator<Item = &[Action]> {
    [
        state.on_entry.as_slice(),
        state.initial_actions.as_slice(),
        state.on_exit.as_slice(),
    ]
    .into_iter()
    .chain(state.transitions.iter().map(|t| t.actions.as_slice()))
    .chain(state.invokes.iter().map(|i| i.finalize.as_slice()))
}

/// The depth of the first action deeper than [`MAX_ACTION_DEPTH`] in
/// `lists`, or `None` when every action lies within the bound.
///
/// Each of `lists` holds top-level actions, at depth 0, and each list an
/// action holds is one level deeper than the action. The walk keeps its own
/// stack of lists and never recurses, visits each action at most once, and
/// stops at the first action past the bound, so a depth it returns is
/// always `MAX_ACTION_DEPTH + 1`.
pub(crate) fn action_depth_past_bound<'a>(
    lists: impl IntoIterator<Item = &'a [Action]>,
) -> Option<usize> {
    // A list without actions is passed over before the stack, so that a
    // state without actions allocates nothing here.
    let mut stack: Vec<(&'a [Action], usize)> = Vec::new();
    for list in lists.into_iter().filter(|list| !list.is_empty()) {
        stack.push((list, 0));
        while let Some((list, depth)) = stack.pop() {
            if list.is_empty() {
                continue;
            }
            if depth > MAX_ACTION_DEPTH {
                return Some(depth);
            }
            for action in list {
                stack.extend(nested_lists(action).map(|inner| (inner, depth + 1)));
            }
        }
    }
    None
}

/// An action descriptor: a named reference to an action, NOT executable code.
///
/// Actions are stored as data in the statechart model. The calling code
/// resolves action names to actual implementations.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[cfg_attr(
    feature = "rkyv",
    rkyv(
        serialize_bounds(__S: rkyv::ser::Writer + rkyv::ser::Allocator, <__S as rkyv::rancor::Fallible>::Error: rkyv::rancor::Source),
        deserialize_bounds(__D::Error: rkyv::rancor::Source),
        bytecheck(bounds(
            __C: rkyv::validation::ArchiveContext,
            <__C as rkyv::rancor::Fallible>::Error: rkyv::rancor::Source,
        )),
    )
)]
#[serde(deny_unknown_fields)]
pub struct Action {
    /// The kind of action.
    #[cfg_attr(feature = "rkyv", rkyv(omit_bounds))]
    pub kind: ActionKind,
}

/// Discriminated action types matching W3C SCXML executable content elements.
/// All are stored as descriptors (names/targets), never executed by this crate.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[cfg_attr(
    feature = "rkyv",
    rkyv(
        serialize_bounds(__S: rkyv::ser::Writer + rkyv::ser::Allocator, <__S as rkyv::rancor::Fallible>::Error: rkyv::rancor::Source),
        deserialize_bounds(__D::Error: rkyv::rancor::Source),
        bytecheck(bounds(
            __C: rkyv::validation::ArchiveContext,
            <__C as rkyv::rancor::Fallible>::Error: rkyv::rancor::Source,
        )),
    )
)]
#[serde(tag = "type", rename_all = "snake_case", deny_unknown_fields)]
pub enum ActionKind {
    /// `<raise event="..."/>`: queue an internal event.
    Raise {
        /// Event name to raise.
        event: CompactString,
    },

    /// `<send>`: sends a message to a target, now or after a delay.
    Send {
        /// What is sent: an event with its data, or a `<content>` child.
        message: SendMessage,
        /// The `target` pair; `None` sends to the caller's default target.
        target: Option<ValueOrExpr>,
        /// The `type` pair.
        send_type: Option<ValueOrExpr>,
        /// The `id` a `<cancel sendid>` names, or the `idlocation`.
        id: Option<ValueOrExpr>,
        /// The `delay` pair, its value a CSS2 time (`1s`, `250ms`) or an ISO
        /// 8601 duration (`PT1S`); `None` sends at once.
        delay: Option<ValueOrExpr>,
    },

    /// `<assign location="..">`: the value is the `expr` attribute or the
    /// element's children. Data mutation descriptor.
    Assign {
        /// Data location to assign to.
        location: CompactString,
        /// The `expr` attribute or the children, as written, not evaluated.
        value: Content,
    },

    /// `<log label="..." expr="..."/>`. Logging descriptor.
    Log {
        /// Optional log label.
        label: Option<CompactString>,
        /// Optional log expression.
        expr: Option<CompactString>,
    },

    /// `<cancel sendid="..">` or `<cancel sendidexpr="..">`: cancels a delayed
    /// send.
    Cancel {
        /// The `sendid` pair: the id of the send to cancel.
        sendid: ValueOrExpr,
    },

    /// `<if cond=".."> .. <elseif cond=".."/> .. <else/> .. </if>`.
    If {
        /// The condition of the `<if>`: a guard name the caller evaluates.
        cond: CompactString,
        /// The actions run when `cond` holds.
        #[cfg_attr(feature = "rkyv", rkyv(omit_bounds))]
        actions: Vec<Action>,
        /// The `<elseif>` branches, in order.
        #[serde(default)]
        #[cfg_attr(feature = "rkyv", rkyv(omit_bounds))]
        else_ifs: Vec<ElseIf>,
        /// The `<else>` actions; `None` without `<else>`.
        #[serde(default)]
        #[cfg_attr(feature = "rkyv", rkyv(omit_bounds))]
        else_actions: Option<Vec<Action>>,
    },

    /// `<foreach array="..." item="..." index="..."> ... </foreach>` iteration block.
    Foreach {
        /// Array expression to iterate over.
        array: CompactString,
        /// Variable name bound to the current item.
        item: CompactString,
        /// Optional variable name bound to the current index.
        index: Option<CompactString>,
        /// Actions executed for each iteration.
        #[cfg_attr(feature = "rkyv", rkyv(omit_bounds))]
        actions: Vec<Action>,
    },

    /// `<script>...</script>`: inline script content (stored, never executed).
    Script {
        /// The script source text.
        content: CompactString,
    },

    /// Custom named action, resolved by the caller.
    Custom {
        /// Action name.
        name: CompactString,
        /// Optional key-value parameters.
        #[serde(default)]
        params: Vec<(CompactString, CompactString)>,
    },
}

/// What a `<send>` sends: an event, with the data it carries, or a
/// `<content>` child, never both.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum SendMessage {
    /// An event, with its `namelist` and `<param>` children.
    Event {
        /// The `event` pair.
        event: ValueOrExpr,
        /// The `namelist` attribute, split on XML white space.
        #[serde(default)]
        namelist: Vec<CompactString>,
        /// The `<param>` children.
        #[serde(default)]
        params: Vec<Param>,
    },
    /// A `<content>` child.
    Content(Content),
}

impl SendMessage {
    /// An event written as itself, with no data.
    pub fn event(event: impl Into<CompactString>) -> Self {
        Self::Event {
            event: ValueOrExpr::Value(event.into()),
            namelist: Vec::new(),
            params: Vec::new(),
        }
    }

    /// The name of the event when the `event` attribute writes it: `None`
    /// for an event an expression computes (`eventexpr`), whose name only
    /// the caller knows, and for a `<content>` message, which names no event.
    ///
    /// ```
    /// use scxml::model::{SendMessage, ValueOrExpr};
    ///
    /// assert_eq!(SendMessage::event("done").event_name(), Some("done"));
    /// let computed = SendMessage::Event {
    ///     event: ValueOrExpr::Expr("next".into()),
    ///     namelist: Vec::new(),
    ///     params: Vec::new(),
    /// };
    /// assert_eq!(computed.event_name(), None);
    /// ```
    pub fn event_name(&self) -> Option<&str> {
        match self {
            Self::Event { event, .. } => event.value(),
            Self::Content(_) => None,
        }
    }
}

/// One `<elseif>` branch of an `If` action.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[cfg_attr(
    feature = "rkyv",
    rkyv(
        serialize_bounds(__S: rkyv::ser::Writer + rkyv::ser::Allocator, <__S as rkyv::rancor::Fallible>::Error: rkyv::rancor::Source),
        deserialize_bounds(__D::Error: rkyv::rancor::Source),
        bytecheck(bounds(
            __C: rkyv::validation::ArchiveContext,
            <__C as rkyv::rancor::Fallible>::Error: rkyv::rancor::Source,
        )),
    )
)]
#[serde(deny_unknown_fields)]
pub struct ElseIf {
    /// The condition of the `<elseif>`: a guard name the caller evaluates.
    pub cond: CompactString,
    /// The actions run when `cond` holds and no condition before it does.
    #[cfg_attr(feature = "rkyv", rkyv(omit_bounds))]
    pub actions: Vec<Action>,
}

/// Moves the actions `action` holds onto `stack`, for the drop that does
/// not recurse: the three lists of an `If` and the list of a `Foreach`.
fn take_nested(action: &mut Action, stack: &mut Vec<Action>) {
    match &mut action.kind {
        ActionKind::If {
            actions,
            else_ifs,
            else_actions,
            ..
        } => {
            stack.append(actions);
            for branch in else_ifs.iter_mut() {
                stack.append(&mut branch.actions);
            }
            if let Some(list) = else_actions {
                stack.append(list);
            }
        }
        ActionKind::Foreach { actions, .. } => stack.append(actions),
        _ => {}
    }
}

impl Drop for Action {
    /// Drops the nested actions without recursion: the actions inside every
    /// `If` (its own, each `ElseIf`'s and the `else` actions) and `Foreach`
    /// are moved onto one stack and dropped one by one, each with its own
    /// nested actions taken first.
    fn drop(&mut self) {
        let mut stack = Vec::new();
        take_nested(self, &mut stack);
        while let Some(mut action) = stack.pop() {
            take_nested(&mut action, &mut stack);
        }
    }
}

impl Action {
    /// Create a raise action.
    pub fn raise(event: impl Into<CompactString>) -> Self {
        Self {
            kind: ActionKind::Raise {
                event: event.into(),
            },
        }
    }

    /// Create a send action of the event `event`, written as itself.
    pub fn send(event: impl Into<CompactString>) -> Self {
        Self {
            kind: ActionKind::Send {
                message: SendMessage::event(event),
                target: None,
                send_type: None,
                id: None,
                delay: None,
            },
        }
    }

    /// Create a custom named action.
    pub fn custom(name: impl Into<CompactString>) -> Self {
        Self {
            kind: ActionKind::Custom {
                name: name.into(),
                params: Vec::new(),
            },
        }
    }

    /// Create an assign action descriptor whose value is the expression
    /// `expr`.
    pub fn assign(location: impl Into<CompactString>, expr: impl Into<CompactString>) -> Self {
        Self {
            kind: ActionKind::Assign {
                location: location.into(),
                value: Content::Expr(expr.into()),
            },
        }
    }

    /// Create a log action descriptor.
    pub fn log(label: Option<CompactString>, expr: Option<CompactString>) -> Self {
        Self {
            kind: ActionKind::Log { label, expr },
        }
    }

    /// Create a send action of the event `event` to `target`, both written
    /// as themselves.
    pub fn send_to(event: impl Into<CompactString>, target: impl Into<CompactString>) -> Self {
        Self {
            kind: ActionKind::Send {
                message: SendMessage::event(event),
                target: Some(ValueOrExpr::Value(target.into())),
                send_type: None,
                id: None,
                delay: None,
            },
        }
    }

    /// Create a cancel action of the send id `sendid`, written as itself.
    pub fn cancel(sendid: impl Into<CompactString>) -> Self {
        Self {
            kind: ActionKind::Cancel {
                sendid: ValueOrExpr::Value(sendid.into()),
            },
        }
    }

    /// Create a script action descriptor.
    pub fn script(content: impl Into<CompactString>) -> Self {
        Self {
            kind: ActionKind::Script {
                content: content.into(),
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::SendMessage;
    use crate::model::{Content, ValueOrExpr};

    #[test]
    fn event_name_reads_only_a_literal_event() {
        assert_eq!(SendMessage::event("done").event_name(), Some("done"));
        let computed = SendMessage::Event {
            event: ValueOrExpr::Expr("'step.' + n".into()),
            namelist: Vec::new(),
            params: Vec::new(),
        };
        assert_eq!(computed.event_name(), None);
        let content = SendMessage::Content(Content::Inline("done".into()));
        assert_eq!(content.event_name(), None);
    }
}
