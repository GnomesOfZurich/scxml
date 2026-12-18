//! The executable content a generated step cannot complete alone, marked as
//! the interpreter marks it: the events that content below an `<if>` or a
//! `<foreach>` raises, which only the caller, who answers the conditions and
//! the items, can see; and the sends a step queues itself.

use compact_str::CompactString;

use crate::MAX_ACTION_DEPTH;
use crate::model::{Action, ActionKind, SendMessage, ValueOrExpr};

/// The target of a send to the session's own internal queue.
const INTERNAL: &str = "#_internal";

/// The type of the SCXML Event I/O Processor, the type a send without one
/// has.
const SCXML_EVENT_PROCESSOR: &str = "http://www.w3.org/TR/scxml/#SCXMLEventProcessor";

/// The event a top-level action puts on the internal queue, which the
/// generated engine queues itself: the event of a `<raise>`, and that of a
/// `<send>` to `#_internal` whose event is written as a value, with no delay
/// and no type but the SCXML Event I/O Processor's. Any other send is the
/// caller's.
pub(super) fn queued_event(action: &Action) -> Option<&CompactString> {
    match &action.kind {
        ActionKind::Raise { event } => Some(event),
        ActionKind::Send {
            message:
                SendMessage::Event {
                    event: ValueOrExpr::Value(event),
                    ..
                },
            target: Some(ValueOrExpr::Value(target)),
            send_type,
            delay: None,
            ..
        } if target == INTERNAL
            && match send_type {
                None => true,
                Some(ValueOrExpr::Value(t)) => t == SCXML_EVENT_PROCESSOR,
                Some(ValueOrExpr::Expr(_)) => false,
            } =>
        {
            Some(event)
        }
        _ => None,
    }
}

/// Whether `action` sends to the internal queue by the value of its target.
fn internal(action: &Action) -> bool {
    matches!(
        &action.kind,
        ActionKind::Send {
            target: Some(ValueOrExpr::Value(target)),
            ..
        } if target == INTERNAL
    )
}

/// Whether `action` is a `<send>` whose event is written as a value.
fn named_by_value(action: &Action) -> bool {
    matches!(
        &action.kind,
        ActionKind::Send {
            message: SendMessage::Event {
                event: ValueOrExpr::Value(_),
                ..
            },
            ..
        }
    )
}

/// The marking of a chart's action table: for each entry, whether a plain
/// call refuses it rather than return it. An entry is marked when it holds,
/// at any depth below an `<if>` branch or a `<foreach>`, a `<raise>` or a
/// `<send>` whose target is the value `#_internal`, or when it is itself
/// such a send whose event is an expression or whose message is content.
///
/// The marking over-approximates: a branch the caller would never take, a
/// `<foreach>` over no item, or a send the caller would not deliver to the
/// internal queue still marks its entry. Content nested deeper than
/// [`MAX_ACTION_DEPTH`], which no reader builds, marks its entry too. The
/// walk is linear in the action nodes of the table, on an explicit stack.
pub(super) fn marking(actions: &[Action]) -> Vec<bool> {
    let mut stack: Vec<(&Action, usize)> = Vec::new();
    actions
        .iter()
        .map(|action| {
            note_mark_step();
            if internal(action) && !named_by_value(action) {
                return true;
            }
            stack.clear();
            push_children(action, 1, &mut stack);
            while let Some((inner, depth)) = stack.pop() {
                note_mark_step();
                if depth > MAX_ACTION_DEPTH
                    || internal(inner)
                    || matches!(inner.kind, ActionKind::Raise { .. })
                {
                    return true;
                }
                push_children(inner, depth + 1, &mut stack);
            }
            false
        })
        .collect()
}

/// Put the actions `action` holds below it on `stack`, at `depth`.
fn push_children<'a>(action: &'a Action, depth: usize, stack: &mut Vec<(&'a Action, usize)>) {
    match &action.kind {
        ActionKind::If {
            actions,
            else_ifs,
            else_actions,
            ..
        } => {
            stack.extend(actions.iter().map(|a| (a, depth)));
            for branch in else_ifs {
                stack.extend(branch.actions.iter().map(|a| (a, depth)));
            }
            if let Some(list) = else_actions {
                stack.extend(list.iter().map(|a| (a, depth)));
            }
        }
        ActionKind::Foreach { actions, .. } => stack.extend(actions.iter().map(|a| (a, depth))),
        _ => {}
    }
}

/// Count the nodes the marking visits in unit tests; nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_mark_step() {}

#[cfg(test)]
thread_local! {
    /// Nodes the markings on this thread visited.
    pub(super) static MARK_STEPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_mark_step() {
    MARK_STEPS.with(|v| v.set(v.get() + 1));
}
