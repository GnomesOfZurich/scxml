//! The executable content a step cannot complete alone: the events that
//! content below an `<if>` or a `<foreach>` raises, which only the caller,
//! who answers the conditions and the items, can see.

use compact_str::CompactString;

use crate::MAX_ACTION_DEPTH;
use crate::model::{Action, ActionKind, SendMessage, ValueOrExpr};

/// The target of a send to the session's own internal queue.
const INTERNAL: &str = "#_internal";

/// The type of the SCXML Event I/O Processor, the type a send without one
/// has.
const SCXML_EVENT_PROCESSOR: &str = "http://www.w3.org/TR/scxml/#SCXMLEventProcessor";

/// The event a top-level action puts on the internal queue, which the
/// interpreter queues itself: the event of a `<raise>`, and that of a
/// `<send>` to `#_internal` whose event is written as a value, with no
/// delay and no type but the SCXML Event I/O Processor's. Any other send is
/// the caller's: one with a delay is scheduled, one with an expression for
/// its target, event or type is evaluated, and one to another target is
/// delivered, by the caller.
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
/// call must hand it to the caller rather than return it. An entry is
/// marked when it holds, at any depth below an `<if>` branch or a
/// `<foreach>`, a `<raise>` or a `<send>` whose target is the value
/// `#_internal`, or when it is itself such a send whose event is an
/// expression or whose message is content.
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
    static MARK_STEPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_mark_step() {
    MARK_STEPS.with(|v| v.set(v.get() + 1));
}

#[cfg(test)]
mod tests {
    use super::{MARK_STEPS, marking};
    use crate::model::{Action, ActionKind};

    /// An `<if>` around an `<if>`, `n` deep, the innermost holding a log.
    fn nested(n: usize) -> Action {
        let mut action = Action::log(Some("x".into()), None);
        for _ in 0..n {
            action = Action {
                kind: ActionKind::If {
                    cond: "c".into(),
                    actions: vec![action],
                    else_ifs: Vec::new(),
                    else_actions: None,
                },
            };
        }
        action
    }

    /// A `<foreach>` that holds `n` logs.
    fn wide(n: usize) -> Action {
        Action {
            kind: ActionKind::Foreach {
                array: "xs".into(),
                item: "x".into(),
                index: None,
                actions: (0..n)
                    .map(|_| Action::log(Some("x".into()), None))
                    .collect(),
            },
        }
    }

    /// The nodes the marking of the one action visits, and its answer.
    fn visits(action: Action) -> (u64, bool) {
        MARK_STEPS.with(|v| v.set(0));
        let marked = marking(&[action]);
        (MARK_STEPS.with(std::cell::Cell::get), marked[0])
    }

    #[test]
    fn marking_is_linear_in_the_action_nodes() {
        for (shape, small, large) in [
            ("nested", visits(nested(15)), visits(nested(30))),
            ("wide", visits(wide(1_000)), visits(wide(2_000))),
        ] {
            eprintln!("{shape}: {} visits at n, {} at 2n", small.0, large.0);
            assert!(!small.1 && !large.1, "{shape}: no raise, no mark");
            assert!(small.0 >= 16, "{shape}: {} visits", small.0);
            assert!(
                large.0 <= 2 * small.0 + 4,
                "{shape}: {} visits at 2n against {} at n",
                large.0,
                small.0
            );
        }
    }
}
