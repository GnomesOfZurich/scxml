use super::padded_name;
use crate::Depth;
use crate::error::{Field, Limit, Result, ScxmlError};
use crate::model::action::{action_depth_past_bound, state_action_lists};
use crate::model::{
    Action, ActionKind, DoneData, InvokeData, Param, SendMessage, State, StateKind, Statechart,
    Visit,
};

/// Export a statechart as a JSON value.
///
/// A chart that passes the checks below is written whole. `parse_json` reads
/// the text of the value back equal to the chart when its states lie
/// within [`crate::DEFAULT_MAX_DEPTH`], and
/// [`parse_json_untrusted`](crate::parse::sanitize::parse_json_untrusted)
/// does with a `max_depth` that admits the chart's depth, up to
/// [`Depth::CEILING`], for a chart that passes its checks.
///
/// # Errors
///
/// The chart is checked before anything is written: its name, then in one
/// walk that keeps its own stack, state by state in document order, each
/// state's depth, then its initial actions, then the nesting of its
/// actions, then its names in document order:
///
/// - [`ScxmlError::DepthLimitExceeded`] for a state deeper than
///   [`Depth::CEILING`], the deepest any reader of the crate admits,
///   naming the first such state, with that limit;
/// - [`ScxmlError::InitialActionsWithoutTarget`] for a compound state with
///   initial actions and an empty initial list, a shape SCXML has no
///   document for: it writes initial actions only inside the transition of
///   `<initial>`, which needs a target;
/// - [`ScxmlError::LimitExceeded`] of [`Limit::ActionNesting`] for actions
///   nested past [`crate::MAX_ACTION_DEPTH`], which every reader of the
///   crate refuses, in any action list of a state;
/// - [`ScxmlError::UnsafeText`] with
///   [`TextFault::WhiteSpaceAtEnd`](crate::TextFault::WhiteSpaceAtEnd), the
///   name's [`Field`] and where it stands, for the chart's name, the name of
///   a param, a custom action's name or the name of one of its params that
///   begins or ends with XML white space (space, tab, line feed, carriage
///   return): every reader of the crate reads such a name without that
///   white space, as the XML writer's refusal of it says, so it would read
///   back as another chart. A name with white space inside is written as it
///   is;
/// - [`ScxmlError::Json`] when serde fails.
pub fn to_json(chart: &Statechart) -> Result<serde_json::Value> {
    check(chart)?;
    serde_json::to_value(chart).map_err(|e| ScxmlError::Json(e.to_string()))
}

/// Export a statechart as a pretty-printed JSON string.
///
/// It refuses what [`to_json`] refuses, by the same check, and what reads
/// its text back equal is what reads the text of `to_json`'s value back.
///
/// # Errors
///
/// The errors of [`to_json`].
pub fn to_json_string(chart: &Statechart) -> Result<String> {
    check(chart)?;
    serde_json::to_string_pretty(chart).map_err(|e| ScxmlError::Json(e.to_string()))
}

/// The chart's name when it begins or ends with XML white space, then the
/// first state deeper than the ceiling, with initial actions and no initial
/// target, whose actions nest past the bound, or with such a name, in
/// document order.
fn check(chart: &Statechart) -> Result<()> {
    if let Some(name) = &chart.name {
        padded_name(Field::ChartName, name, None, None)?;
    }
    for visit in chart.walk() {
        let Visit::Enter { state, depth, .. } = visit else {
            continue;
        };
        if depth > Depth::CEILING {
            return Err(ScxmlError::DepthLimitExceeded {
                state: state.id.to_string(),
                limit: Depth::CEILING,
            });
        }
        if state.kind == StateKind::Compound
            && state.initial.is_empty()
            && !state.initial_actions.is_empty()
        {
            return Err(ScxmlError::InitialActionsWithoutTarget(
                state.id.to_string(),
            ));
        }
        if let Some(actual) = action_depth_past_bound(state_action_lists(state)) {
            return Err(ScxmlError::LimitExceeded {
                what: Limit::ActionNesting,
                limit: crate::MAX_ACTION_DEPTH,
                actual,
            });
        }
        state_names(state)?;
    }
    Ok(())
}

/// The names of one state, in the order the XML writer checks them: in its
/// initial, entry and exit actions, the params of its done data, the params
/// and the `<finalize>` actions of each invocation, and the actions of each
/// transition.
fn state_names(state: &State) -> Result<()> {
    let own = Some(state.id.as_str());
    action_names(&state.initial_actions, own, None)?;
    action_names(&state.on_entry, own, None)?;
    action_names(&state.on_exit, own, None)?;
    if let DoneData::Params(list) = &state.donedata {
        param_names(list, own, None)?;
    }
    for invoke in &state.invokes {
        if let InvokeData::Params(list) = &invoke.data {
            param_names(list, own, None)?;
        }
        action_names(&invoke.finalize, own, None)?;
    }
    for (i, t) in state.transitions.iter().enumerate() {
        action_names(&t.actions, own, Some(i))?;
    }
    Ok(())
}

/// The names in a list of actions and in the actions nested in them, in
/// document order, on a stack of their own: the params of a send, and a
/// custom action's name and the names of its params.
fn action_names(actions: &[Action], state: Option<&str>, transition: Option<usize>) -> Result<()> {
    let mut stack: Vec<&Action> = actions.iter().rev().collect();
    while let Some(action) = stack.pop() {
        match &action.kind {
            ActionKind::Send {
                message: SendMessage::Event { params, .. },
                ..
            } => param_names(params, state, transition)?,
            ActionKind::Custom { name, params } => {
                padded_name(Field::CustomActionName, name, state, transition)?;
                for (key, _) in params {
                    padded_name(Field::CustomActionParamName, key, state, transition)?;
                }
            }
            ActionKind::If {
                actions,
                else_ifs,
                else_actions,
                ..
            } => {
                // Pushed last first, so that they are taken in document order.
                if let Some(list) = else_actions {
                    stack.extend(list.iter().rev());
                }
                for branch in else_ifs.iter().rev() {
                    stack.extend(branch.actions.iter().rev());
                }
                stack.extend(actions.iter().rev());
            }
            ActionKind::Foreach { actions, .. } => stack.extend(actions.iter().rev()),
            _ => {}
        }
    }
    Ok(())
}

/// The name of each param.
fn param_names(params: &[Param], state: Option<&str>, transition: Option<usize>) -> Result<()> {
    params
        .iter()
        .try_for_each(|param| padded_name(Field::ParamName, &param.name, state, transition))
}
