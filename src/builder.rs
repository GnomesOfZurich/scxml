//! Ergonomic builder for constructing [`Statechart`]s programmatically.
//!
//! Every state kind can be built at every level, and a compound or parallel
//! state carries its own transitions and actions beside its children:
//!
//! ```rust
//! use scxml::builder::StatechartBuilder;
//! use scxml::model::Action;
//!
//! let chart = StatechartBuilder::new("review")
//!     .name("npa-approval")
//!     .compound("review", "draft", |c| {
//!         c.state("draft", |s| {
//!             s.on_event("submit", "checking").set_guard("has_documents");
//!         });
//!         c.state("checking", |s| {
//!             s.on_event("approve", "approved").set_guard("approval.committee");
//!         });
//!         // A transition of the compound state itself, from any child.
//!         c.on_event("withdraw", "withdrawn")
//!             .add_action(Action::raise("withdrawn"));
//!     })
//!     .final_state("approved")
//!     .final_state("withdrawn")
//!     .build();
//!
//! assert_eq!(chart.states.len(), 3);
//! assert_eq!(chart.states[0].transitions.len(), 1);
//! ```

use compact_str::CompactString;

use crate::model::{Action, DataItem, DataModel, HistoryKind, State, Statechart, Transition};

/// Builder for constructing a [`Statechart`].
pub struct StatechartBuilder {
    initial: Vec<CompactString>,
    name: Option<CompactString>,
    states: Vec<State>,
    datamodel: DataModel,
}

/// Builder for adding transitions and actions to a state.
pub struct StateBuilder {
    state: State,
}

impl StatechartBuilder {
    /// Start building a statechart with the given initial state id.
    pub fn new(initial: impl Into<CompactString>) -> Self {
        Self {
            initial: vec![initial.into()],
            name: None,
            states: Vec::new(),
            datamodel: DataModel::default(),
        }
    }

    /// Set the ids the chart enters first, in order, in place of the one
    /// given to [`new`](Self::new); an empty list means the default entry,
    /// the first top-level state in document order.
    pub fn initial<I, S>(mut self, ids: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<CompactString>,
    {
        self.initial = ids.into_iter().map(Into::into).collect();
        self
    }

    /// Set the statechart name.
    pub fn name(mut self, name: impl Into<CompactString>) -> Self {
        self.name = Some(name.into());
        self
    }

    /// Add an atomic state with transitions configured via the closure.
    pub fn state(
        mut self,
        id: impl Into<CompactString>,
        f: impl FnOnce(&mut StateBuilder),
    ) -> Self {
        self.states.push(leaf(State::atomic(id), f));
        self
    }

    /// Add a final (terminal) state.
    pub fn final_state(mut self, id: impl Into<CompactString>) -> Self {
        self.states.push(State::final_state(id));
        self
    }

    /// Add a final state with entry and exit actions configured via the
    /// closure.
    pub fn final_state_with(
        mut self,
        id: impl Into<CompactString>,
        f: impl FnOnce(&mut StateBuilder),
    ) -> Self {
        self.states.push(leaf(State::final_state(id), f));
        self
    }

    /// Add a compound state whose initial list holds `initial_child`, with
    /// its children, transitions and actions configured via the closure.
    pub fn compound(
        mut self,
        id: impl Into<CompactString>,
        initial_child: impl Into<CompactString>,
        f: impl FnOnce(&mut CompoundBuilder),
    ) -> Self {
        let state = State::compound(id, initial_child, Vec::new());
        self.states.push(composite(state, f));
        self
    }

    /// Add a parallel state with its regions, transitions and actions
    /// configured via the closure.
    pub fn parallel(
        mut self,
        id: impl Into<CompactString>,
        f: impl FnOnce(&mut CompoundBuilder),
    ) -> Self {
        self.states
            .push(composite(State::parallel(id, Vec::new()), f));
        self
    }

    /// Add a data item declaration.
    pub fn data(mut self, id: impl Into<CompactString>) -> Self {
        self.datamodel.items.push(DataItem::new(id));
        self
    }

    /// Build the statechart. It never fails and never panics; the chart is
    /// not checked (`try_build`, with the `validate` feature, checks it).
    pub fn build(self) -> Statechart {
        let mut chart = Statechart::new("", self.states).with_initial(self.initial);
        chart.name = self.name;
        chart.datamodel = self.datamodel;
        chart
    }

    /// Build the statechart and check it with [`crate::validate()`], returning
    /// the first error it gives. For a chart deeper than
    /// [`DEFAULT_MAX_DEPTH`](crate::DEFAULT_MAX_DEPTH), call
    /// [`build`](Self::build) and then [`crate::validate_with`].
    #[cfg(feature = "validate")]
    pub fn try_build(self) -> crate::Result<Statechart> {
        let chart = self.build();
        crate::validate(&chart)?;
        Ok(chart)
    }
}

/// A state of any kind with what `f` configures on it.
fn leaf(state: State, f: impl FnOnce(&mut StateBuilder)) -> State {
    let mut builder = StateBuilder { state };
    f(&mut builder);
    builder.state
}

/// A compound or parallel state with what `f` configures on it.
fn composite(state: State, f: impl FnOnce(&mut CompoundBuilder)) -> State {
    let mut builder = CompoundBuilder {
        inner: StateBuilder { state },
    };
    f(&mut builder);
    builder.inner.state
}

/// Builder for a compound or parallel state: its child states, of every
/// kind, and its own transitions, actions and initial.
///
/// The transitions and actions it adds belong to the compound or parallel
/// state itself, beside its children, as `on_event`, `always`, `on_entry`
/// and `on_exit` of [`StateBuilder`] do for a leaf. A transition stands after
/// the children added before it ([`Transition::children_before`]). That place
/// orders its content among a microstep's transitions.
pub struct CompoundBuilder {
    inner: StateBuilder,
}

impl CompoundBuilder {
    /// Add an atomic child state.
    pub fn state(&mut self, id: impl Into<CompactString>, f: impl FnOnce(&mut StateBuilder)) {
        self.inner.state.children.push(leaf(State::atomic(id), f));
    }

    /// Add a final child state.
    pub fn final_state(&mut self, id: impl Into<CompactString>) {
        self.inner.state.children.push(State::final_state(id));
    }

    /// Add a final child state with entry and exit actions configured via
    /// the closure.
    pub fn final_state_with(
        &mut self,
        id: impl Into<CompactString>,
        f: impl FnOnce(&mut StateBuilder),
    ) {
        let state = leaf(State::final_state(id), f);
        self.inner.state.children.push(state);
    }

    /// Add a nested compound child state.
    pub fn compound(
        &mut self,
        id: impl Into<CompactString>,
        initial_child: impl Into<CompactString>,
        f: impl FnOnce(&mut CompoundBuilder),
    ) {
        let state = State::compound(id, initial_child, Vec::new());
        self.inner.state.children.push(composite(state, f));
    }

    /// Add a nested parallel child state.
    pub fn parallel(&mut self, id: impl Into<CompactString>, f: impl FnOnce(&mut CompoundBuilder)) {
        let state = composite(State::parallel(id, Vec::new()), f);
        self.inner.state.children.push(state);
    }

    /// Add a history child state. Its default transition, if any, is the
    /// eventless transition the closure adds with [`StateBuilder::always`]
    /// or [`StateBuilder::always_to`].
    pub fn history(
        &mut self,
        id: impl Into<CompactString>,
        kind: HistoryKind,
        f: impl FnOnce(&mut StateBuilder),
    ) {
        let state = leaf(State::history(id, kind), f);
        self.inner.state.children.push(state);
    }

    /// Set the ids this state enters by default, in order, in place of its
    /// initial list; an empty list declares none.
    pub fn initial<I, S>(&mut self, ids: I) -> &mut Self
    where
        I: IntoIterator<Item = S>,
        S: Into<CompactString>,
    {
        self.inner.state.initial = ids.into_iter().map(Into::into).collect();
        self
    }

    /// Add an action to the initial content: the actions of the state's
    /// `<initial>` transition, run after its entry actions and before its
    /// children are entered by default.
    pub fn initial_action(&mut self, action: Action) -> &mut Self {
        self.inner.state.initial_actions.push(action);
        self
    }

    /// Add a transition of this state triggered by an event to a target
    /// state, as [`StateBuilder::on_event`] does.
    pub fn on_event(
        &mut self,
        event: impl Into<CompactString>,
        target: impl Into<CompactString>,
    ) -> &mut Transition {
        self.inner.on_event(event, target)
    }

    /// Add a transition of this state triggered by an event to every
    /// target of `targets`, as [`StateBuilder::on_event_to`] does.
    pub fn on_event_to<I, S>(
        &mut self,
        event: impl Into<CompactString>,
        targets: I,
    ) -> &mut Transition
    where
        I: IntoIterator<Item = S>,
        S: Into<CompactString>,
    {
        self.inner.on_event_to(event, targets)
    }

    /// Add an eventless transition of this state to a target state.
    pub fn always(&mut self, target: impl Into<CompactString>) -> &mut Transition {
        self.inner.always(target)
    }

    /// Add an eventless transition of this state to every target of
    /// `targets`.
    pub fn always_to<I, S>(&mut self, targets: I) -> &mut Transition
    where
        I: IntoIterator<Item = S>,
        S: Into<CompactString>,
    {
        self.inner.always_to(targets)
    }

    /// Add an entry action of this state.
    pub fn on_entry(&mut self, action: Action) -> &mut Self {
        self.inner.on_entry(action);
        self
    }

    /// Add an exit action of this state.
    pub fn on_exit(&mut self, action: Action) -> &mut Self {
        self.inner.on_exit(action);
        self
    }
}

impl StateBuilder {
    /// Add a transition triggered by an event to a target state.
    ///
    /// Returns the new transition, on which `set_guard`, `set_delay`,
    /// `set_quorum`, `set_internal` and `add_action` set a guard, a delay, a
    /// quorum, the internal type and an action. The `with_*` methods of
    /// [`Transition`] take the transition by value and do not apply here.
    ///
    /// ```rust
    /// use scxml::builder::StatechartBuilder;
    ///
    /// let chart = StatechartBuilder::new("draft")
    ///     .state("draft", |s| {
    ///         s.on_event("submit", "review").set_guard("ok");
    ///     })
    ///     .final_state("review")
    ///     .build();
    /// assert_eq!(chart.states[0].transitions[0].guard.as_deref(), Some("ok"));
    /// ```
    pub fn on_event(
        &mut self,
        event: impl Into<CompactString>,
        target: impl Into<CompactString>,
    ) -> &mut Transition {
        self.push(Transition::new(event, target))
    }

    /// Add a transition triggered by an event to every target of
    /// `targets`, in order: none for a transition without a target, which
    /// runs its actions and changes no state, several to enter states in
    /// different regions together. Returns the new transition, like
    /// [`StateBuilder::on_event`].
    pub fn on_event_to<I, S>(
        &mut self,
        event: impl Into<CompactString>,
        targets: I,
    ) -> &mut Transition
    where
        I: IntoIterator<Item = S>,
        S: Into<CompactString>,
    {
        let mut t = Transition::new(event, "");
        t.targets = targets.into_iter().map(Into::into).collect();
        self.push(t)
    }

    /// Add an eventless transition to a target state. Returns the new
    /// transition, like [`StateBuilder::on_event`].
    pub fn always(&mut self, target: impl Into<CompactString>) -> &mut Transition {
        self.push(Transition::eventless(target))
    }

    /// Add an eventless transition to every target of `targets`, as
    /// [`StateBuilder::on_event_to`] does for an event.
    pub fn always_to<I, S>(&mut self, targets: I) -> &mut Transition
    where
        I: IntoIterator<Item = S>,
        S: Into<CompactString>,
    {
        let mut t = Transition::eventless("");
        t.targets = targets.into_iter().map(Into::into).collect();
        self.push(t)
    }

    /// Add an entry action.
    pub fn on_entry(&mut self, action: Action) -> &mut Self {
        self.state.on_entry.push(action);
        self
    }

    /// Add an exit action.
    pub fn on_exit(&mut self, action: Action) -> &mut Self {
        self.state.on_exit.push(action);
        self
    }

    /// Push a transition, placed after the children added so far, and
    /// return it.
    fn push(&mut self, mut transition: Transition) -> &mut Transition {
        transition.children_before = u32::try_from(self.state.children.len()).unwrap_or(u32::MAX);
        let index = self.state.transitions.len();
        self.state.transitions.push(transition);
        &mut self.state.transitions[index]
    }
}

#[cfg(all(test, feature = "validate"))]
mod tests {
    use super::*;
    use crate::model::StateKind;
    use crate::validate;

    #[test]
    fn builder_simple_workflow() {
        let chart = StatechartBuilder::new("draft")
            .name("test")
            .state("draft", |s| {
                s.on_event("submit", "review").set_guard("has_documents");
            })
            .state("review", |s| {
                s.on_event("approve", "done");
                s.on_event("reject", "draft");
            })
            .final_state("done")
            .build();

        validate(&chart).unwrap();
        assert_eq!(chart.name.as_deref(), Some("test"));
        assert_eq!(chart.states.len(), 3);
        assert_eq!(chart.states[0].transitions.len(), 1);
        assert_eq!(
            chart.states[0].transitions[0].guard.as_deref(),
            Some("has_documents")
        );
    }

    #[test]
    fn builder_with_compound() {
        let chart = StatechartBuilder::new("main")
            .compound("main", "a", |c| {
                c.state("a", |s| {
                    s.on_event("next", "b");
                });
                c.state("b", |s| {
                    s.on_event("done", "end");
                });
                c.final_state("end");
            })
            .build();

        validate(&chart).unwrap();
        assert_eq!(chart.states[0].kind, StateKind::Compound);
        assert_eq!(chart.states[0].children.len(), 3);
    }

    #[test]
    fn a_final_state_takes_its_actions_at_the_top_and_as_a_child() {
        let chart = StatechartBuilder::new("main")
            .compound("main", "a", |c| {
                c.state("a", |s| {
                    s.on_event("next", "end");
                });
                c.final_state_with("end", |s| {
                    s.on_entry(Action::raise("entered"));
                    s.on_exit(Action::raise("left"));
                });
                c.on_event("stop", "over");
            })
            .final_state_with("over", |s| {
                s.on_entry(Action::raise("over"));
            })
            .build();

        let mut end = State::final_state("end");
        end.on_entry = vec![Action::raise("entered")];
        end.on_exit = vec![Action::raise("left")];
        let mut over = State::final_state("over");
        over.on_entry = vec![Action::raise("over")];
        assert_eq!(chart.states[0].children.len(), 2);
        assert_eq!(chart.states[0].children[1], end);
        assert_eq!(chart.states[1], over);
        validate(&chart).unwrap();
    }

    #[test]
    fn builder_with_delay_and_quorum() {
        let chart = StatechartBuilder::new("pending")
            .state("pending", |s| {
                s.on_event("approve", "done")
                    .set_guard("approval.committee")
                    .set_quorum(3);
                s.on_event("timeout", "expired").set_delay("PT48H");
            })
            .final_state("done")
            .final_state("expired")
            .build();

        validate(&chart).unwrap();
        assert_eq!(chart.states[0].transitions[0].quorum, Some(3));
        assert_eq!(
            chart.states[0].transitions[1].delay.as_deref(),
            Some("PT48H")
        );
    }

    /// The chart of an example file, read with `parse_xml`.
    #[cfg(feature = "xml")]
    fn example(name: &str) -> Statechart {
        let path = format!("{}/examples/{name}.scxml", env!("CARGO_MANIFEST_DIR"));
        let text = std::fs::read_to_string(&path).expect("the example is readable");
        crate::parse_xml(&text).expect("the example parses")
    }

    #[test]
    #[cfg(feature = "xml")]
    fn the_builder_builds_the_history_example() {
        let chart = StatechartBuilder::new("working")
            .name("case-handling")
            .compound("working", "triage", |c| {
                c.history("recent", HistoryKind::Shallow, |h| {
                    h.always("triage");
                });
                c.history("exact", HistoryKind::Deep, |h| {
                    h.always("triage");
                });
                c.state("triage", |s| {
                    s.on_event("assign", "investigation");
                });
                c.compound("investigation", "gathering", |c| {
                    c.state("gathering", |s| {
                        s.on_event("evidence_complete", "analysis");
                    });
                    c.state("analysis", |s| {
                        s.on_event("conclude", "resolved");
                    });
                });
                c.state("resolved", |s| {
                    s.on_event("archive", "closed");
                });
                c.on_event("interrupt", "paused");
            })
            .state("paused", |s| {
                s.on_event("resume_shallow", "recent");
                s.on_event("resume_deep", "exact");
                s.on_event("close", "closed");
            })
            .final_state("closed")
            .build();
        assert_eq!(chart, example("history_modes"));
    }

    #[test]
    #[cfg(feature = "xml")]
    fn the_builder_builds_the_parallel_example() {
        let region = |c: &mut CompoundBuilder, name: &str, events: [(&str, &str); 4]| {
            let pending = format!("{name}_pending");
            let review = format!("{name}_{}", events[1].1);
            let passed = format!("{name}_passed");
            let blocked = format!("{name}_blocked");
            c.state(pending.as_str(), |s| {
                s.on_event(events[0].0, passed.as_str());
                s.on_event(events[1].0, review.as_str());
            });
            c.state(review.as_str(), |s| {
                s.on_event(events[2].0, passed.as_str());
                s.on_event(events[3].0, blocked.as_str());
            });
            c.final_state(passed.as_str());
            c.final_state(blocked.as_str());
        };
        let chart = StatechartBuilder::new("screening")
            .name("payment-release-screening")
            .parallel("screening", |p| {
                p.compound("sanctions_screening", "sanctions_pending", |c| {
                    region(
                        c,
                        "sanctions",
                        [
                            ("sanctions_clear", ""),
                            ("sanctions_hit", "escalated"),
                            ("false_positive", ""),
                            ("confirm_match", ""),
                        ],
                    );
                });
                p.compound("fraud_screening", "fraud_pending", |c| {
                    region(
                        c,
                        "fraud",
                        [
                            ("risk_low", ""),
                            ("risk_high", "manual_review"),
                            ("analyst_clear", ""),
                            ("analyst_block", ""),
                        ],
                    );
                });
                p.on_event("checks_complete", "ready_to_release")
                    .set_guard("ops.all_clear");
                p.on_event("check_failed", "blocked");
                p.on_event("timeout", "blocked").set_delay("PT30M");
            })
            .state("ready_to_release", |s| {
                s.on_event("release", "released");
            })
            .final_state("released")
            .final_state("blocked")
            .build();
        assert_eq!(chart, example("parallel_checks"));
    }

    #[test]
    fn the_builder_builds_every_transition_shape() {
        let chart = StatechartBuilder::new("p")
            .initial(["a", "b"])
            .parallel("p", |p| {
                p.compound("r1", "a", |c| {
                    c.state("a", |s| {
                        // A transition without a target, and one with two.
                        s.on_event_to("tick", Vec::<&str>::new())
                            .add_action(Action::raise("ticked"));
                        s.on_event_to("split", ["a", "b"]);
                    });
                });
                p.compound("r2", "b", |c| {
                    c.initial(["b"]).initial_action(Action::raise("began"));
                    c.state("b", |_| {});
                    c.parallel("inner", |q| {
                        q.state("x", |_| {});
                        q.final_state("y");
                    });
                    // An internal transition with an action, set through the
                    // mutable setters.
                    c.on_event("go", "inner")
                        .set_internal()
                        .add_action(Action::raise("went"));
                    c.on_entry(Action::raise("in"));
                });
            })
            .build();
        assert_eq!(chart.initial, ["a", "b"]);
        let p = &chart.states[0];
        assert_eq!(p.kind, StateKind::Parallel);
        let a = &p.children[0].children[0];
        assert!(a.transitions[0].targets.is_empty());
        assert_eq!(a.transitions[0].actions, [Action::raise("ticked")]);
        assert_eq!(a.transitions[1].targets, ["a", "b"]);
        let r2 = &p.children[1];
        assert_eq!(r2.initial, ["b"]);
        assert_eq!(r2.initial_actions, [Action::raise("began")]);
        assert_eq!(r2.on_entry, [Action::raise("in")]);
        assert_eq!(r2.children[1].kind, StateKind::Parallel);
        let go = &r2.transitions[0];
        assert_eq!(go.transition_type, crate::model::TransitionType::Internal);
        assert_eq!(go.actions, [Action::raise("went")]);
    }

    #[test]
    fn try_build_refuses_an_unknown_target() {
        let refused = StatechartBuilder::new("a")
            .state("a", |s| {
                s.on_event("go", "nowhere");
            })
            .try_build();
        assert_eq!(
            refused,
            Err(crate::ScxmlError::UnknownTarget {
                state: "a".into(),
                transition: 0,
                target: "nowhere".into(),
            })
        );
        let built = StatechartBuilder::new("a")
            .state("a", |s| {
                s.on_event("go", "b");
            })
            .final_state("b")
            .try_build();
        assert!(built.is_ok(), "{built:?}");
    }
}
