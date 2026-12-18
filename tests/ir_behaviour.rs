//! The behaviour of the executable IR that resolve builds from SCXML documents.

use scxml::{
    Depth, Domain, ResolveLimits, ResolvedChart, ScxmlError, State, StateId, Statechart, parse_xml,
    resolve_with,
};

/// Where a row's chart comes from.
enum Source {
    /// The body of an `<scxml>` document and its `initial` attribute.
    Xml(&'static str, &'static str),
    /// A chart built in code, for what the XML reader refuses before
    /// `resolve` sees it.
    Model(fn() -> Statechart),
}

/// The domain a row expects, by the names of its states.
enum Dom {
    Root,
    State(&'static str),
    ThroughHistory(Option<&'static str>),
}

/// What a row expects.
enum Expect {
    /// The transition `state` takes on `event` (its own or inherited) has
    /// this domain, these entry ids and these history ids, by name.
    Sets {
        state: &'static str,
        event: &'static str,
        domain: Dom,
        entry: &'static [&'static str],
        history: &'static [&'static str],
    },
    /// `resolve_with` refuses the chart so.
    Refused(fn() -> ScxmlError),
}

/// One row of the table.
struct Row {
    what: &'static str,
    source: Source,
    limits: ResolveLimits,
    expect: Expect,
}

fn xml(body: &str, initial: &str) -> String {
    format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="{initial}">{body}</scxml>"#
    )
}

fn at(c: &ResolvedChart, id: &str) -> StateId {
    let index = c
        .states
        .iter()
        .position(|s| s.id == id)
        .unwrap_or_else(|| panic!("no state {id}"));
    StateId::new(u32::try_from(index).expect("a small chart"))
}

fn names(c: &ResolvedChart, v: impl IntoIterator<Item = StateId>) -> Vec<&str> {
    v.into_iter()
        .map(|s| c.states[s.index()].id.as_str())
        .collect()
}

/// Two top-level states of one id.
fn repeated_ids() -> Statechart {
    Statechart::new("a", vec![State::atomic("a"), State::atomic("a")])
}

fn rows() -> Vec<Row> {
    let defaults = ResolveLimits::default;
    vec![
        Row {
            what: "an internal transition whose source is a parallel state",
            source: Source::Xml(
                r#"<state id="top" initial="par">
                     <parallel id="par">
                       <transition event="t" type="internal" target="r1b"/>
                       <state id="r1" initial="r1a"><state id="r1a"/><state id="r1b"/></state>
                       <state id="r2"/>
                     </parallel>
                   </state>"#,
                "top",
            ),
            limits: defaults(),
            expect: Expect::Sets {
                state: "r1a",
                event: "t",
                domain: Dom::State("top"),
                entry: &["par", "r1", "r1b", "r2"],
                history: &[],
            },
        },
        Row {
            what: "an internal transition whose source is atomic",
            source: Source::Xml(
                r#"<state id="top" initial="a">
                     <state id="a"><transition event="t" type="internal" target="b"/></state>
                     <state id="b"/>
                   </state>"#,
                "top",
            ),
            limits: defaults(),
            expect: Expect::Sets {
                state: "a",
                event: "t",
                domain: Dom::State("top"),
                entry: &["b"],
                history: &[],
            },
        },
        Row {
            what: "a transition from a child to its compound ancestor",
            source: Source::Xml(
                r#"<state id="top" initial="p">
                     <state id="p" initial="c">
                       <state id="c"><transition event="t" target="p"/></state>
                       <state id="d"/>
                     </state>
                   </state>"#,
                "top",
            ),
            limits: defaults(),
            expect: Expect::Sets {
                state: "c",
                event: "t",
                domain: Dom::State("top"),
                entry: &["p", "c"],
                history: &[],
            },
        },
        Row {
            what: "a self-transition of a compound state",
            source: Source::Xml(
                r#"<state id="top" initial="p">
                     <state id="p" initial="c">
                       <transition event="t" target="p"/>
                       <state id="c"/><state id="d"/>
                     </state>
                   </state>"#,
                "top",
            ),
            limits: defaults(),
            expect: Expect::Sets {
                state: "d",
                event: "t",
                domain: Dom::State("top"),
                entry: &["p", "c"],
                history: &[],
            },
        },
        Row {
            what: "a self-transition of a top-level compound state",
            source: Source::Xml(
                r#"<state id="p" initial="c">
                     <transition event="t" target="p"/>
                     <state id="c"/><state id="d"/>
                   </state>"#,
                "p",
            ),
            limits: defaults(),
            expect: Expect::Sets {
                state: "d",
                event: "t",
                domain: Dom::Root,
                entry: &["p", "c"],
                history: &[],
            },
        },
        Row {
            what: "an internal transition of a compound state to its own child",
            source: Source::Xml(
                r#"<state id="p" initial="c">
                     <transition event="t" type="internal" target="d"/>
                     <state id="c"/><state id="d"/>
                   </state>"#,
                "p",
            ),
            limits: defaults(),
            expect: Expect::Sets {
                state: "c",
                event: "t",
                domain: Dom::State("p"),
                entry: &["d"],
                history: &[],
            },
        },
        Row {
            what: "targets of which one is a descendant of another",
            source: Source::Xml(
                r#"<state id="top" initial="a">
                     <state id="a"><transition event="t" target="p p2"/></state>
                     <state id="p" initial="p1"><state id="p1"/><state id="p2"/></state>
                   </state>"#,
                "top",
            ),
            limits: defaults(),
            expect: Expect::Refused(|| ScxmlError::IllegalTargetSet {
                state: "a".into(),
                transition: 0,
                first: "p".into(),
                second: "p2".into(),
            }),
        },
        Row {
            what: "two targets in one region",
            source: Source::Xml(
                r#"<state id="top" initial="a">
                     <state id="a"><transition event="t" target="b c"/></state>
                     <state id="b"/><state id="c"/>
                   </state>"#,
                "top",
            ),
            limits: defaults(),
            expect: Expect::Refused(|| ScxmlError::IllegalTargetSet {
                state: "a".into(),
                transition: 0,
                first: "b".into(),
                second: "c".into(),
            }),
        },
        Row {
            what: "a deep history target beside a target in a region of the same parallel state, \
                   which a record through the region's other state cannot stand beside",
            source: Source::Xml(
                r#"<state id="s"><transition event="t" target="h r2b"/></state>
                   <parallel id="par">
                     <history id="h" type="deep"/>
                     <state id="r1" initial="r1a"><state id="r1a"/></state>
                     <state id="r2" initial="r2a"><state id="r2a"/><state id="r2b"/></state>
                   </parallel>"#,
                "s",
            ),
            limits: defaults(),
            expect: Expect::Refused(|| ScxmlError::IllegalTargetSet {
                state: "s".into(),
                transition: 0,
                first: "h".into(),
                second: "r2b".into(),
            }),
        },
        Row {
            what: "a deep history in a region of a parallel state, targeted from outside",
            source: Source::Xml(
                r#"<state id="s"><transition event="t" target="h"/></state>
                   <parallel id="par">
                     <state id="r1" initial="r1a"><history id="h" type="deep"/><state id="r1a"/></state>
                     <state id="r2" initial="r2a"><state id="r2a"/></state>
                   </parallel>"#,
                "s",
            ),
            limits: defaults(),
            expect: Expect::Sets {
                state: "s",
                event: "t",
                domain: Dom::Root,
                entry: &["par", "r1", "h", "r2", "r2a"],
                history: &["h"],
            },
        },
        Row {
            what: "a transition from inside a compound state into its history",
            source: Source::Xml(
                r#"<state id="p" initial="a">
                     <history id="h"/>
                     <state id="a"><transition event="t" target="h"/></state>
                   </state>"#,
                "p",
            ),
            limits: defaults(),
            expect: Expect::Sets {
                state: "a",
                event: "t",
                domain: Dom::ThroughHistory(Some("p")),
                entry: &["h"],
                history: &["h"],
            },
        },
        Row {
            what: "a state past the depth limit",
            source: Source::Xml(
                r#"<state id="a" initial="b"><state id="b" initial="c"><state id="c"/></state></state>"#,
                "a",
            ),
            limits: ResolveLimits::default().with_max_depth(Depth::new(1).expect("a depth")),
            expect: Expect::Refused(|| ScxmlError::DepthLimitExceeded {
                state: "c".into(),
                limit: 1,
            }),
        },
        Row {
            what: "two states of one id",
            source: Source::Model(repeated_ids),
            limits: defaults(),
            expect: Expect::Refused(|| ScxmlError::DuplicateStateId {
                id: "a".into(),
                index: 1,
            }),
        },
    ]
}

#[test]
fn every_row_of_the_behaviour_table_holds() {
    let rows = rows();
    assert_eq!(rows.len(), 13, "population: the rows");
    for row in rows {
        let what = row.what;
        let chart = match row.source {
            Source::Xml(body, initial) => {
                parse_xml(&xml(body, initial)).unwrap_or_else(|e| panic!("{what}: {e}"))
            }
            Source::Model(build) => build(),
        };
        let resolved = resolve_with(&chart, &row.limits);
        match row.expect {
            Expect::Refused(refusal) => {
                assert_eq!(resolved.map(drop), Err(refusal()), "{what}");
            }
            Expect::Sets {
                state,
                event,
                domain,
                entry,
                history,
            } => {
                let c = resolved.unwrap_or_else(|e| panic!("{what}: {e}"));
                let t = c
                    .effective_transitions(at(&c, state))
                    .map(|t| &c.transitions[t.index()])
                    .find(|t| t.descriptors.iter().any(|d| d.name() == Some(event)))
                    .unwrap_or_else(|| panic!("{what}: no row {event} in {state}"));
                let expected = match domain {
                    Dom::Root => Domain::Root,
                    Dom::State(s) => Domain::State(at(&c, s)),
                    Dom::ThroughHistory(upper) => Domain::ThroughHistory {
                        upper: upper.map(|s| at(&c, s)),
                    },
                };
                assert_eq!(t.exit_entry.domain, expected, "{what}: the domain");
                assert_eq!(
                    names(&c, t.exit_entry.entry.iter().copied()),
                    entry,
                    "{what}: the entry"
                );
                assert_eq!(
                    names(&c, t.exit_entry.history.iter().map(|h| h.state)),
                    history,
                    "{what}: the history"
                );
                for h in &t.exit_entry.history {
                    let kind = c.states[h.state.index()].kind;
                    assert_eq!(kind, scxml::StateKind::History(h.kind), "{what}");
                }
                assert_eq!(c.check(), Ok(()), "{what}: the check");
            }
        }
    }
}
