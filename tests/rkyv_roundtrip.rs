#![cfg(feature = "rkyv")]

// Public, so that the items of the shared module this file does not use are
// not dead code here: the chart of every form.
#[path = "common/examples.rs"]
pub mod examples;

use rkyv::util::AlignedVec;
use scxml::model::{State, Statechart, Transition};

fn npa_chart() -> Statechart {
    Statechart::new(
        "draft",
        vec![
            {
                let mut s = State::atomic("draft");
                s.transitions
                    .push(Transition::new("submit", "review").with_guard("has_documents"));
                s
            },
            {
                let mut s = State::atomic("review");
                s.transitions
                    .push(Transition::new("approve", "done").with_guard("approval.committee"));
                s.transitions.push(Transition::new("reject", "draft"));
                s
            },
            State::final_state("done"),
        ],
    )
    .with_name("npa")
}

#[test]
fn rkyv_serialize_deserialize_roundtrip() {
    let chart = npa_chart();

    // Serialize to bytes.
    let bytes =
        rkyv::api::high::to_bytes_in::<_, rkyv::rancor::Error>(&chart, AlignedVec::<16>::new())
            .unwrap();

    // Access zero-copy archived form.
    let archived = rkyv::api::high::access::<
        scxml::model::statechart::ArchivedStatechart,
        rkyv::rancor::Error,
    >(&bytes)
    .unwrap();

    // Verify archived fields match.
    let initial: Vec<&str> = archived.initial.iter().map(|i| i.as_str()).collect();
    assert_eq!(initial, ["draft"]);
    assert_eq!(archived.name.as_ref().unwrap().as_str(), "npa");
    assert_eq!(archived.states.len(), 3);
    assert_eq!(archived.states[0].id.as_str(), "draft");
    assert_eq!(archived.states[0].transitions.len(), 1);
    assert_eq!(archived.states[1].transitions.len(), 2);
}

#[test]
fn rkyv_deserialized_chart_is_usable() {
    let chart = npa_chart();
    let bytes =
        rkyv::api::high::to_bytes_in::<_, rkyv::rancor::Error>(&chart, AlignedVec::<16>::new())
            .unwrap();

    // Deserialize back to owned Statechart.
    let deserialized: Statechart =
        rkyv::from_bytes::<Statechart, rkyv::rancor::Error>(&bytes).unwrap();

    // Validate the deserialized chart.
    scxml::validate(&deserialized).unwrap();

    assert_eq!(deserialized.initial, ["draft"]);
    assert_eq!(deserialized.states.len(), 3);
    assert_eq!(
        deserialized.states[0].transitions[0].guard.as_deref(),
        Some("has_documents")
    );
}

#[test]
fn rkyv_with_nested_states() {
    let chart = Statechart::new(
        "main",
        vec![State::compound(
            "main",
            "child_a",
            vec![
                {
                    let mut s = State::atomic("child_a");
                    s.transitions.push(Transition::new("next", "child_b"));
                    s
                },
                {
                    let mut s = State::atomic("child_b");
                    s.transitions.push(Transition::new("done", "end"));
                    s
                },
                State::final_state("end"),
            ],
        )],
    );

    let bytes =
        rkyv::api::high::to_bytes_in::<_, rkyv::rancor::Error>(&chart, AlignedVec::<16>::new())
            .unwrap();
    let archived = rkyv::api::high::access::<
        scxml::model::statechart::ArchivedStatechart,
        rkyv::rancor::Error,
    >(&bytes)
    .unwrap();

    assert_eq!(archived.states[0].children.len(), 3);
    assert_eq!(archived.states[0].children[0].id.as_str(), "child_a");
}

#[test]
fn rkyv_resolved_chart_roundtrip() {
    use scxml::resolve::{ArchivedResolvedChart, resolve};

    let chart = Statechart::new(
        "idle",
        vec![{
            let mut parent = State::compound(
                "parent",
                "idle",
                vec![
                    {
                        let mut s = State::atomic("idle");
                        s.transitions.push(Transition::new("start", "running"));
                        s
                    },
                    {
                        let mut s = State::atomic("running");
                        s.transitions.push(Transition::new("stop", "idle"));
                        s
                    },
                ],
            );
            parent.transitions.push(Transition::new("reset", "idle"));
            parent
        }],
    );

    let resolved = resolve(&chart).expect("the chart resolves");

    // Zero-copy access path.
    let bytes =
        rkyv::api::high::to_bytes_in::<_, rkyv::rancor::Error>(&resolved, AlignedVec::<16>::new())
            .unwrap();
    let archived =
        rkyv::api::high::access::<ArchivedResolvedChart, rkyv::rancor::Error>(&bytes).unwrap();

    assert_eq!(archived.initial.len(), 1);
    assert_eq!(archived.states.len(), 3); // parent + idle + running
    assert_eq!(archived.events.len(), 3); // reset, start, stop
    // events catalog stays sorted in archived form.
    let archived_events: Vec<&str> = archived.events.iter().map(|e| e.as_str()).collect();
    assert_eq!(archived_events, vec!["reset", "start", "stop"]);

    // Owned deserialization path.
    let owned: scxml::resolve::ResolvedChart =
        rkyv::from_bytes::<scxml::resolve::ResolvedChart, rkyv::rancor::Error>(&bytes).unwrap();
    assert_eq!(owned, resolved);
    // The chart enters `idle`, at position 1 (after `parent`).
    assert_eq!(owned.initial, [scxml::StateId::new(1)]);
    let running = owned.states.iter().position(|s| s.id == "running").unwrap();
    // own "stop" + inherited "reset" from parent, each stored once.
    assert_eq!(owned.transitions.len(), 3);
    let rows: Vec<(String, &str)> = owned
        .effective_transitions(scxml::StateId::new(running as u32))
        .map(|t| {
            let t = &owned.transitions[t.index()];
            (
                t.descriptors[0].to_string(),
                owned.states[t.source.index()].id.as_str(),
            )
        })
        .collect();
    assert_eq!(
        rows,
        [
            ("stop".to_string(), "running"),
            ("reset".to_string(), "parent")
        ]
    );
}

#[test]
fn every_form_chart_round_trips_through_rkyv() {
    use scxml::resolve::{ArchivedResolvedChart, ResolvedChart, resolve};

    let resolved = resolve(&examples::every_form()).expect("the chart of every form resolves");
    assert!(
        resolved.states.iter().any(|s| s.history_default.is_some()),
        "population: history defaults"
    );
    let bytes =
        rkyv::api::high::to_bytes_in::<_, rkyv::rancor::Error>(&resolved, AlignedVec::<16>::new())
            .unwrap();
    let archived =
        rkyv::api::high::access::<ArchivedResolvedChart, rkyv::rancor::Error>(&bytes).unwrap();
    assert_eq!(archived.states.len(), resolved.states.len());
    assert_eq!(archived.actions.len(), resolved.actions.len());
    let owned = rkyv::from_bytes::<ResolvedChart, rkyv::rancor::Error>(&bytes).unwrap();
    assert_eq!(owned, resolved);
    assert_eq!(owned.fingerprint(), resolved.fingerprint());
}

/// The archive of a resolved chart, read through the checked accessor and
/// deserialized, equals the chart it was written from.
#[test]
fn a_resolved_chart_reads_back_through_the_checked_accessor() {
    let resolved = scxml::resolve(&npa_chart()).expect("the chart resolves");
    let bytes =
        rkyv::api::high::to_bytes_in::<_, rkyv::rancor::Error>(&resolved, AlignedVec::<16>::new())
            .expect("the resolved chart archives");
    let archived = scxml::from_archived_resolved_bytes(&bytes).expect("the archive is accepted");
    assert_eq!(archived.states.len(), resolved.states.len());
    let back: scxml::ResolvedChart =
        rkyv::deserialize::<_, rkyv::rancor::Error>(archived).expect("the archive deserializes");
    assert_eq!(back, resolved);
}

/// States nested to the default depth limit add no nesting to the resolved
/// archive, which holds its states in one vector: the checked accessor
/// accepts it.
#[test]
fn a_resolved_chart_of_deeply_nested_states_is_accepted() {
    let mut state = State::final_state("s64");
    for level in (0..scxml::DEFAULT_MAX_DEPTH).rev() {
        let id = format!("s{level}");
        let child = state.id.to_string();
        state = State::compound(id, child, vec![state]);
    }
    let chart = Statechart::new("s0", vec![state]);
    let resolved = scxml::resolve(&chart).expect("the chart resolves");
    let bytes =
        rkyv::api::high::to_bytes_in::<_, rkyv::rancor::Error>(&resolved, AlignedVec::<16>::new())
            .expect("the resolved chart archives");
    let archived = scxml::from_archived_resolved_bytes(&bytes).expect("the archive is accepted");
    assert_eq!(archived.states.len(), scxml::DEFAULT_MAX_DEPTH + 1);
}

/// A buffer that is not aligned for the archived types is refused, not read.
#[test]
fn a_misaligned_resolved_archive_is_refused() {
    let resolved = scxml::resolve(&npa_chart()).expect("the chart resolves");
    let bytes =
        rkyv::api::high::to_bytes_in::<_, rkyv::rancor::Error>(&resolved, AlignedVec::<16>::new())
            .expect("the resolved chart archives");
    let mut shifted = vec![0_u8; bytes.len() + 1];
    shifted[1..].copy_from_slice(&bytes);
    assert!(scxml::from_archived_resolved_bytes(&shifted[1..]).is_err());
}
