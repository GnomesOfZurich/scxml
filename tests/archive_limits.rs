//! Validation of archives read through `from_archived_bytes`: the depth bound,
//! and buffers that are truncated, corrupted or misaligned.

use rkyv::util::AlignedVec;
use scxml::from_archived_bytes;
use scxml::model::statechart::ArchivedStatechart;
use scxml::model::{Action, ActionKind, ElseIf, State, Statechart, Transition};

/// Longer than the inline capacity of an archived string, so that every string
/// in these charts is stored out of line and validated as a subtree of its own.
const LONG: &str = "a-string-stored-out-of-line";

/// The state depth limit in force: these tests never change it.
const STATE_DEPTH: usize = scxml::DEFAULT_MAX_DEPTH;

/// The deepest action nesting the parser accepts: an action directly in a
/// transition is at depth 0, and `<if>` and `<foreach>` may nest to depth 32.
const ACTION_DEPTH: usize = 32;

fn archive(chart: &Statechart) -> AlignedVec<16> {
    rkyv::api::high::to_bytes_in::<_, rkyv::rancor::Error>(chart, AlignedVec::<16>::new())
        .expect("chart serializes")
}

/// An action at depth 0 whose deepest descendant is at depth `deepest`: a chain
/// of `<if>` blocks around a custom action with one parameter.
fn nested_actions(deepest: usize) -> Action {
    let mut action = Action {
        kind: ActionKind::Custom {
            name: LONG.into(),
            params: vec![(LONG.into(), LONG.into())],
        },
    };
    for _ in 0..deepest {
        action = Action {
            kind: ActionKind::If {
                cond: LONG.into(),
                actions: vec![action],
                else_ifs: Vec::new(),
                else_actions: None,
            },
        };
    }
    action
}

/// An action at depth 0 whose deepest descendant is at depth `deepest`, each
/// level the one `<elseif>` branch of an `<if>` one level up, around a custom
/// action with one parameter: the deepest path the archive validator enters
/// for an action.
fn nested_through_elseif(deepest: usize) -> Action {
    let mut action = Action {
        kind: ActionKind::Custom {
            name: LONG.into(),
            params: vec![(LONG.into(), LONG.into())],
        },
    };
    for _ in 0..deepest {
        action = Action {
            kind: ActionKind::If {
                cond: LONG.into(),
                actions: Vec::new(),
                else_ifs: vec![ElseIf {
                    cond: LONG.into(),
                    actions: vec![action],
                }],
                else_actions: None,
            },
        };
    }
    action
}

/// A chart of `levels` nested states, the innermost holding a transition with
/// `action`.
fn nested_chart(levels: usize, action: Action) -> Statechart {
    let mut state = State::atomic(format!("{LONG}-{}", levels - 1));
    state
        .transitions
        .push(Transition::new(LONG, format!("{LONG}-0")).with_action(action));
    for level in (0..levels - 1).rev() {
        let id = format!("{LONG}-{level}");
        let initial = state.id.clone();
        state = State::compound(id, initial, vec![state]);
    }
    Statechart::new(format!("{LONG}-0"), vec![state])
}

/// The smallest subtree depth with which rkyv's validator accepts `bytes`,
/// reported in failure messages so that a wrong bound shows the right one.
fn smallest_accepted_depth(bytes: &[u8]) -> Option<usize> {
    use rkyv::validation::{Validator, archive::ArchiveValidator, shared::SharedValidator};
    (1..1024).find(|&depth| {
        let mut validator = Validator::new(
            ArchiveValidator::with_max_depth(bytes, std::num::NonZeroUsize::new(depth)),
            SharedValidator::new(),
        );
        rkyv::api::access_with_context::<ArchivedStatechart, _, rkyv::rancor::Error>(
            bytes,
            &mut validator,
        )
        .is_ok()
    })
}

/// An archive that passed validation can be deserialized in full.
fn assert_readable(archived: &ArchivedStatechart) {
    rkyv::deserialize::<Statechart, rkyv::rancor::Error>(archived)
        .expect("a validated archive deserializes");
}

fn small_chart() -> Statechart {
    let mut draft = State::atomic("draft");
    draft
        .transitions
        .push(Transition::new("submit", "review").with_guard(LONG));
    draft.on_entry.push(nested_actions(2));
    let mut review = State::atomic("review");
    review.transitions.push(Transition::new("approve", "done"));
    Statechart::new(
        "flow",
        vec![State::compound(
            "flow",
            "draft",
            vec![draft, review, State::final_state("done")],
        )],
    )
    .with_name(LONG)
}

#[test]
fn archive_nested_past_the_depth_limit_is_refused() {
    let bytes = archive(&nested_chart(200, nested_actions(0)));
    assert!(
        from_archived_bytes(&bytes).is_err(),
        "an archive of 200 nested states passed validation under the limit of {STATE_DEPTH}"
    );
}

#[test]
fn archive_at_the_depth_limit_is_accepted() {
    let bytes = archive(&nested_chart(STATE_DEPTH + 1, nested_actions(ACTION_DEPTH)));
    let result = from_archived_bytes(&bytes);
    assert!(
        result.is_ok(),
        "an archive at the limit was refused ({:?}); rkyv accepts it from depth {:?}",
        result.as_ref().err(),
        smallest_accepted_depth(&bytes),
    );
    if let Ok(archived) = result {
        assert_readable(archived);
    }
}

#[test]
fn an_archive_nested_through_elseif_to_the_action_bound_is_accepted() {
    let depth = scxml::MAX_ACTION_DEPTH;
    let bytes = archive(&nested_chart(STATE_DEPTH + 1, nested_through_elseif(depth)));
    let result = from_archived_bytes(&bytes);
    assert!(
        result.is_ok(),
        "an archive nested through <elseif> to the action bound was refused ({:?}); rkyv accepts it from depth {:?}",
        result.as_ref().err(),
        smallest_accepted_depth(&bytes),
    );
    if let Ok(archived) = result {
        assert_readable(archived);
    }
}

#[test]
fn archive_one_state_level_past_the_limit_is_refused() {
    // One state level past the limit, on the deepest path the actions take.
    let bytes = archive(&nested_chart(
        STATE_DEPTH + 2,
        nested_through_elseif(ACTION_DEPTH),
    ));
    assert!(
        from_archived_bytes(&bytes).is_err(),
        "an archive one state level past the limit passed; rkyv accepts it from depth {:?}",
        smallest_accepted_depth(&bytes),
    );
}

#[cfg(feature = "xml")]
#[test]
fn archive_of_the_deepest_parsed_chart_is_accepted() {
    // 65 nested states; in the innermost, a transition whose actions nest to
    // action depth 32: <if> blocks at depths 0 to 31 around an empty <if> at
    // depth 32, whose out-of-line condition ends the deepest path.
    let levels = STATE_DEPTH + 1;
    let mut xml = format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="{LONG}-0">"#
    );
    for level in 0..levels {
        xml.push_str(&format!(r#"<state id="{LONG}-{level}">"#));
    }
    xml.push_str(&format!(r#"<transition event="{LONG}" target="{LONG}-0">"#));
    for _ in 0..ACTION_DEPTH {
        xml.push_str(&format!(r#"<if cond="{LONG}">"#));
    }
    xml.push_str(&format!(r#"<if cond="{LONG}"/>"#));
    for _ in 0..ACTION_DEPTH {
        xml.push_str("</if>");
    }
    xml.push_str("</transition>");
    for _ in 0..levels {
        xml.push_str("</state>");
    }
    xml.push_str("</scxml>");

    let chart = scxml::parse_xml(&xml).expect("the parser accepts this nesting");
    let bytes = archive(&chart);
    let result = from_archived_bytes(&bytes);
    assert!(
        result.is_ok(),
        "the archive of a parsed chart was refused ({:?}); rkyv accepts it from depth {:?}",
        result.as_ref().err(),
        smallest_accepted_depth(&bytes),
    );
}

#[test]
fn truncated_archives_never_panic() {
    let bytes = archive(&small_chart());
    for len in 0..bytes.len() {
        if let Ok(archived) = from_archived_bytes(&bytes[..len]) {
            assert_readable(archived);
        }
    }
}

#[test]
fn bit_flips_never_panic() {
    let bytes = archive(&small_chart());
    for index in 0..bytes.len() {
        for bit in 0..8 {
            let mut flipped = AlignedVec::<16>::new();
            flipped.extend_from_slice(&bytes);
            flipped[index] ^= 1 << bit;
            if let Ok(archived) = from_archived_bytes(&flipped) {
                assert_readable(archived);
            }
        }
    }
}

#[test]
fn unaligned_archive_is_refused_without_panic() {
    let bytes = archive(&small_chart());
    assert!(
        from_archived_bytes(&bytes).is_ok(),
        "the aligned archive is valid"
    );
    let mut shifted = AlignedVec::<16>::new();
    shifted.push(0);
    shifted.extend_from_slice(&bytes);
    assert!(from_archived_bytes(&shifted[1..]).is_err());
}

#[test]
fn the_archive_reader_returns_the_crate_result() {
    let bytes = archive(&small_chart());
    let read: scxml::Result<&ArchivedStatechart> = from_archived_bytes(&bytes);
    assert!(read.is_ok());
    let empty: scxml::Result<&ArchivedStatechart> = from_archived_bytes(&bytes[..0]);
    assert!(matches!(empty.err(), Some(scxml::ScxmlError::Archive(_))));
}

/// A resolved chart whose action table holds `action`, archived.
fn resolved_archive_with(action: Action) -> AlignedVec<16> {
    let chart = Statechart::new("a", vec![State::final_state("a")]);
    let mut resolved = scxml::resolve(&chart).expect("the chart resolves");
    resolved.actions.push(action);
    rkyv::api::high::to_bytes_in::<_, rkyv::rancor::Error>(&resolved, AlignedVec::<16>::new())
        .expect("the resolved chart serializes")
}

/// The resolved accessor accepts an action table nested to the deepest
/// action nesting the parser accepts, on the deepest path the validator
/// enters.
#[test]
fn a_resolved_archive_with_actions_at_the_nesting_bound_is_accepted() {
    let bytes = resolved_archive_with(nested_through_elseif(ACTION_DEPTH));
    assert!(scxml::from_archived_resolved_bytes(&bytes).is_ok());
}

/// The resolved accessor refuses, with an error and not a stack overflow, an
/// action table nested well past the bound. The bound is sound before it is
/// tight, so the test stays a few levels clear of it.
#[test]
fn a_resolved_archive_nested_far_past_the_bound_is_refused() {
    let bytes = resolved_archive_with(nested_through_elseif(ACTION_DEPTH + 8));
    assert!(matches!(
        scxml::from_archived_resolved_bytes(&bytes),
        Err(scxml::ScxmlError::Archive(_))
    ));
}

// ── The limits form of the readers ──────────────────────────────────────────

use scxml::{
    ArchiveLimits, Depth, Limit, ScxmlError, from_archived_bytes_with,
    from_archived_resolved_bytes_with,
};

#[test]
fn the_archive_limits_refuse_an_archive_over_their_byte_bound_by_name() {
    let bytes = archive(&small_chart());
    let at = ArchiveLimits::default().with_max_bytes(bytes.len());
    assert!(from_archived_bytes_with(&bytes, &at).is_ok());
    let below = at.with_max_bytes(bytes.len() - 1);
    assert_eq!(
        from_archived_bytes_with(&bytes, &below).err(),
        Some(ScxmlError::LimitExceeded {
            what: Limit::InputBytes,
            limit: bytes.len() - 1,
            actual: bytes.len(),
        })
    );
}

#[test]
fn the_archive_limits_refuse_a_resolved_archive_over_their_byte_bound_by_name() {
    let bytes = resolved_archive_with(nested_actions(2));
    let at = ArchiveLimits::default().with_max_bytes(bytes.len());
    assert!(from_archived_resolved_bytes_with(&bytes, &at).is_ok());
    // The state depth is not read: the resolved chart is flat.
    let shallow = at.with_max_depth(Depth::new(0).expect("a depth within the ceiling"));
    assert!(from_archived_resolved_bytes_with(&bytes, &shallow).is_ok());
    let below = at.with_max_bytes(bytes.len() - 1);
    assert_eq!(
        from_archived_resolved_bytes_with(&bytes, &below).err(),
        Some(ScxmlError::LimitExceeded {
            what: Limit::InputBytes,
            limit: bytes.len() - 1,
            actual: bytes.len(),
        })
    );
}

#[test]
fn the_archive_limits_bound_the_state_depth_of_the_call() {
    let limits = ArchiveLimits::default()
        .with_max_depth(Depth::new(20).expect("a depth within the ceiling"));
    // States at depths 0 to 20, on the deepest path the actions take.
    let at = archive(&nested_chart(21, nested_through_elseif(ACTION_DEPTH)));
    let result = from_archived_bytes_with(&at, &limits);
    assert!(
        result.is_ok(),
        "21 levels were refused under a depth limit of 20 ({:?}); rkyv accepts them from depth {:?}",
        result.as_ref().err(),
        smallest_accepted_depth(&at),
    );
    if let Ok(archived) = result {
        assert_readable(archived);
    }
    let past = archive(&nested_chart(22, nested_through_elseif(ACTION_DEPTH)));
    assert!(
        matches!(
            from_archived_bytes_with(&past, &limits),
            Err(ScxmlError::Archive(_))
        ),
        "22 levels passed under a depth limit of 20; rkyv accepts them from depth {:?}",
        smallest_accepted_depth(&past),
    );
    // The same archive is read under the default depth.
    assert!(from_archived_bytes_with(&past, &ArchiveLimits::default()).is_ok());
}

#[test]
fn an_archive_of_two_hundred_levels_is_refused_under_a_depth_limit_of_sixty_four() {
    let limits = ArchiveLimits::default()
        .with_max_depth(Depth::new(64).expect("a depth within the ceiling"));
    let bytes = archive(&nested_chart(200, nested_actions(0)));
    assert!(matches!(
        from_archived_bytes_with(&bytes, &limits),
        Err(ScxmlError::Archive(_))
    ));
}

#[test]
fn the_default_archive_limits_read_what_from_archived_bytes_reads() {
    let fixtures = [
        ("the small chart", archive(&small_chart())),
        (
            "states at the depth limit",
            archive(&nested_chart(STATE_DEPTH + 1, nested_actions(ACTION_DEPTH))),
        ),
        (
            "states at the depth limit, actions through <elseif>",
            archive(&nested_chart(
                STATE_DEPTH + 1,
                nested_through_elseif(scxml::MAX_ACTION_DEPTH),
            )),
        ),
        (
            "one state level past the limit",
            archive(&nested_chart(
                STATE_DEPTH + 2,
                nested_through_elseif(ACTION_DEPTH),
            )),
        ),
        ("200 levels", archive(&nested_chart(200, nested_actions(0)))),
    ];
    let limits = ArchiveLimits::default();
    for (what, bytes) in &fixtures {
        assert_eq!(
            from_archived_bytes_with(bytes, &limits).is_ok(),
            from_archived_bytes(bytes).is_ok(),
            "{what}"
        );
    }
}

#[test]
fn truncated_flipped_and_unaligned_archives_are_refused_under_the_limits() {
    let limits = ArchiveLimits::default();
    let bytes = archive(&small_chart());
    for len in 0..bytes.len() {
        let read = from_archived_bytes_with(&bytes[..len], &limits);
        assert_eq!(read.is_ok(), from_archived_bytes(&bytes[..len]).is_ok());
        if let Ok(archived) = read {
            assert_readable(archived);
        }
    }
    assert!(matches!(
        from_archived_bytes_with(&bytes[..0], &limits),
        Err(ScxmlError::Archive(_))
    ));
    for index in 0..bytes.len() {
        for bit in 0..8 {
            let mut flipped = AlignedVec::<16>::new();
            flipped.extend_from_slice(&bytes);
            flipped[index] ^= 1 << bit;
            if let Ok(archived) = from_archived_bytes_with(&flipped, &limits) {
                assert_readable(archived);
            }
        }
    }
    let mut shifted = AlignedVec::<16>::new();
    shifted.push(0);
    shifted.extend_from_slice(&bytes);
    assert!(matches!(
        from_archived_bytes_with(&shifted[1..], &limits),
        Err(ScxmlError::Archive(_))
    ));
}

/// A chart at every count of the default `InputLimits`: 10,000 top-level
/// states, 99,999 transitions with one target each (the targets and the one
/// initial id make the 100,000 of `max_targets`), and 100,000 actions, every
/// string longer than the inline capacity of an archived string.
fn chart_at_the_default_input_limits() -> Statechart {
    const STATES: usize = 10_000;
    const PER_STATE: usize = 10;
    let id = |s: usize| format!("state-{s:05}");
    let mut states = Vec::with_capacity(STATES);
    for s in 0..STATES {
        let mut state = State::atomic(id(s));
        let rows = if s == STATES - 1 {
            PER_STATE - 1
        } else {
            PER_STATE
        };
        for t in 0..rows {
            state.transitions.push(
                Transition::new(format!("event-{s:05}-{t}"), id((s + 1) % STATES))
                    .with_action(Action::raise(format!("raised-{s:05}-{t}"))),
            );
        }
        states.push(state);
    }
    states[STATES - 1]
        .on_entry
        .push(Action::raise("raised-on-entry"));
    Statechart::new(id(0), states)
}

#[test]
fn the_archive_of_a_chart_at_the_default_input_limits_fits_the_default_byte_bound() {
    let chart = chart_at_the_default_input_limits();
    #[cfg(any(feature = "xml", feature = "json", feature = "xstate"))]
    {
        let limits = scxml::sanitize::InputLimits::default();
        let stats = scxml::stats(&chart);
        assert_eq!(stats.total_states, limits.max_states());
        assert_eq!(stats.total_transitions + 1, limits.max_targets());
        assert_eq!(stats.total_actions, limits.max_actions());
        assert!(scxml::sanitize::check_draft(&chart, &limits).is_ok());
    }
    let bytes = archive(&chart);
    let limits = ArchiveLimits::default();
    println!(
        "the archive of a chart at the default input limits: {} bytes; the default bound: {} bytes",
        bytes.len(),
        limits.max_bytes()
    );
    assert!(bytes.len() <= limits.max_bytes());
    assert!(
        bytes.len() > limits.max_bytes() / 2,
        "the bound is the measured size rounded up to a power of two"
    );
    assert!(from_archived_bytes_with(&bytes, &limits).is_ok());
}
