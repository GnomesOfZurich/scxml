//! Scripted guard and quorum answers shared by the interpreter side and the
//! compiled generated code of the code generation differential test: pure
//! functions of the run's seed, the step, the guard's index or the
//! transition's position and quorum, the event and the ids of the active
//! states the context shows, so that both sides see the same answers
//! whatever order they ask in, and an engine that shows a guard the wrong
//! configuration gets other answers.

/// Whether the guard holds. About three answers in four are `true`.
pub fn answer(seed: u64, step: u64, guard: u32, event: Option<&str>, active: &[&str]) -> bool {
    mix(seed, step, &[0, guard], event, active)
}

/// Whether the quorum `required` of the transition at `transition` is met.
/// About three answers in four are `true`.
pub fn quorum(
    seed: u64,
    step: u64,
    transition: u32,
    required: u32,
    event: Option<&str>,
    active: &[&str],
) -> bool {
    mix(seed, step, &[1, transition, required], event, active)
}

/// The hash both answers are drawn from, folded over every argument.
fn mix(seed: u64, step: u64, keys: &[u32], event: Option<&str>, active: &[&str]) -> bool {
    let mut h = seed ^ 0x9e37_79b9_7f4a_7c15;
    let head = step
        .to_le_bytes()
        .into_iter()
        .chain(keys.iter().flat_map(|k| k.to_le_bytes()))
        .chain([u8::from(event.is_some())]);
    let ids = active.iter().flat_map(|id| id.bytes().chain([0]));
    for b in head
        .chain(event.unwrap_or("").bytes())
        .chain([0])
        .chain(ids)
    {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    h ^= h >> 29;
    h = h.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    (h >> 17) & 3 != 0
}
