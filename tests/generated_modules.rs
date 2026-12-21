//! The generated modules of the example charts, driven against the reference
//! interpreter.
//!
//! Each example's golden module under `tests/golden/codegen/` is compiled into
//! this test as a module of its own and stepped in process on the event
//! scripts that `tests/codegen_differential.rs` replays on that example, from
//! the one generator of `tests/common/codegen_harness.rs`, beside the
//! interpreter on the same scripts. Both must give the same configuration, history and ordered
//! actions after every step. Guards on both sides are answered by the
//! differential's scripted functions, quorums too. Compiled here, the golden modules are linted by every
//! clippy run over the test targets.
#![cfg(all(feature = "codegen", feature = "interpret", feature = "xml"))]

// Public, so that the items a test here does not use are not dead code.
#[path = "common/examples.rs"]
pub mod examples;
#[path = "common/codegen_harness.rs"]
pub mod harness;

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

use harness::{RUNS, STEPS, interpreter, script_for, seed_of};

/// Each name, a golden module compiled in, and the function that drives it.
macro_rules! golden_modules {
    ($($name:ident),* $(,)?) => {
        $(
            mod $name {
                include!(concat!("golden/codegen/", stringify!($name), ".rs"));
            }
        )*

        /// The names of the golden modules compiled in.
        const MODULES: &[&str] = &[$(stringify!($name)),*];

        /// What the golden module `name` prints on `script`, one entry for
        /// each line; `None` when no module of that name is compiled in.
        fn generated_lines(name: &str, script: &str) -> Option<Vec<String>> {
            match name {
                $(stringify!($name) => Some(drive!($name, script)),)*
                _ => None,
            }
        }
    };
}

/// Replay `script` on the generated module `m`: a line `RUN <seed>` starts a
/// run at `Config::initial` and `BEGIN <seed>` one through
/// `Config::begin_initial`, `TIMERS` prints the timers of the last step as
/// the harness prints them, `FIRE <row>` fires a row, `LOOP <event>` takes an
/// event through `Config::begin` and `Config::resume`, the content the
/// module marks raising what the harness's caller raises, and any other line
/// is an event name for `Config::step_named`. A refusal prints as the
/// harness prints it. A chart module of shared mode, `shared <engine's parent>::<module>`,
/// is driven the same way, its guards implementing the engine's `Guards` of its `Chart`.
macro_rules! drive {
    ($m:ident, $script:expr) => {
        drive!(@ ($m) (Guards) $script)
    };
    (shared $s:ident :: $m:ident, $script:expr) => {
        drive!(@ ($s::$m) (Guards<$s::$m::Chart>) $script)
    };
    (@ ($($m:ident)::+) ($guards:path) $script:expr) => {{
        use $($m)::+::{
            ActionKind, ActionRef, Config, Context, Guard, Guards, Micro, Raised, SendMessage,
            StepError, StepResult, TimerRequest, Transition, ValueOrExpr,
        };

        struct Scripted {
            seed: Cell<u64>,
            step: Cell<u64>,
        }

        impl $guards for Scripted {
            type Error = std::convert::Infallible;

            fn holds(&self, guard: Guard, cx: &Context<'_>) -> Result<bool, Self::Error> {
                Ok(harness::script::answer(
                    self.seed.get(),
                    self.step.get(),
                    index(guard.id()),
                    cx.event,
                    &cx.config.active_ids(),
                ))
            }

            fn quorum_met(
                &self,
                transition: Transition,
                required: u32,
                cx: &Context<'_>,
            ) -> Result<bool, Self::Error> {
                Ok(harness::script::quorum(
                    self.seed.get(),
                    self.step.get(),
                    index(transition.id()),
                    required,
                    cx.event,
                    &cx.config.active_ids(),
                ))
            }
        }

        fn refusal<E>(e: &StepError<E>) -> String {
            match e {
                StepError::Guard { transition, .. } => format!("ERR guard {}", transition.id()),
                StepError::Livelock {
                    bound,
                    config,
                    transitions,
                } => {
                    let rows: Vec<String> =
                        transitions.iter().map(|t| t.id().to_string()).collect();
                    format!(
                        "ERR livelock {bound} {} {}",
                        config.join(","),
                        rows.join(",")
                    )
                }
                StepError::TooManyActions { bound } => format!("ERR actions {bound}"),
                StepError::TooManyQueuedEvents { bound } => format!("ERR queue {bound}"),
                StepError::NotActive { transition, state } => {
                    format!("ERR not-active {} {state}", transition.id())
                }
                StepError::Blocked { transition } => format!("ERR blocked {}", transition.id()),
                StepError::NeedsContent { action } => format!("ERR needs-content {action}"),
                StepError::IllegalEntry { transitions, .. } => {
                    let rows: Vec<String> =
                        transitions.iter().map(|t| t.id().to_string()).collect();
                    format!("ERR illegal-entry {}", rows.join(","))
                }
            }
        }

        fn config_line(config: &Config, list: &[ActionRef]) -> String {
            let mut history: Vec<String> = config
                .history_ids()
                .into_iter()
                .map(|(h, rec)| format!("{h}:{}", rec.join(",")))
                .collect();
            history.sort();
            let actions: Vec<String> = list
                .iter()
                .map(|a| {
                    let phase = match a.phase {
                        $($m)::+::Phase::Exit => "exit",
                        $($m)::+::Phase::Transition => "transition",
                        $($m)::+::Phase::Entry => "entry",
                    };
                    format!("{phase}:{}:{}", a.id, a.state)
                })
                .collect();
            harness::line(&config.active_ids(), &history, &[actions.join(";")])
        }

        fn show<E>(result: &Result<StepResult, StepError<E>>) -> String {
            match result {
                Ok(r) => config_line(&r.config, &r.actions),
                Err(e) => refusal(e),
            }
        }

        /// The events of the caller's content, as the harness's caller
        /// raises them: through the first branch of an `<if>`, none from a
        /// `<foreach>`, which it runs over no item.
        fn found(a: &ActionKind, out: &mut Vec<String>) {
            match a {
                ActionKind::Raise { event } => out.push(event.to_string()),
                ActionKind::Send {
                    message:
                        SendMessage::Event {
                            event: ValueOrExpr::Value(event),
                            ..
                        },
                    target: Some(ValueOrExpr::Value("#_internal")),
                    ..
                } => out.push(event.to_string()),
                ActionKind::If { actions, .. } => {
                    for inner in actions.iter() {
                        found(inner, out);
                    }
                }
                _ => {}
            }
        }

        fn content_raised(actions: &[ActionRef]) -> Vec<Raised> {
            let mut raised = Vec::new();
            for (after, a) in actions.iter().enumerate() {
                if !$($m)::+::needs_content(a.id) {
                    continue;
                }
                let mut events = Vec::new();
                found(a.action, &mut events);
                raised.extend(events.into_iter().map(|event| Raised { after, event }));
            }
            raised
        }

        /// The microsteps from `micro` on, each resumed with what the content
        /// raised: the configuration the step ends in and every action.
        fn looped<G: $guards>(
            mut micro: Micro,
            guards: &G,
        ) -> Result<(Config, Vec<ActionRef>), StepError<G::Error>> {
            let mut actions = Vec::new();
            loop {
                actions.extend_from_slice(micro.actions());
                let raised = content_raised(micro.actions());
                let here = micro.config().clone();
                match Config::resume(micro, &raised, guards)? {
                    Some(next) => micro = next,
                    None => return Ok((here, actions)),
                }
            }
        }

        fn timers(last: Option<&StepResult>) -> String {
            let Some(r) = last else {
                return "TIMERS -".to_string();
            };
            let requests: Vec<String> = r
                .timers()
                .iter()
                .map(|t| match t {
                    TimerRequest::Start {
                        state,
                        transition,
                        delay,
                    } => format!("start:{state}:{}:{}", transition.id(), delay.text),
                    TimerRequest::Cancel { state } => format!("cancel:{state}"),
                })
                .collect();
            format!("TIMERS {}", requests.join(";"))
        }

        let guards = Scripted {
            seed: Cell::new(0),
            step: Cell::new(0),
        };
        let mut lines = Vec::new();
        let mut config: Option<Config> = None;
        let mut last: Option<StepResult> = None;
        for event in $script.lines() {
            if event == "TIMERS" {
                lines.push(timers(last.as_ref()));
                continue;
            }
            if let Some(seed) = event.strip_prefix("RUN ") {
                guards.seed.set(seed.parse().expect("a seed"));
                guards.step.set(0);
                let result = Config::initial(&guards);
                lines.push(show(&result));
                config = result.as_ref().ok().map(|r| r.config.clone());
                last = result.ok();
                continue;
            }
            if let Some(seed) = event.strip_prefix("BEGIN ") {
                guards.seed.set(seed.parse().expect("a seed"));
                guards.step.set(0);
                last = None;
                let result = Config::begin_initial(&guards).and_then(|m| looped(m, &guards));
                match &result {
                    Ok((end, actions)) => lines.push(config_line(end, actions)),
                    Err(e) => lines.push(refusal(e)),
                }
                config = result.ok().map(|(end, _)| end);
                continue;
            }
            let Some(current) = &config else {
                lines.push("SKIP".to_string());
                continue;
            };
            guards.step.set(guards.step.get() + 1);
            if let Some(name) = event.strip_prefix("LOOP ") {
                last = None;
                let result = current
                    .begin(name, &guards)
                    .and_then(|m| looped(m, &guards));
                match &result {
                    Ok((end, actions)) => lines.push(config_line(end, actions)),
                    Err(e) => lines.push(refusal(e)),
                }
                if let Ok((end, _)) = result {
                    config = Some(end);
                }
                continue;
            }
            let result = match event.strip_prefix("FIRE ") {
                Some(row) => {
                    let row: usize = row.parse().expect("a row");
                    current.fire(Transition::ALL[row], &guards)
                }
                None => current.step_named(event, &guards),
            };
            lines.push(show(&result));
            if let Ok(r) = &result {
                config = Some(r.config.clone());
            }
            last = result.ok();
        }
        lines
    }};
}

// The goldens of `parallel_checks` and `history_modes` generated with serde.
mod serde_parallel_checks {
    include!("golden/codegen/serde_parallel_checks.rs");
}

mod serde_history_modes {
    include!("golden/codegen/serde_history_modes.rs");
}

golden_modules!(
    document_lifecycle,
    history_modes,
    new_product_approval,
    onboarding_approval,
    parallel_checks,
    settlement,
);

// The golden of the chart of every form.
mod every_form {
    include!("golden/codegen/every_form.rs");
}

// The goldens of shared mode: the engine, and the chart modules of `settlement` and
// `parallel_checks`, which reach it as their sibling.
mod shared {
    pub mod engine {
        include!("golden/codegen/shared/engine.rs");
    }

    pub mod settlement {
        include!("golden/codegen/shared/settlement.rs");
    }

    pub mod parallel_checks {
        include!("golden/codegen/shared/parallel_checks.rs");
    }
}

// The goldens of shared mode with the snapshot form: its engine and the chart module of
// `history_modes`.
mod shared_serde {
    pub mod engine {
        include!("golden/codegen/shared/serde_engine.rs");
    }

    pub mod history_modes {
        include!("golden/codegen/shared/serde_history_modes.rs");
    }
}

/// The guard's index as the scripted answers take it.
fn index(guard: usize) -> u32 {
    u32::try_from(guard).expect("a guard index fits in u32")
}

#[test]
fn every_golden_module_steps_as_the_interpreter_does() {
    let names = examples::names();
    assert_eq!(
        MODULES,
        names.iter().map(String::as_str).collect::<Vec<_>>(),
        "each example's golden module is compiled into this test by name"
    );
    for (n, name) in names.iter().enumerate() {
        let ir = examples::resolved(name);
        let script = script_for(&ir, seed_of(n));
        let (expected, counts) = interpreter::lines(&ir, &script);
        let actual = generated_lines(name, &script).unwrap_or_default();
        assert_eq!(actual.len(), expected.len(), "{name}: line count");
        if let Some(at) = (0..expected.len()).find(|&i| expected[i] != actual[i]) {
            panic!(
                "{name}: first difference at output line {at}\n  interpreter: {}\n  generated:   {}",
                expected[at], actual[at]
            );
        }
        let steps = script
            .lines()
            .filter(|l| !l.starts_with("RUN ") && *l != "TIMERS")
            .count();
        assert_eq!(counts.steps, steps, "{name}: a run was refused");
        assert!(steps >= RUNS * STEPS, "{name}: {steps} steps");
        assert!(counts.moved > 0, "{name}: no event moved the configuration");
        if !ir.guards.is_empty() {
            assert!(
                counts.guards_true > 0 && counts.guards_false > 0,
                "{name}: the guard answers were not mixed: {counts:?}"
            );
        }
        println!(
            "generated module {name}: {} steps, {} moved, guards true/false {}/{}",
            counts.steps, counts.moved, counts.guards_true, counts.guards_false
        );
    }
}

#[test]
fn the_module_of_every_form_steps_as_the_interpreter_does() {
    let ir = scxml::resolve(&examples::every_form()).expect("the chart of every form resolves");
    assert!(
        harness::marked(&ir),
        "the chart of every form holds content the caller runs"
    );
    let script = script_for(&ir, 0xf0_0000);
    let (expected, counts) = interpreter::lines(&ir, &script);
    let actual = drive!(every_form, script);
    assert_eq!(actual.len(), expected.len(), "every_form: line count");
    if let Some(at) = (0..expected.len()).find(|&i| expected[i] != actual[i]) {
        panic!(
            "every_form: first difference at output line {at}\n  interpreter: {}\n  generated:   {}",
            expected[at], actual[at]
        );
    }
    let ok = expected.iter().filter(|l| l.starts_with("OK ")).count();
    println!(
        "the module of every form: {} runs, {} steps, {ok} lines that moved or stayed",
        counts.runs, counts.steps
    );
    assert_eq!(counts.runs, harness::RUNS);
    assert!(ok > harness::RUNS, "{ok}");
}

#[test]
fn every_shared_golden_module_steps_as_the_interpreter_does() {
    let names = examples::names();
    let mut driven = 0;
    for name in ["settlement", "parallel_checks"] {
        let n = names.iter().position(|e| e == name).expect("an example");
        let ir = examples::resolved(name);
        let script = script_for(&ir, seed_of(n));
        let (expected, counts) = interpreter::lines(&ir, &script);
        let actual = match name {
            "settlement" => drive!(shared shared::settlement, script),
            _ => drive!(shared shared::parallel_checks, script),
        };
        assert_eq!(actual.len(), expected.len(), "{name}: line count");
        if let Some(at) = (0..expected.len()).find(|&i| expected[i] != actual[i]) {
            panic!(
                "{name}: first difference at output line {at}\n  interpreter: {}\n  shared:      {}",
                expected[at], actual[at]
            );
        }
        assert!(counts.moved > 0, "{name}: no event moved the configuration");
        println!(
            "shared module {name}: {} steps, {} moved",
            counts.steps, counts.moved
        );
        driven += 1;
    }
    assert_eq!(driven, 2);
}

#[test]
fn a_snapshot_of_a_serde_module_round_trips_through_json() {
    use serde_parallel_checks::{Config, Snapshot, State, guard_fn};

    let guards = guard_fn(|_, _| true, |_, _, _| true);
    let mut config = Config::initial(&guards).expect("initial").config;
    let mut trips = 0;
    for event in [
        "sanctions_hit",
        "risk_high",
        "false_positive",
        "analyst_clear",
    ] {
        let snapshot = config.snapshot();
        let json = serde_json::to_string(&snapshot).expect("a snapshot serializes");
        let read: Snapshot = serde_json::from_str(&json).expect("and reads back");
        let restored = Config::restore(&read).expect("a snapshot restores");
        assert_eq!(restored, config, "{json}");
        let (a, b) = (
            config.step_named(event, &guards).expect("step"),
            restored.step_named(event, &guards).expect("step"),
        );
        assert_eq!(a, b, "{event}");
        config = a.config;
        trips += 1;
    }
    assert_eq!(trips, 4);
    // The vocabularies serialize too.
    let state = State::ALL[0];
    let json = serde_json::to_string(&state).expect("a state serializes");
    assert_eq!(
        serde_json::from_str::<State>(&json).expect("and reads back"),
        state
    );
    println!("{trips} round trips through JSON");
}

/// Replay the example `$name` on the interpreter and on the serde module
/// `$m`, both with every guard holding: at every `$every`-th step of a run,
/// each engine's configuration is written as its snapshot, the JSON read by
/// the other engine and written back, and each run continues from what it
/// read; after every step both hold the configuration of the uninterrupted
/// interpreter run. Returns the number of round trips.
macro_rules! round_trips {
    ($($m:ident)::+, $name:expr, $every:expr) => {{
        use scxml::interpret::{Configuration, Env, Event, Snapshot, guards_by_text};

        let ir = examples::resolved($name);
        let machine = interpreter::machine(&ir);
        let guards = guards_by_text(|_| true, |_| true);
        let env = Env::new(&guards);
        let module_guards = $($m)::+::guard_fn(|_, _| true, |_, _, _| true);
        let n = examples::names()
            .iter()
            .position(|e| e == $name)
            .expect("an example");
        let mut trips = 0;
        let mut plain: Option<Configuration> = None;
        let mut interpreted: Option<Configuration> = None;
        let mut module: Option<$($m)::+::Config> = None;
        let mut steps = 0;
        for line in script_for(&ir, seed_of(n)).lines() {
            if line.starts_with("RUN ") {
                let first = machine.initial(&env).expect("initial").configuration;
                plain = Some(first.clone());
                interpreted = Some(first);
                module = Some($($m)::+::Config::initial(&module_guards).expect("initial").config);
                continue;
            }
            if line == "TIMERS" || line.starts_with("FIRE ") {
                continue;
            }
            let (Some(p), Some(i), Some(m)) = (&plain, &interpreted, &module) else {
                continue;
            };
            steps += 1;
            let (mut i, mut m) = (i.clone(), m.clone());
            if steps % $every == 0 {
                // The interpreter's snapshot read by the module, the
                // module's read by the interpreter.
                let json = serde_json::to_string(&machine.snapshot(&i).expect("a snapshot"))
                    .expect("serializes");
                let read: $($m)::+::Snapshot = serde_json::from_str(&json)
                    .unwrap_or_else(|e| panic!("the module reads {json}: {e}"));
                let back = serde_json::to_string(&read).expect("serializes");
                assert_eq!(
                    serde_json::from_str::<serde_json::Value>(&back).expect("json"),
                    serde_json::from_str::<serde_json::Value>(&json).expect("json"),
                    "the module writes the form it read"
                );
                let module_json = serde_json::to_string(&m.snapshot()).expect("serializes");
                let theirs: Snapshot = serde_json::from_str(&module_json)
                    .unwrap_or_else(|e| panic!("the interpreter reads {module_json}: {e}"));
                m = $($m)::+::Config::restore(&read).expect("the module restores");
                i = machine.restore(&theirs).expect("the interpreter restores");
                trips += 1;
            }
            let next_plain = machine
                .step(p, &Event::new(line), &env)
                .expect("step")
                .configuration;
            let next_i = machine
                .step(&i, &Event::new(line), &env)
                .expect("step")
                .configuration;
            let next_m = m.step_named(line, &module_guards).expect("step").config;
            assert_eq!(
                next_i, next_plain,
                "{}: the interpreter after a trip",
                $name
            );
            let active: Vec<&str> = next_plain.active.iter().map(|s| s.as_str()).collect();
            assert_eq!(
                next_m.active_ids(),
                active,
                "{}: the module after a trip",
                $name
            );
            let history: Vec<(String, Vec<String>)> = next_plain
                .history
                .iter()
                .map(|(h, r)| (h.to_string(), r.iter().map(|s| s.to_string()).collect()))
                .collect();
            let mut module_history: Vec<(String, Vec<String>)> = next_m
                .history_ids()
                .into_iter()
                .map(|(h, r)| (h.to_string(), r.into_iter().map(String::from).collect()))
                .collect();
            // The interpreter keys its records by id, the module by position.
            module_history.sort();
            assert_eq!(
                module_history, history,
                "{}: the records after a trip",
                $name
            );
            plain = Some(next_plain);
            interpreted = Some(next_i);
            module = Some(next_m);
        }
        trips
    }};
}

#[test]
fn a_snapshot_round_trips_between_the_interpreter_and_a_generated_module() {
    let parallel = round_trips!(serde_parallel_checks, "parallel_checks", 7);
    let history = round_trips!(serde_history_modes, "history_modes", 5);
    println!(
        "round trips between the engines: {parallel} of parallel_checks, {history} of history_modes"
    );
    assert!(parallel >= 100 && history >= 100, "{parallel} {history}");
}

#[test]
fn a_snapshot_round_trips_between_the_interpreter_and_a_shared_mode_module() {
    let history = round_trips!(shared_serde::history_modes, "history_modes", 5);
    println!("round trips between the interpreter and the shared module: {history}");
    assert!(history >= 100, "{history}");
}

#[test]
fn a_generated_restore_refuses_another_charts_snapshot() {
    use serde_parallel_checks::{Config, ConfigError, FINGERPRINT, Snapshot};

    let guards = serde_history_modes::guard_fn(|_, _| true, |_, _, _| true);
    let other = serde_history_modes::Config::initial(&guards)
        .expect("initial")
        .config
        .snapshot();
    let json = serde_json::to_string(&other).expect("serializes");
    let read: Snapshot = serde_json::from_str(&json).expect("the form is one form");
    assert_eq!(
        Config::restore(&read),
        Err(ConfigError::SnapshotMismatch {
            expected: FINGERPRINT,
            found: other.fingerprint.clone(),
            version: other.fingerprint_version,
        })
    );
    // A field neither form writes is refused.
    let extra = json.replacen('{', r#"{"extra":1,"#, 1);
    assert!(serde_json::from_str::<Snapshot>(&extra).is_err(), "{extra}");
    // Another version of the fingerprint's procedure is refused too.
    let mut versioned = read.clone();
    versioned.fingerprint = FINGERPRINT.to_string();
    versioned.fingerprint_version = versioned.fingerprint_version.wrapping_add(1);
    assert!(matches!(
        Config::restore(&versioned),
        Err(ConfigError::SnapshotMismatch { .. })
    ));
    // With this chart's fingerprint the text named the fingerprint twice and
    // not the version that differs.
    let refused = Config::restore(&versioned)
        .map(drop)
        .unwrap_err()
        .to_string();
    let version = format!("version {}", versioned.fingerprint_version);
    assert!(refused.contains(&version), "{refused}");
}

// ── Allocation ───────────────────────────────────────────────────────────────

/// The system allocator, counting the blocks the current thread asks for,
/// so that the tests of this binary that run beside one another do not
/// count into each other's measure.
struct Counting;

thread_local! {
    static BLOCKS: Cell<usize> = const { Cell::new(0) };
}

// SAFETY: every call is passed on to the system allocator unchanged; the
// counter is a thread-local cell, initialised without allocating.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        BLOCKS.with(|b| b.set(b.get() + 1));
        // SAFETY: the caller's contract for `alloc` is the system's.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller's contract for `dealloc` is the system's.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        BLOCKS.with(|b| b.set(b.get() + 1));
        // SAFETY: the caller's contract for `realloc` is the system's.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

/// The blocks one generated step of `submit` from the first configuration
/// of document_lifecycle asks for: the configuration, the selection, the
/// microstep's record and the result.
const PINNED_BLOCKS: usize = 14;

#[test]
fn one_generated_step_allocates_no_more_than_its_pinned_count() {
    use document_lifecycle::{Config, Event, guard_fn};

    let guards = guard_fn(|_, _| true, |_, _, _| true);
    let start = Config::initial(&guards).expect("initial").config;
    let before = BLOCKS.with(Cell::get);
    let next = start.step(Event::Submit, &guards).expect("step");
    let blocks = BLOCKS.with(Cell::get) - before;
    drop(next);
    println!("one generated step: {blocks} blocks");
    assert!(
        blocks <= PINNED_BLOCKS,
        "one generated step asked for {blocks} blocks, the pin is {PINNED_BLOCKS}"
    );
}

/// The blocks the second of two calls of `step` asks for, after a first
/// that builds what a call keeps.
fn blocks_of(step: &dyn Fn()) -> usize {
    step();
    let before = BLOCKS.with(Cell::get);
    step();
    BLOCKS.with(Cell::get) - before
}

#[test]
fn a_lean_interpreter_step_allocates_fewer_blocks_than_a_step() {
    // The step of `submit` from the first configuration of
    // document_lifecycle, recorded and lean: the lean step writes no record
    // of its microsteps, so it asks for fewer blocks, and gives the same
    // configuration, actions, outcome and blocked rows.
    use scxml::interpret::{Env, Event, Machine, guards_by_text};

    let path = format!(
        "{}/examples/document_lifecycle.scxml",
        env!("CARGO_MANIFEST_DIR")
    );
    let xml = std::fs::read_to_string(path).expect("the example reads");
    let ir = scxml::resolve(&scxml::parse_xml(&xml).expect("parses")).expect("resolves");
    let machine = Machine::try_new(&ir).expect("admitted");
    let every = guards_by_text(|_| true, |_| true);
    let env = Env::new(&every);
    let at = machine.initial(&env).expect("initial").configuration;
    let submit = Event::new("submit");
    let full = blocks_of(&|| drop(machine.step(&at, &submit, &env).expect("step")));
    let lean = blocks_of(&|| drop(machine.step_lean(&at, &submit, &env).expect("lean")));
    println!("interpreter: {full} blocks recorded, {lean} lean");
    assert!(lean < full, "{lean} blocks lean, {full} recorded");
    let (recorded, unrecorded) = (
        machine.step(&at, &submit, &env).expect("step"),
        machine.step_lean(&at, &submit, &env).expect("lean"),
    );
    assert_eq!(unrecorded.configuration, recorded.configuration);
    assert_eq!(unrecorded.actions, recorded.actions);
    assert_eq!(unrecorded.outcome, recorded.outcome);
    assert_eq!(unrecorded.halted, recorded.halted);
    assert_eq!(unrecorded.blocked, recorded.blocked);
}

#[test]
fn a_lean_generated_step_allocates_fewer_blocks_than_a_step() {
    // The step of `submit` from the first configuration of the generated
    // document_lifecycle, recorded and lean: the lean step writes no record
    // of its microsteps, so it asks for fewer blocks, and gives the same
    // configuration, actions, outcome and halted state.
    use document_lifecycle::{Config, Event, guard_fn};

    let guards = guard_fn(|_, _| true, |_, _, _| true);
    let start = Config::initial(&guards).expect("initial").config;
    let full = blocks_of(&|| drop(start.step(Event::Submit, &guards).expect("step")));
    let lean = blocks_of(&|| drop(start.step_lean(Event::Submit, &guards).expect("lean")));
    println!("generated: {full} blocks recorded, {lean} lean");
    assert!(lean < full, "{lean} blocks lean, {full} recorded");
    let recorded = start.step(Event::Submit, &guards).expect("step");
    let unrecorded = start.step_lean(Event::Submit, &guards).expect("lean");
    assert_eq!(unrecorded.config, recorded.config);
    assert_eq!(unrecorded.actions, recorded.actions);
    assert_eq!(unrecorded.outcome, recorded.outcome);
    assert_eq!(unrecorded.halted, recorded.halted);
}

/// The blocks one step of `$m` asks for: from the first configuration, the event `$e`,
/// every guard holding.
macro_rules! blocks_of_a_step {
    ($($m:ident)::+, $e:expr) => {{
        let guards = $($m)::+::guard_fn(|_, _| true, |_, _, _| true);
        let start = $($m)::+::Config::initial(&guards).expect("initial").config;
        let before = BLOCKS.with(Cell::get);
        let next = start.step_named($e, &guards).expect("step");
        let blocks = BLOCKS.with(Cell::get) - before;
        drop(next);
        blocks
    }};
}

/// What `$m` prints with `{:?}`: its default bounds, its first step, and the same step
/// begun microstep by microstep, every guard holding.
macro_rules! printed {
    ($($m:ident)::+) => {{
        let guards = $($m)::+::guard_fn(|_, _| true, |_, _, _| true);
        let first = $($m)::+::Config::initial(&guards).expect("initial");
        let begun = $($m)::+::Config::begin_initial(&guards).expect("begun");
        format!("{:?}\n{first:?}\n{begun:?}", $($m)::+::Limits::default())
    }};
}

#[test]
fn a_shared_mode_module_prints_its_values_as_the_embedded_module_does() {
    for (embedded, shared) in [
        (printed!(settlement), printed!(shared::settlement)),
        (printed!(parallel_checks), printed!(shared::parallel_checks)),
    ] {
        assert!(embedded.contains("Limits {"), "{embedded}");
        assert!(embedded.contains("config: Config {"), "{embedded}");
        assert_eq!(shared, embedded);
    }
}

#[test]
fn a_shared_mode_module_names_the_engine_variants_in_place_through_its_aliases() {
    // An alias is no module: a `use` of a variant names it from the engine, and through
    // the chart module's alias a variant is named in place, in an expression or a
    // pattern, as through an embedded module's own enum.
    use shared::engine::Phase::Entry;
    use shared::settlement::{Config, Outcome, Phase, StepError, guard_fn};

    let guards = guard_fn(|_, _| true, |_, _, _| true);
    let first = Config::initial(&guards).expect("initial");
    assert_eq!(first.outcome, Outcome::Taken);
    assert!(matches!(first.outcome, Outcome::Taken));
    assert_eq!(Entry, Phase::Entry);
    let refused: StepError<std::convert::Infallible> = StepError::TooManyActions { bound: 1 };
    assert!(matches!(refused, StepError::TooManyActions { bound: 1 }));
}

#[test]
fn one_shared_mode_step_allocates_as_many_blocks_as_the_embedded_step() {
    let embedded = (
        blocks_of_a_step!(settlement, "instruct"),
        blocks_of_a_step!(parallel_checks, "sanctions_hit"),
    );
    let shared = (
        blocks_of_a_step!(shared::settlement, "instruct"),
        blocks_of_a_step!(shared::parallel_checks, "sanctions_hit"),
    );
    println!("one step, embedded and shared: {embedded:?} {shared:?}");
    assert!(embedded.0 > 0 && embedded.1 > 0, "{embedded:?}");
    assert_eq!(shared, embedded);
}
