//! How a benchmark binary was started, read from its arguments once, the
//! way criterion reads them: it measures at full sizes only when `--bench`
//! is given and neither `--test` nor `--list` is. `cargo test --benches`
//! gives no `--bench`, and `cargo bench -- --test` gives both.

use std::collections::BTreeMap;

use scxml::interpret::Env;

use crate::cases::{FULL_LARGEST, Facts, Interpreted, Plan, Spec, TEST_LARGEST};
use crate::driver::Driver;

/// What the run does.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    /// Every case at full size, checked, then measured.
    Full,
    /// Every case at its small sizes, checked, nothing measured.
    Test,
    /// The full-size benchmark ids listed, nothing built or run.
    List,
}

impl Mode {
    /// The mode the arguments `args` (the program name first) ask for.
    pub fn from_args<S: AsRef<str>>(args: &[S]) -> Self {
        let has = |flag: &str| args.iter().skip(1).any(|a| a.as_ref() == flag);
        if has("--list") {
            Mode::List
        } else if has("--bench") && !has("--test") {
            Mode::Full
        } else {
            Mode::Test
        }
    }

    /// The mode of this process.
    pub fn current() -> Self {
        let args: Vec<String> = std::env::args().collect();
        Self::from_args(&args)
    }

    /// Whether cases run at their full sizes: in full mode, and in list
    /// mode, which names the full-size ids.
    pub fn full_sizes(self) -> bool {
        matches!(self, Mode::Full | Mode::List)
    }
}

/// Whether the arguments of this process ask for a test run, read apart
/// from [`Mode`] so that a check can hold the mode to them.
pub fn arguments_ask_for_test() -> bool {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let has = |flag: &str| args.iter().any(|a| a == flag);
    !has("--list") && (!has("--bench") || has("--test"))
}

/// Hold the sizes to the arguments, read apart from the mode, before any
/// chart is built: a test run takes the small sizes only.
pub fn check_sizes(specs: &[Spec]) {
    let largest = specs.iter().map(|s| s.size).max().unwrap_or(0);
    if arguments_ask_for_test() {
        assert!(
            largest <= TEST_LARGEST,
            "check full_sizes_only_in_full_mode failed: a test run takes size {largest}, past {}",
            TEST_LARGEST
        );
    } else {
        assert_eq!(
            largest, FULL_LARGEST,
            "check full_sizes_only_in_full_mode failed: the largest size of a full run"
        );
    }
    println!("check full_sizes_only_in_full_mode ok");
}

/// Run each case once in each engine and check its facts: both engines
/// agree, then each case gives the facts its chart states.
pub fn check_facts(plan: &Plan, drivers: &mut BTreeMap<String, Driver>, env: &Env<'_>) {
    let mut seen: Vec<(String, &'static str, Facts)> = Vec::new();
    for case in &plan.cases {
        let key = case.spec.key();
        let interpreted = case
            .spec
            .engines
            .interpreter()
            .then(|| Interpreted::new(case, &plan.charts).facts(env));
        let generated = case.spec.engines.generated().then(|| {
            let label = &plan.charts[case.chart].label;
            drivers
                .get_mut(label)
                .unwrap_or_else(|| panic!("{key}: no driver of {label}"))
                .facts(&key)
        });
        if let (Some(i), Some(g)) = (&interpreted, &generated) {
            assert_eq!(
                i, g,
                "check both_engines_agree_on_every_case failed: {key}: the interpreter's facts, then the generated module's"
            );
        }
        seen.extend(interpreted.map(|f| (key.clone(), "interpreter", f)));
        seen.extend(generated.map(|f| (key.clone(), "generated", f)));
    }
    println!("check both_engines_agree_on_every_case ok");
    for (key, engine, facts) in &seen {
        let case = plan
            .cases
            .iter()
            .find(|c| &c.spec.key() == key)
            .expect("a case of the plan");
        assert!(
            facts.states(&case.spec.expect),
            "check every_case_states_its_facts failed: {key} on the {engine}: {facts}, the chart states {:?}",
            case.spec.expect
        );
    }
    println!("check every_case_states_its_facts ok");
}
