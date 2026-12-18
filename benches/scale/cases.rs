//! The cases of the step benchmarks: what each measures, on which chart,
//! from which configuration, at which sizes, and the facts its chart
//! states. A case that both engines run takes the same chart, the same
//! configuration and the same event in each.
//!
//! The interpreter's half of each case runs here, in the benchmark's own
//! process. Its work counters are compiled into its unit tests only, so no
//! case reads the interpreter's work; the generated half reports its work
//! through the counting driver (see `driver`).

use std::collections::BTreeMap;
use std::fmt;
use std::rc::Rc;

use scxml::interpret::{
    Available, Candidate, Configuration, Env, Event, Machine, Outcome, ReachLimits, Reachability,
    Snapshot, StepResult, Verdict, reachable,
};
use scxml::{CompactString, IrError, ResolvedChart, Statechart, TransitionId, parse_xml, resolve};

use crate::charts::{self, Chart};
use crate::mode::Mode;

/// The stride of the spread form: each iteration starts one stride further
/// round the ring, so that consecutive steps touch states far apart.
pub const STRIDE: usize = 7919;

/// The largest size any case takes in test mode.
pub const TEST_LARGEST: usize = 64;

/// The largest size any case takes at full size.
pub const FULL_LARGEST: usize = 5000;

/// The machines of the pool at full size, and in test mode.
const POOL_FULL: usize = 64;
const POOL_TEST: usize = 4;

/// Which engines run a case.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Engines {
    /// The interpreter and the generated module.
    Both,
    /// The interpreter alone: the call has no generated form.
    Interpreter,
    /// The generated module alone: the call has no interpreter form.
    Generated,
}

impl Engines {
    /// Whether the interpreter runs the case.
    pub fn interpreter(self) -> bool {
        matches!(self, Engines::Both | Engines::Interpreter)
    }

    /// Whether the generated module runs the case.
    pub fn generated(self) -> bool {
        matches!(self, Engines::Both | Engines::Generated)
    }
}

/// What a case does once per iteration, from its start configuration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Op {
    /// One step for the event given by name.
    Step,
    /// One step of the generated module for its typed event.
    StepTyped,
    /// One step, each iteration from the next start of a fixed stride.
    Spread,
    /// `begin`, then `resume` until the step ends.
    BeginResume,
    /// `fire` of the transition at a position of the table.
    Fire,
    /// `available` with every guard holding.
    Available,
    /// `candidates`.
    Candidates,
    /// The generated module's `Config::from_ids`.
    FromIds,
    /// The generated module's `Config::is_active`.
    IsActive,
    /// The generated module's `Event::from_name`.
    EventFromName,
    /// The interpreter's `snapshot`.
    Snapshot,
    /// The interpreter's `restore`, then one step.
    RestoreThenStep,
    /// `reachable` under the default limits.
    Reach,
    /// `resolve` of the parsed chart.
    Resolve,
    /// `Machine::try_new`, which runs the structural tier of the check
    /// only.
    TryNew,
    /// `ResolvedChart::check`, the full tier, which builds every stored
    /// entry set again and compares it.
    Check,
    /// One step of the next machine of a pool, each built apart, from the
    /// next start of the spread once every machine has stepped.
    Pool,
}

impl Op {
    /// The word the generated driver reads for the operation.
    pub fn word(self) -> &'static str {
        match self {
            Op::Step => "step",
            Op::StepTyped => "step_typed",
            Op::Spread => "spread",
            Op::BeginResume => "begin_resume",
            Op::Fire => "fire",
            Op::Available => "available",
            Op::Candidates => "candidates",
            Op::FromIds => "from_ids",
            Op::IsActive => "is_active",
            Op::EventFromName => "event_from_name",
            Op::Snapshot => "snapshot",
            Op::RestoreThenStep => "restore_then_step",
            Op::Reach => "reach",
            Op::Resolve => "resolve",
            Op::TryNew => "try_new",
            Op::Check => "check",
            Op::Pool => "pool",
        }
    }
}

/// The chart a case runs on, by shape and size.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Shape {
    Chain(usize),
    ChainEvents(usize),
    DelayedChain(usize),
    Wide(usize),
    WideFinal(usize),
    Settle(usize),
    QuietRaises(usize),
    LongRaises(usize, usize),
    LongIds(usize),
    Deep(usize),
    DeepHistory(usize),
    ManyRows(usize),
    PrefixRows(usize),
    OneTargetPerRegion(usize),
    Parallel(usize, usize),
    Example(&'static str),
}

impl Shape {
    /// The chart's label, the same as [`Chart::label`] of the chart built.
    pub fn label(&self) -> String {
        match self {
            Shape::Chain(n) => format!("chain_{n}"),
            Shape::ChainEvents(n) => format!("chain_events_{n}"),
            Shape::DelayedChain(n) => format!("delayed_chain_{n}"),
            Shape::Wide(k) => format!("wide_{k}"),
            Shape::WideFinal(k) => format!("wide_final_{k}"),
            Shape::Settle(l) => format!("settle_{l}"),
            Shape::QuietRaises(r) => format!("quiet_raises_{r}"),
            Shape::LongRaises(r, len) => format!("long_raises_{r}x{len}"),
            Shape::LongIds(len) => format!("long_ids_{len}"),
            Shape::Deep(d) => format!("deep_{d}"),
            Shape::DeepHistory(k) => format!("deep_history_{k}"),
            Shape::ManyRows(r) => format!("many_rows_{r}"),
            Shape::PrefixRows(r) => format!("prefix_rows_{r}"),
            Shape::OneTargetPerRegion(n) => format!("one_target_per_region_{n}"),
            Shape::Parallel(r, d) => format!("parallel_{r}x{d}"),
            Shape::Example(name) => (*name).to_string(),
        }
    }

    /// The chart.
    pub fn build(&self) -> Chart {
        match self {
            Shape::Chain(n) => charts::chain(*n),
            Shape::ChainEvents(n) => charts::chain_events(*n),
            Shape::DelayedChain(n) => charts::delayed_chain(*n),
            Shape::Wide(k) => charts::wide(*k),
            Shape::WideFinal(k) => charts::wide_final(*k),
            Shape::Settle(l) => charts::settle(*l),
            Shape::QuietRaises(r) => charts::quiet_raises(*r),
            Shape::LongRaises(r, len) => charts::long_raises(*r, *len),
            Shape::LongIds(len) => charts::long_ids(*len),
            Shape::Deep(d) => charts::deep(*d),
            Shape::DeepHistory(k) => charts::deep_history(*k),
            Shape::ManyRows(r) => charts::many_rows(*r),
            Shape::PrefixRows(r) => charts::prefix_rows(*r),
            Shape::OneTargetPerRegion(n) => charts::one_target_per_region(*n),
            Shape::Parallel(r, d) => charts::parallel(*r, *d),
            Shape::Example(name) => charts::example(name),
        }
    }
}

/// Where a case starts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Start {
    /// The chart's first configuration.
    Initial,
    /// The configuration after these events from the first one.
    After(Vec<String>),
    /// The configuration of these active ids, nothing recorded.
    Ids(Vec<String>),
    /// The `n` configurations of a ring of `n` states, one stride apart,
    /// the first one stride from `s0`.
    Spread(usize),
}

/// The facts a case's chart states: how many states are active after it,
/// how many actions it returns, and the outcome.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Expect {
    pub active: usize,
    pub actions: usize,
    pub outcome: String,
}

fn expect(active: usize, actions: usize, outcome: &str) -> Expect {
    Expect {
        active,
        actions,
        outcome: outcome.to_string(),
    }
}

/// One case, before its chart is built.
#[derive(Debug, Clone)]
pub struct Spec {
    /// The benchmark group.
    pub group: &'static str,
    /// The case's name within the group, without the engine.
    pub name: String,
    /// The size the id names.
    pub size: usize,
    pub engines: Engines,
    pub shape: Shape,
    pub op: Op,
    /// The event's name, the id asked, or the name looked up.
    pub arg: String,
    /// The transition's position for `fire`, or the machines of a pool.
    pub num: usize,
    pub start: Start,
    pub expect: Expect,
}

impl Spec {
    /// The case's key, the same for both engines: `group/name/size`.
    pub fn key(&self) -> String {
        format!("{}/{}/{}", self.group, self.name, self.size)
    }

    /// The benchmark id of the case on `engine` (`interpreter` or
    /// `generated`): `group/engine_name/size`.
    pub fn id(&self, engine: &str) -> String {
        format!("{}/{engine}_{}/{}", self.group, self.name, self.size)
    }
}

/// A case of `group` named `name` at `size`: both engines, from the
/// chart's first configuration, stating one active state, no action and
/// the outcome `taken` unless a builder method below says otherwise.
fn case(group: &'static str, name: impl Into<String>, size: usize, shape: Shape, op: Op) -> Spec {
    Spec {
        group,
        name: name.into(),
        size,
        engines: Engines::Both,
        shape,
        op,
        arg: String::new(),
        num: 0,
        start: Start::Initial,
        expect: expect(1, 0, "taken"),
    }
}

impl Spec {
    fn arg(mut self, arg: impl Into<String>) -> Self {
        self.arg = arg.into();
        self
    }

    fn from(mut self, start: Start) -> Self {
        self.start = start;
        self
    }

    fn only(mut self, engines: Engines) -> Self {
        self.engines = engines;
        self
    }

    fn num(mut self, num: usize) -> Self {
        self.num = num;
        self
    }

    fn stating(mut self, active: usize, actions: usize, outcome: &str) -> Self {
        self.expect = expect(active, actions, outcome);
        self
    }
}

/// Every case of `mode`, at its sizes: full sizes in full and list mode,
/// the small ones in test mode.
pub fn specs(mode: Mode) -> Vec<Spec> {
    use Engines::{Generated, Interpreter};
    let full = mode.full_sizes();
    let pick = |f: &[usize], t: &[usize]| if full { f.to_vec() } else { t.to_vec() };
    let mut out = Vec::new();

    // The step at each state count, hot and spread.
    for n in pick(&[5, 50, 500, 5000], &[5, 50]) {
        out.push(case("states", "chain", n, Shape::Chain(n), Op::Step).arg("next"));
    }
    for n in pick(&[5000], &[50]) {
        out.push(
            case("states", "chain_spread", n, Shape::Chain(n), Op::Spread)
                .arg("next")
                .from(Start::Spread(n)),
        );
    }
    // Wide parallel steps.
    for k in pick(&[1000, 3000], &[10]) {
        out.push(
            case("wide", "regions_move", k, Shape::Wide(k), Op::Step)
                .arg("go")
                .stating(2 * k + 1, 0, "taken"),
        );
        out.push(case("wide", "regions_finish", k, Shape::WideFinal(k), Op::Step).arg("go"));
    }
    // Guarded settles and quiet internal queues.
    for l in pick(&[50, 500], &[5]) {
        out.push(case("settle", "guarded_chain", l, Shape::Settle(l), Op::Step).arg("go"));
    }
    for r in pick(&[10, 100], &[5]) {
        out.push(
            case("settle", "quiet_raises", r, Shape::QuietRaises(r), Op::Step)
                .arg("go")
                .stating(1, r, "taken"),
        );
    }
    // Done events of long ids.
    for len in [13, 14, 25] {
        out.push(case("done_ids", "done_event", len, Shape::LongIds(len), Op::Step).arg("go"));
    }
    // Raised names of 24 bytes, which fit in an inline string, and of 25,
    // which do not; the size is the length of each name.
    let raises = if full { 100 } else { 5 };
    for len in [24, 25] {
        out.push(
            case(
                "raise_ids",
                "quiet_raises",
                len,
                Shape::LongRaises(raises, len),
                Op::Step,
            )
            .arg("go")
            .stating(1, raises, "taken"),
        );
    }
    // Depth and deep history.
    out.push(case("depth", "nested_exit", 64, Shape::Deep(64), Op::Step).arg("out"));
    for k in pick(&[100, 1000], &[10]) {
        out.push(
            case(
                "depth",
                "deep_history_restore",
                k,
                Shape::DeepHistory(k),
                Op::Step,
            )
            .arg("resume")
            .from(Start::After(vec!["pause".to_string()]))
            .stating(2 * k + 2, 0, "taken"),
        );
    }
    // Event matching: many rows, long dotted names, prefix matches.
    for r in pick(&[10, 100], &[10]) {
        out.push(
            case("matching", "rows_per_leaf", r, Shape::ManyRows(r), Op::Step)
                .arg(charts::row_event(r - 1)),
        );
        out.push(
            case("matching", "prefix_rows", r, Shape::PrefixRows(r), Op::Step)
                .arg(charts::prefix_event(r)),
        );
    }
    // The call surface.
    let n = if full { 500 } else { 10 };
    let k = if full { 1000 } else { 10 };
    let wide_active = 2 * k + 1;
    out.push(
        case(
            "calls",
            "begin_resume_chain",
            n,
            Shape::Chain(n),
            Op::BeginResume,
        )
        .arg("next"),
    );
    out.push(
        case(
            "calls",
            "begin_resume_wide",
            k,
            Shape::Wide(k),
            Op::BeginResume,
        )
        .arg("go")
        .stating(wide_active, 0, "taken"),
    );
    out.push(
        case(
            "calls",
            "fire_delayed_chain",
            n,
            Shape::DelayedChain(n),
            Op::Fire,
        )
        .num(n - 1)
        .from(Start::Ids(vec![format!("s{}", n - 1)])),
    );
    out.push(
        case(
            "calls",
            "available_chain",
            n,
            Shape::Chain(n),
            Op::Available,
        )
        .stating(1, 1, "holds_1"),
    );
    out.push(
        case("calls", "available_wide", k, Shape::Wide(k), Op::Available).stating(
            wide_active,
            k,
            &format!("holds_{k}"),
        ),
    );
    out.push(
        case(
            "calls",
            "candidates_chain",
            n,
            Shape::Chain(n),
            Op::Candidates,
        )
        .stating(1, 1, "listed"),
    );
    out.push(
        case(
            "calls",
            "candidates_wide",
            k,
            Shape::Wide(k),
            Op::Candidates,
        )
        .stating(wide_active, k, "listed"),
    );
    out.push(
        case("calls", "snapshot_chain", n, Shape::Chain(n), Op::Snapshot)
            .only(Interpreter)
            .stating(1, 0, "snapshot"),
    );
    out.push(
        case(
            "calls",
            "restore_then_step_chain",
            n,
            Shape::Chain(n),
            Op::RestoreThenStep,
        )
        .only(Interpreter)
        .arg("next"),
    );
    // Lookups of the generated module at thousands of arms.
    let n = if full { 5000 } else { 50 };
    let last = Start::Ids(vec![format!("s{}", n - 1)]);
    let event = format!("e{}", n - 1);
    out.push(
        case("lookups", "from_ids", n, Shape::Chain(n), Op::FromIds)
            .only(Generated)
            .from(last.clone())
            .stating(1, 0, "built"),
    );
    out.push(
        case("lookups", "is_active", n, Shape::Chain(n), Op::IsActive)
            .only(Generated)
            .arg(format!("s{}", n - 1))
            .from(last.clone())
            .stating(1, 0, "true"),
    );
    for (name, op) in [("step_named", Op::Step), ("step_typed", Op::StepTyped)] {
        out.push(
            case("lookups", name, n, Shape::ChainEvents(n), op)
                .only(Generated)
                .arg(event.clone())
                .from(last.clone()),
        );
    }
    out.push(
        case(
            "lookups",
            "event_from_name",
            n,
            Shape::ChainEvents(n),
            Op::EventFromName,
        )
        .only(Generated)
        .arg(event)
        .from(last)
        .stating(0, 0, "found"),
    );
    // Reachability; the size is the chart's state count.
    let history = Shape::Example("history_modes");
    out.push(
        case("reach", "reachable_history_modes", 10, history, Op::Reach)
            .only(Interpreter)
            .stating(0, 8, "complete"),
    );
    if full {
        out.push(
            case(
                "reach",
                "reachable_parallel_4x10",
                45,
                Shape::Parallel(4, 10),
                Op::Reach,
            )
            .only(Interpreter)
            .stating(0, 45, "complete"),
        );
        out.push(
            case(
                "reach",
                "reachable_chain",
                500,
                Shape::Chain(500),
                Op::Reach,
            )
            .only(Interpreter)
            .stating(0, 500, "complete"),
        );
    }
    // The entry set of a row naming one state in each region: `resolve`
    // builds it, and the full check of the resolved chart builds it again
    // to compare it with the stored one. `try_new` runs the structural
    // tier only, which reads no entry set, so it is the control that the
    // entry set's cost leaves out.
    for n in pick(&[500, 1000, 2000], &[10]) {
        let shape = Shape::OneTargetPerRegion(n);
        out.push(
            case("entry_rebuild", "resolve", n, shape.clone(), Op::Resolve)
                .only(Interpreter)
                .stating(0, 2 * n + 2, "resolved"),
        );
        out.push(
            case("entry_rebuild", "check", n, shape.clone(), Op::Check)
                .only(Interpreter)
                .stating(0, 2 * n + 2, "checked"),
        );
        out.push(
            case("entry_rebuild", "try_new", n, shape, Op::TryNew)
                .only(Interpreter)
                .stating(0, 2 * n + 2, "admitted"),
        );
    }
    // A pool of machines, each built apart, stepped in turn, each machine
    // from the next start of the spread over the ring: consecutive steps
    // read the tables of different machines at states far apart, and the
    // pool's every machine and start are paired before a pair repeats.
    let (n, machines) = if full {
        (500, POOL_FULL)
    } else {
        (10, POOL_TEST)
    };
    out.push(
        case(
            "pool",
            format!("machine_pool_{machines}"),
            n,
            Shape::Chain(n),
            Op::Pool,
        )
        .only(Interpreter)
        .arg("next")
        .num(machines)
        .from(Start::Spread(n)),
    );
    // The examples, for continuity with the targets measured before; the
    // size is the chart's state count.
    for (name, size, event, active) in [
        ("document_lifecycle", 5, "submit", 1),
        ("history_modes", 10, "assign", 3),
        ("parallel_checks", 14, "sanctions_hit", 5),
    ] {
        out.push(
            case(
                "examples",
                format!("step_{name}"),
                size,
                Shape::Example(name),
                Op::Step,
            )
            .arg(event)
            .stating(active, 0, "taken"),
        );
    }
    out
}

/// A configuration by ids: the active states in document order and each
/// history state's record.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ids {
    pub active: Vec<String>,
    pub history: Vec<(String, Vec<String>)>,
}

impl Ids {
    fn of(cfg: &Configuration) -> Self {
        Self {
            active: cfg.active.iter().map(ToString::to_string).collect(),
            history: cfg
                .history
                .iter()
                .map(|(h, r)| (h.to_string(), r.iter().map(ToString::to_string).collect()))
                .collect(),
        }
    }

    fn configuration(&self) -> Configuration {
        Configuration {
            active: self.active.iter().map(CompactString::from).collect(),
            history: self
                .history
                .iter()
                .map(|(h, r)| {
                    (
                        CompactString::from(h.as_str()),
                        r.iter().map(CompactString::from).collect(),
                    )
                })
                .collect::<BTreeMap<_, _>>(),
        }
    }
}

/// What a case did once: the active ids after it in document order, comma
/// joined (`-` for a call that keeps no configuration), the actions it
/// returned, and its outcome. Both engines give the same facts for the
/// same case.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Facts {
    pub active: String,
    pub actions: usize,
    pub outcome: String,
}

impl Facts {
    /// The facts of a line `active=.. actions=.. outcome=..`.
    pub fn parse(line: &str) -> Option<Self> {
        let mut words = line.split(' ');
        let active = words.next()?.strip_prefix("active=")?.to_string();
        let actions = words.next()?.strip_prefix("actions=")?.parse().ok()?;
        let outcome = words.next()?.strip_prefix("outcome=")?.to_string();
        words.next().is_none().then_some(Self {
            active,
            actions,
            outcome,
        })
    }

    /// The number of active ids.
    pub fn active_count(&self) -> usize {
        if self.active == "-" {
            0
        } else {
            self.active.split(',').count()
        }
    }

    /// The active ids as a count and a 64-bit FNV-1a hash of their joined
    /// text, short enough for a table row.
    pub fn active_digest(&self) -> String {
        format!(
            "{}:{:016x}",
            self.active_count(),
            fnv1a(self.active.as_bytes())
        )
    }

    /// Whether these are the facts `expect` states.
    pub fn states(&self, expect: &Expect) -> bool {
        self.active_count() == expect.active
            && self.actions == expect.actions
            && self.outcome == expect.outcome
    }
}

impl fmt::Display for Facts {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "active={} actions={} outcome={}",
            self.active, self.actions, self.outcome
        )
    }
}

/// The 64-bit FNV-1a hash of `bytes`.
pub fn fnv1a(bytes: &[u8]) -> u64 {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in bytes {
        hash ^= u64::from(b);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    hash
}

/// The word of an outcome, as both engines write it.
pub fn outcome_word(outcome: Outcome) -> &'static str {
    match outcome {
        Outcome::Taken => "taken",
        Outcome::NoTransition => "no_transition",
        Outcome::Halted => "halted",
    }
}

/// The full check of `chart`, the call the entry rebuild's `check` case
/// times.
pub fn checked(chart: &ResolvedChart) -> Result<(), IrError> {
    chart.check()
}

/// Hold each `check` case to the tier it is named for: its chart, with the
/// last state of one stored entry set left out, must be refused as a
/// derived field that differs from the one built again, which the
/// structural tier never compares.
pub fn check_full_tier(plan: &Plan) {
    for case in plan.cases.iter().filter(|c| c.spec.op == Op::Check) {
        let key = case.spec.key();
        let mut short = plan.charts[case.chart].ir.clone();
        let row = short
            .transitions
            .iter_mut()
            .find(|t| t.exit_entry.entry.len() > 1)
            .unwrap_or_else(|| panic!("{key}: no row of the chart enters two states"));
        row.exit_entry.entry.pop();
        let refusal = checked(&short);
        assert!(
            matches!(refusal, Err(IrError::DerivedMismatch { .. })),
            "check entry_rebuild_reaches_the_full_check failed: {key}: a stored entry set without its last state gives {refusal:?}"
        );
    }
    println!("check entry_rebuild_reaches_the_full_check ok");
}

/// A case with its chart built and its starts computed.
pub struct Case {
    pub spec: Spec,
    /// The position of its chart in [`Plan::charts`].
    pub chart: usize,
    /// The configurations it starts from, by ids; one, or the ring's for
    /// the spread form.
    pub starts: Vec<Ids>,
}

/// The cases of a run with their charts, each chart built once.
pub struct Plan {
    pub charts: Vec<Rc<Chart>>,
    pub cases: Vec<Case>,
}

impl Plan {
    /// The cases of `specs` with their charts built and their starts
    /// computed by the interpreter, so that both engines start from the same
    /// ids.
    pub fn build(specs: Vec<Spec>, env: &Env<'_>) -> Self {
        let mut charts: Vec<Rc<Chart>> = Vec::new();
        let mut cases = Vec::new();
        for spec in specs {
            let label = spec.shape.label();
            let chart = match charts.iter().position(|c| c.label == label) {
                Some(i) => i,
                None => {
                    charts.push(Rc::new(spec.shape.build()));
                    charts.len() - 1
                }
            };
            let starts = starts_of(&charts[chart].ir, &spec, env);
            cases.push(Case {
                spec,
                chart,
                starts,
            });
        }
        Self { charts, cases }
    }
}

fn starts_of(ir: &ResolvedChart, spec: &Spec, env: &Env<'_>) -> Vec<Ids> {
    let key = spec.key();
    let machine = Machine::try_new(ir).unwrap_or_else(|e| panic!("{key}: try_new refuses: {e}"));
    let initial = || {
        machine
            .initial(env)
            .unwrap_or_else(|e| panic!("{key}: the chart does not start: {e}"))
            .configuration
    };
    match &spec.start {
        Start::Initial => vec![Ids::of(&initial())],
        Start::After(events) => {
            let mut at = initial();
            for event in events {
                at = machine
                    .step(&at, &Event::new(event.as_str()), env)
                    .unwrap_or_else(|e| panic!("{key}: {event} does not step: {e}"))
                    .configuration;
            }
            vec![Ids::of(&at)]
        }
        Start::Ids(active) => vec![Ids {
            active: active.clone(),
            history: Vec::new(),
        }],
        Start::Spread(n) => (1..=*n)
            .map(|i| Ids {
                active: vec![format!("s{}", (i * STRIDE) % n)],
                history: Vec::new(),
            })
            .collect(),
    }
}

/// What the interpreter's half of a case returned once, kept whole so that
/// a measured iteration also drops it.
pub enum Out<'m> {
    Step(StepResult),
    Begin(Configuration, usize, Outcome),
    Rows(Vec<Available<'m>>),
    Listed(Vec<Candidate>),
    Snap(Snapshot),
    Reach(Reachability),
    Chart(ResolvedChart),
    Checked(Result<(), IrError>),
    Admitted(Result<Machine<&'m ResolvedChart>, IrError>),
}

/// The interpreter's half of a case, ready to run: its machine, its starts
/// and its event, built outside the measured loop.
pub struct Interpreted {
    key: String,
    op: Op,
    chart: Rc<Chart>,
    machine: Machine<Rc<ResolvedChart>>,
    starts: Vec<Configuration>,
    event: Event,
    transition: TransitionId,
    snapshot: Option<Snapshot>,
    parsed: Option<Statechart>,
    pool: Vec<Machine<ResolvedChart>>,
}

impl Interpreted {
    /// The interpreter's half of `case`, on `charts`.
    pub fn new(case: &Case, charts: &[Rc<Chart>]) -> Self {
        let key = case.spec.key();
        let chart = Rc::clone(&charts[case.chart]);
        let ir = Rc::new(chart.ir.clone());
        let machine = Machine::try_new(Rc::clone(&ir))
            .unwrap_or_else(|e| panic!("{key}: try_new refuses: {e}"));
        let starts: Vec<Configuration> = case.starts.iter().map(Ids::configuration).collect();
        let snapshot = matches!(case.spec.op, Op::Snapshot | Op::RestoreThenStep).then(|| {
            machine
                .snapshot(&starts[0])
                .unwrap_or_else(|e| panic!("{key}: snapshot refuses: {e}"))
        });
        let parsed = (case.spec.op == Op::Resolve).then(|| {
            parse_xml(&chart.xml).unwrap_or_else(|e| panic!("{key}: the chart does not parse: {e}"))
        });
        let pool = if case.spec.op == Op::Pool {
            (0..case.spec.num)
                .map(|_| {
                    let own = Shape::Chain(case.spec.size).build().ir;
                    Machine::try_new(own).unwrap_or_else(|e| panic!("{key}: try_new refuses: {e}"))
                })
                .collect()
        } else {
            Vec::new()
        };
        let num = u32::try_from(case.spec.num).expect("a transition position fits u32");
        Self {
            key,
            op: case.spec.op,
            chart,
            machine,
            starts,
            event: Event::new(case.spec.arg.as_str()),
            transition: TransitionId::new(num),
            snapshot,
            parsed,
            pool,
        }
    }

    /// The case's key.
    pub fn key(&self) -> &str {
        &self.key
    }

    /// Run the case once, iteration `i`, which picks the start of the
    /// spread form and the machine of a pool.
    pub fn run(&self, i: usize, env: &Env<'_>) -> Out<'_> {
        let at = &self.starts[i % self.starts.len()];
        let key = &self.key;
        let step = |machine: &Machine<Rc<ResolvedChart>>, at: &Configuration| {
            machine
                .step(at, &self.event, env)
                .unwrap_or_else(|e| panic!("{key}: the step refuses: {e}"))
        };
        match self.op {
            Op::Step | Op::Spread => Out::Step(step(&self.machine, at)),
            Op::BeginResume => {
                let mut micro = self
                    .machine
                    .begin(at, &self.event, env)
                    .unwrap_or_else(|e| panic!("{key}: begin refuses: {e}"));
                let outcome = micro.outcome();
                let mut actions = micro.actions().len();
                let mut last = micro.configuration().clone();
                while let Some(next) = self
                    .machine
                    .resume(micro, &[], env)
                    .unwrap_or_else(|e| panic!("{key}: resume refuses: {e}"))
                {
                    actions += next.actions().len();
                    last = next.configuration().clone();
                    micro = next;
                }
                Out::Begin(last, actions, outcome)
            }
            Op::Fire => Out::Step(
                self.machine
                    .fire(at, self.transition, env)
                    .unwrap_or_else(|e| panic!("{key}: fire refuses: {e}")),
            ),
            Op::Available => Out::Rows(
                self.machine
                    .available(at, env)
                    .unwrap_or_else(|e| panic!("{key}: available refuses: {e}")),
            ),
            Op::Candidates => Out::Listed(
                self.machine
                    .candidates(at)
                    .unwrap_or_else(|e| panic!("{key}: candidates refuses: {e}")),
            ),
            Op::Snapshot => Out::Snap(
                self.machine
                    .snapshot(at)
                    .unwrap_or_else(|e| panic!("{key}: snapshot refuses: {e}")),
            ),
            Op::RestoreThenStep => {
                let snapshot = self.snapshot.as_ref().expect("a snapshot taken");
                let restored = self
                    .machine
                    .restore(snapshot)
                    .unwrap_or_else(|e| panic!("{key}: restore refuses: {e}"));
                Out::Step(step(&self.machine, &restored))
            }
            Op::Reach => Out::Reach(reachable(&self.machine, &ReachLimits::default())),
            Op::Resolve => Out::Chart(
                resolve(self.parsed.as_ref().expect("a parsed chart"))
                    .unwrap_or_else(|e| panic!("{key}: resolve refuses: {e}")),
            ),
            Op::TryNew => Out::Admitted(Machine::try_new(&self.chart.ir)),
            Op::Check => Out::Checked(checked(&self.chart.ir)),
            Op::Pool => {
                let machine = &self.pool[i % self.pool.len()];
                let at = &self.starts[(i / self.pool.len()) % self.starts.len()];
                Out::Step(
                    machine
                        .step(at, &self.event, env)
                        .unwrap_or_else(|e| panic!("{key}: the step refuses: {e}")),
                )
            }
            Op::StepTyped | Op::FromIds | Op::IsActive | Op::EventFromName => {
                panic!("{key}: the interpreter has no form of {}", self.op.word())
            }
        }
    }

    /// The facts of one run of the case, iteration 0.
    pub fn facts(&self, env: &Env<'_>) -> Facts {
        let start = self.starts[0].active.join(",");
        let ids = |cfg: &Configuration| cfg.active.join(",");
        match self.run(0, env) {
            Out::Step(r) => Facts {
                active: ids(&r.configuration),
                actions: r.actions.len(),
                outcome: outcome_word(r.outcome).to_string(),
            },
            Out::Begin(cfg, actions, outcome) => Facts {
                active: ids(&cfg),
                actions,
                outcome: outcome_word(outcome).to_string(),
            },
            Out::Rows(rows) => Facts {
                active: start,
                actions: rows.len(),
                outcome: format!(
                    "holds_{}",
                    rows.iter().filter(|r| r.verdict == Verdict::Holds).count()
                ),
            },
            Out::Listed(rows) => Facts {
                active: start,
                actions: rows.len(),
                outcome: "listed".to_string(),
            },
            Out::Snap(snapshot) => Facts {
                active: snapshot.active.join(","),
                actions: 0,
                outcome: "snapshot".to_string(),
            },
            Out::Reach(reach) => Facts {
                active: "-".to_string(),
                actions: reach.states.len(),
                outcome: if reach.complete {
                    "complete"
                } else {
                    "incomplete"
                }
                .to_string(),
            },
            Out::Chart(ir) => Facts {
                active: "-".to_string(),
                actions: ir.states.len(),
                outcome: "resolved".to_string(),
            },
            Out::Checked(result) => Facts {
                active: "-".to_string(),
                actions: self.chart.states(),
                outcome: if result.is_ok() { "checked" } else { "refused" }.to_string(),
            },
            Out::Admitted(machine) => Facts {
                active: "-".to_string(),
                actions: self.chart.states(),
                outcome: if machine.is_ok() {
                    "admitted"
                } else {
                    "refused"
                }
                .to_string(),
            },
        }
    }
}
