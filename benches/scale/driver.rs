//! The generated half of the step benchmarks: the module `generate` writes
//! for a chart, compiled with a driver into a program of its own and spoken
//! to over its standard input and output, one line per request.
//!
//! - `facts <case>` answers `active=<ids> actions=<n> outcome=<word>`;
//! - `run <case> <iters>` runs the case `iters` times, each from the same
//!   start (the spread form takes the next start each time), and answers
//!   the nanoseconds of that loop alone;
//! - `count <case>` (the counting driver only) runs the case once after one
//!   warm run and answers `blocks=<n> work=<n>`: the blocks the run asked
//!   the allocator for and the work the module's hooks counted;
//! - `quit` ends it.
//!
//! The module and the driver are written under `CARGO_TARGET_TMPDIR`, in a
//! folder named by the benchmark target and by a 64-bit FNV-1a hash of the
//! module, the driver, the compiler flags and the compiler's version, so
//! that a second run of the same tree reuses the program and a changed
//! engine text builds a new one. Full mode compiles with the settings of
//! the bench profile (`opt-level=3`, 16 codegen units, no debug
//! information); test mode compiles without optimisation.
//!
//! The timing driver carries neither the counting allocator nor the filled
//! hooks, so what it measures is the module as `generate` writes it.

use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Output, Stdio};
use std::sync::mpsc::{Receiver, RecvTimeoutError, channel};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread;
use std::time::{Duration, Instant};

use scxml::codegen::{CodegenOptions, generate};

use crate::cases::{Case, Facts, Plan, fnv1a};
use crate::charts::Chart;
use crate::mode::Mode;

/// How long a driver may take to compile at full size and in test mode.
const FULL_COMPILE_DEADLINE: Duration = Duration::from_secs(600);
const TEST_COMPILE_DEADLINE: Duration = Duration::from_secs(300);

/// How long a driver may take to answer one request.
const REPLY_DEADLINE: Duration = Duration::from_secs(60);

/// Which driver is built.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Variant {
    /// The module as `generate` writes it, for timing.
    Timing,
    /// The module with its work hooks filled and a counting allocator in
    /// the driver.
    Counting,
}

/// The work hooks of a generated module, filled for the counting driver.
pub mod hooks {
    /// The statement each filled hook runs.
    pub const COUNT: &str = "WORK.fetch_add(1, std::sync::atomic::Ordering::Relaxed);";

    /// The hooks, each found by its name and the start of its parameters,
    /// so that a hook whose parameters change is still found: a conflict
    /// test of conflict removal, a row that selection reads, a state that
    /// the domain walk of a transition visits or an ancestor it steps over,
    /// a state that an exit set, a history record or a final-state test
    /// reads, and a verdict that `available` reads among those it has asked
    /// or an earlier row that holds which its shadow test reads.
    pub const PREFIXES: [&str; 5] = [
        "fn note_conflict_test(",
        "fn note_row(",
        "fn note_domain_step(",
        "fn note_exit_step(",
        "fn note_available_step(",
    ];

    /// `module` with the counting statement placed right after the first
    /// `{` that follows each hook, and the counter `WORK` added at its end;
    /// or, when a hook is not found exactly once, the count of each.
    pub fn fill(module: &str) -> Result<String, String> {
        let counts: Vec<usize> = PREFIXES.iter().map(|p| module.matches(p).count()).collect();
        if counts.iter().any(|&c| c != 1) {
            let found: Vec<String> = PREFIXES
                .iter()
                .zip(&counts)
                .map(|(p, c)| format!("`{p}` {c}"))
                .collect();
            return Err(format!(
                "the counting driver fills each work hook once; found {}",
                found.join(", ")
            ));
        }
        let mut out = module.to_string();
        for prefix in PREFIXES {
            let at = out.find(prefix).unwrap_or(out.len());
            let open = out[at..]
                .find('{')
                .map(|i| at + i + 1)
                .ok_or_else(|| format!("no body after `{prefix}`"))?;
            out.insert_str(open, COUNT);
        }
        let filled = out.matches(COUNT).count();
        if filled != PREFIXES.len() {
            return Err(format!(
                "the counting driver filled {filled} work hooks, not {}",
                PREFIXES.len()
            ));
        }
        out.push_str(
            "\n/// The work the filled hooks counted.\n\
             pub static WORK: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);\n",
        );
        Ok(out)
    }
}

/// The driver's text, before its table of cases and its counters.
const DRIVER: &str = r#"// A driver of one generated module for the step benchmarks: it reads one
// request per line on its standard input and answers one line.
mod chart;

use std::hint::black_box;
use std::io::{BufRead, Write};
use std::time::Instant;

use chart::{
    Available, Candidate, Config, Context, Event, Guard, Guards, Outcome, StepResult, Transition,
    Verdict,
};

type Start = (
    &'static [&'static str],
    &'static [(&'static str, &'static [&'static str])],
);

struct Spec {
    key: &'static str,
    op: &'static str,
    arg: &'static str,
    num: usize,
    starts: &'static [Start],
}

/// Guards and quorums that always hold.
struct Holding;

impl Guards for Holding {
    type Error = std::convert::Infallible;

    fn holds(&self, _guard: Guard, _cx: &Context<'_>) -> Result<bool, Self::Error> {
        Ok(true)
    }

    fn quorum_met(
        &self,
        _transition: Transition,
        _required: u32,
        _cx: &Context<'_>,
    ) -> Result<bool, Self::Error> {
        Ok(true)
    }
}

#[derive(Clone, Copy)]
enum Op {
    Step,
    StepTyped,
    BeginResume,
    Fire,
    Available,
    Candidates,
    FromIds,
    IsActive,
    EventFromName,
}

struct Prepared {
    spec: &'static Spec,
    op: Op,
    starts: Vec<Config>,
    event: Option<Event>,
    transition: Option<Transition>,
}

enum Out {
    Step(StepResult),
    Begin(Config, usize, Outcome),
    Built(Config),
    Answer(bool),
    Named(Option<Event>),
    Rows(Vec<Available>),
    Listed(Vec<Candidate>),
}

fn prepare(spec: &'static Spec) -> Prepared {
    let key = spec.key;
    let op = match spec.op {
        "step" | "spread" => Op::Step,
        "step_typed" => Op::StepTyped,
        "begin_resume" => Op::BeginResume,
        "fire" => Op::Fire,
        "available" => Op::Available,
        "candidates" => Op::Candidates,
        "from_ids" => Op::FromIds,
        "is_active" => Op::IsActive,
        "event_from_name" => Op::EventFromName,
        other => panic!("{key}: no generated form of {other}"),
    };
    let starts = spec
        .starts
        .iter()
        .map(|(active, history)| {
            Config::from_ids(active, history).unwrap_or_else(|e| panic!("{key}: {e}"))
        })
        .collect();
    Prepared {
        spec,
        op,
        starts,
        event: Event::from_name(spec.arg),
        transition: Transition::ALL.get(spec.num).copied(),
    }
}

fn exec(p: &Prepared, i: usize) -> Out {
    let g = &Holding;
    let key = p.spec.key;
    let at = &p.starts[i % p.starts.len()];
    match p.op {
        Op::Step => Out::Step(
            at.step_named(p.spec.arg, g)
                .unwrap_or_else(|e| panic!("{key}: {e}")),
        ),
        Op::StepTyped => {
            let event = p.event.unwrap_or_else(|| panic!("{key}: no such event"));
            Out::Step(at.step(event, g).unwrap_or_else(|e| panic!("{key}: {e}")))
        }
        Op::BeginResume => {
            let mut micro = at
                .begin(p.spec.arg, g)
                .unwrap_or_else(|e| panic!("{key}: {e}"));
            let outcome = micro.outcome();
            let mut actions = micro.actions().len();
            let mut last = micro.config().clone();
            while let Some(next) =
                Config::resume(micro, &[], g).unwrap_or_else(|e| panic!("{key}: {e}"))
            {
                actions += next.actions().len();
                last = next.config().clone();
                micro = next;
            }
            Out::Begin(last, actions, outcome)
        }
        Op::Fire => {
            let transition = p
                .transition
                .unwrap_or_else(|| panic!("{key}: no such transition"));
            Out::Step(at.fire(transition, g).unwrap_or_else(|e| panic!("{key}: {e}")))
        }
        Op::Available => Out::Rows(at.available(g).unwrap_or_else(|e| panic!("{key}: {e}"))),
        Op::Candidates => Out::Listed(at.candidates()),
        Op::FromIds => {
            let (active, history) = p.spec.starts[0];
            Out::Built(Config::from_ids(active, history).unwrap_or_else(|e| panic!("{key}: {e}")))
        }
        Op::IsActive => Out::Answer(at.is_active(p.spec.arg)),
        Op::EventFromName => Out::Named(Event::from_name(p.spec.arg)),
    }
}

fn word(outcome: Outcome) -> &'static str {
    match outcome {
        Outcome::Taken => "taken",
        Outcome::NoTransition => "no_transition",
        Outcome::Halted => "halted",
    }
}

fn facts(p: &Prepared) -> String {
    let start = || p.starts[0].active_ids().join(",");
    let (active, actions, outcome) = match exec(p, 0) {
        Out::Step(r) => (
            r.config.active_ids().join(","),
            r.actions.len(),
            word(r.outcome).to_string(),
        ),
        Out::Begin(config, actions, outcome) => (
            config.active_ids().join(","),
            actions,
            word(outcome).to_string(),
        ),
        Out::Built(config) => (config.active_ids().join(","), 0, "built".to_string()),
        Out::Answer(answer) => (start(), 0, answer.to_string()),
        Out::Named(event) => (
            "-".to_string(),
            0,
            if event.is_some() { "found" } else { "missing" }.to_string(),
        ),
        Out::Rows(rows) => {
            let holding = rows.iter().filter(|r| r.verdict == Verdict::Holds).count();
            (start(), rows.len(), format!("holds_{holding}"))
        }
        Out::Listed(rows) => (start(), rows.len(), "listed".to_string()),
    };
    format!("active={active} actions={actions} outcome={outcome}")
}

fn run(p: &Prepared, iters: u64) -> String {
    let started = Instant::now();
    for i in 0..iters {
        black_box(exec(black_box(p), i as usize));
    }
    started.elapsed().as_nanos().to_string()
}

fn count(p: &Prepared) -> String {
    drop(black_box(exec(p, 0)));
    let Some((blocks_before, work_before)) = counters() else {
        return "error this driver counts nothing".to_string();
    };
    let out = black_box(exec(p, 0));
    let (blocks_after, work_after) = counters().unwrap_or((0, 0));
    drop(out);
    format!(
        "blocks={} work={}",
        blocks_after - blocks_before,
        work_after - work_before
    )
}

fn main() {
    let prepared: Vec<Prepared> = CASES.iter().map(prepare).collect();
    let find = |key: &str| prepared.iter().find(|p| p.spec.key == key);
    let stdin = std::io::stdin();
    let mut stdout = std::io::stdout().lock();
    for line in stdin.lock().lines() {
        let line = line.expect("a request");
        let words: Vec<&str> = line.split(' ').collect();
        let reply = match words.as_slice() {
            ["quit"] => break,
            ["facts", key] => find(key).map(facts),
            ["run", key, iters] => iters
                .parse()
                .ok()
                .and_then(|iters| find(key).map(|p| run(p, iters))),
            ["count", key] => find(key).map(count),
            _ => None,
        }
        .unwrap_or_else(|| format!("error no answer to `{line}`"));
        writeln!(stdout, "{reply}").expect("a reply written");
        stdout.flush().expect("a reply sent");
    }
}
"#;

/// The counters of the timing driver: none.
const TIMING_TAIL: &str = r#"
fn counters() -> Option<(usize, usize)> {
    None
}
"#;

/// The counters of the counting driver: the blocks asked of the
/// allocator, and the work the module's filled hooks counted.
const COUNTING_TAIL: &str = r#"
mod counting {
    use std::alloc::{GlobalAlloc, Layout, System};
    use std::sync::atomic::{AtomicUsize, Ordering};

    pub static BLOCKS: AtomicUsize = AtomicUsize::new(0);

    pub struct Counting;

    // SAFETY: every call is passed on to the system allocator unchanged.
    unsafe impl GlobalAlloc for Counting {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            BLOCKS.fetch_add(1, Ordering::Relaxed);
            // SAFETY: the caller's contract for `alloc` is the system's.
            unsafe { System.alloc(layout) }
        }

        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            // SAFETY: the caller's contract for `dealloc` is the system's.
            unsafe { System.dealloc(ptr, layout) }
        }

        unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
            BLOCKS.fetch_add(1, Ordering::Relaxed);
            // SAFETY: the caller's contract for `realloc` is the system's.
            unsafe { System.realloc(ptr, layout, new_size) }
        }
    }

    #[global_allocator]
    static ALLOCATOR: Counting = Counting;
}

fn counters() -> Option<(usize, usize)> {
    use std::sync::atomic::Ordering;
    Some((
        counting::BLOCKS.load(Ordering::Relaxed),
        chart::WORK.load(Ordering::Relaxed),
    ))
}
"#;

/// The driver's table of the cases of one chart.
fn table(cases: &[&Case]) -> String {
    let mut out = String::from("\nconst CASES: &[Spec] = &[\n");
    for case in cases {
        let starts: Vec<String> = case
            .starts
            .iter()
            .map(|ids| {
                let history: Vec<String> = ids
                    .history
                    .iter()
                    .map(|(h, r)| format!("({h:?}, &{r:?})"))
                    .collect();
                format!("(&{:?}, &[{}])", ids.active, history.join(", "))
            })
            .collect();
        out.push_str(&format!(
            "    Spec {{ key: {:?}, op: {:?}, arg: {:?}, num: {}, starts: &[{}] }},\n",
            case.spec.key(),
            case.spec.op.word(),
            case.spec.arg,
            case.spec.num,
            starts.join(", ")
        ));
    }
    out.push_str("];\n");
    out
}

/// The output of `rustc -vV`, read once, from the package root so that its
/// toolchain file picks the compiler.
fn compiler_version() -> &'static str {
    static VERSION: OnceLock<String> = OnceLock::new();
    VERSION.get_or_init(|| {
        let out = rustc()
            .arg("-vV")
            .output()
            .unwrap_or_else(|e| panic!("rustc -vV does not run: {e}"));
        String::from_utf8_lossy(&out.stdout).into_owned()
    })
}

/// `rustc`, or the compiler `RUSTC` names, run from the package root.
fn rustc() -> Command {
    let mut command = Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()));
    command.current_dir(env!("CARGO_MANIFEST_DIR"));
    command
}

/// The compiler flags of `mode`: the bench profile's settings at full size,
/// no optimisation in test mode.
fn flags(mode: Mode) -> Vec<&'static str> {
    if mode == Mode::Full {
        vec![
            "--edition=2024",
            "-C",
            "opt-level=3",
            "-C",
            "codegen-units=16",
            "-C",
            "debuginfo=0",
        ]
    } else {
        vec!["--edition=2024", "-C", "opt-level=0"]
    }
}

/// A driver ready to start: where its program is, and how it came to be.
pub struct Built {
    /// The chart's label.
    pub label: String,
    pub variant: Variant,
    /// The program.
    pub exe: PathBuf,
    /// The seconds its compile took, or `None` when an earlier run's
    /// program was reused.
    pub seconds: Option<f64>,
}

/// One compile to make: the program, its folder and the files written.
struct Job {
    label: String,
    dir: PathBuf,
    exe: PathBuf,
    flags: Vec<&'static str>,
    deadline: Duration,
}

/// Write `contents` to `file` in `dir` under a temporary name, then rename
/// it into place, so that no reader sees it half written.
fn write_into(dir: &Path, file: &str, contents: &str) {
    let path = dir.join(file);
    let temp = dir.join(format!("{file}.{}.tmp", std::process::id()));
    std::fs::write(&temp, contents).unwrap_or_else(|e| panic!("{}: {e}", temp.display()));
    std::fs::rename(&temp, &path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
}

/// Run `command` to its end within `deadline`, its output drained by
/// threads; a child still running at the deadline is killed, and the error
/// names `what`.
fn output_within(command: &mut Command, what: &str, deadline: Duration) -> Result<Output, String> {
    let mut child = command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("{what} does not start: {e}"))?;
    let drain = |pipe: Option<Box<dyn std::io::Read + Send>>| {
        thread::spawn(move || {
            let mut bytes = Vec::new();
            if let Some(mut pipe) = pipe {
                let _ = pipe.read_to_end(&mut bytes);
            }
            bytes
        })
    };
    let stdout = drain(
        child
            .stdout
            .take()
            .map(|p| Box::new(p) as Box<dyn std::io::Read + Send>),
    );
    let stderr = drain(
        child
            .stderr
            .take()
            .map(|p| Box::new(p) as Box<dyn std::io::Read + Send>),
    );
    let child = Arc::new(Mutex::new(child));
    let (done, ended) = channel();
    let waited = Arc::clone(&child);
    thread::spawn(move || {
        loop {
            let status = waited.lock().map(|mut c| c.try_wait());
            match status {
                Ok(Ok(Some(status))) => {
                    let _ = done.send(Ok(status));
                    return;
                }
                Ok(Ok(None)) => thread::sleep(Duration::from_millis(10)),
                Ok(Err(e)) => {
                    let _ = done.send(Err(e.to_string()));
                    return;
                }
                Err(_) => {
                    let _ = done.send(Err("the child's lock is poisoned".to_string()));
                    return;
                }
            }
        }
    });
    let status = match ended.recv_timeout(deadline) {
        Ok(Ok(status)) => status,
        Ok(Err(e)) => return Err(format!("{what}: {e}")),
        Err(_) => {
            let killed = child.lock().map(|mut c| c.kill());
            return Err(format!(
                "{what} was killed at its deadline of {} s ({killed:?})",
                deadline.as_secs()
            ));
        }
    };
    Ok(Output {
        status,
        stdout: stdout.join().unwrap_or_default(),
        stderr: stderr.join().unwrap_or_default(),
    })
}

/// Compile `job`, or panic naming its chart with the compiler's errors.
fn compile(job: &Job) -> f64 {
    let started = Instant::now();
    let temp = job.dir.join(format!("driver.{}.tmp", std::process::id()));
    let what = format!("the driver of {}", job.label);
    let built = output_within(
        rustc()
            .args(&job.flags)
            .arg("-o")
            .arg(&temp)
            .arg(job.dir.join("main.rs")),
        &what,
        job.deadline,
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(
        built.status.success(),
        "{what} does not build:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    std::fs::rename(&temp, &job.exe).unwrap_or_else(|e| panic!("{}: {e}", job.exe.display()));
    started.elapsed().as_secs_f64()
}

/// The drivers of every chart that a generated case of `plan` runs on, for
/// the benchmark target `target`: written, and compiled where no earlier
/// run's program has the same key, several compiles at a time.
pub fn build_all(target: &str, plan: &Plan, variant: Variant, mode: Mode) -> Vec<Built> {
    let mut by_chart: BTreeMap<usize, Vec<&Case>> = BTreeMap::new();
    for case in plan.cases.iter().filter(|c| c.spec.engines.generated()) {
        by_chart.entry(case.chart).or_default().push(case);
    }
    let root = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(target);
    let flags = flags(mode);
    let deadline = if mode == Mode::Full {
        FULL_COMPILE_DEADLINE
    } else {
        TEST_COMPILE_DEADLINE
    };
    let mut built = Vec::new();
    let mut jobs = Vec::new();
    for (chart, cases) in by_chart {
        let chart: &Chart = &plan.charts[chart];
        let label = chart.label.clone();
        let mut module = generate(&chart.ir, &CodegenOptions::default())
            .unwrap_or_else(|e| panic!("{label}: generate refuses: {e}"));
        let tail = match variant {
            Variant::Timing => TIMING_TAIL,
            Variant::Counting => {
                module = hooks::fill(&module).unwrap_or_else(|e| panic!("{label}: {e}"));
                COUNTING_TAIL
            }
        };
        let main = format!("{DRIVER}{}{tail}", table(&cases));
        let mut keyed = format!("{module}\0{main}\0{}\0", flags.join(" ")).into_bytes();
        keyed.extend_from_slice(compiler_version().as_bytes());
        let dir = root.join(format!("{:016x}", fnv1a(&keyed)));
        let exe = dir.join(format!("driver{}", std::env::consts::EXE_SUFFIX));
        if exe.is_file() {
            built.push(Built {
                label,
                variant,
                exe,
                seconds: None,
            });
            continue;
        }
        std::fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
        write_into(&dir, "chart.rs", &module);
        write_into(&dir, "main.rs", &main);
        jobs.push(Job {
            label,
            dir,
            exe,
            flags: flags.clone(),
            deadline,
        });
    }
    let workers = thread::available_parallelism().map_or(2, |n| (n.get() / 2).clamp(1, 8));
    let queue = Mutex::new(jobs);
    let compiled = Mutex::new(Vec::new());
    thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let job = queue.lock().ok().and_then(|mut q| q.pop());
                    let Some(job) = job else { break };
                    let seconds = compile(&job);
                    if let Ok(mut done) = compiled.lock() {
                        done.push((job, seconds));
                    }
                }
            });
        }
    });
    for (job, seconds) in compiled.into_inner().unwrap_or_default() {
        built.push(Built {
            label: job.label,
            variant,
            exe: job.exe,
            seconds: Some(seconds),
        });
    }
    built.sort_by(|a, b| a.label.cmp(&b.label));
    for b in &built {
        match b.seconds {
            Some(s) => println!("driver {} {:?} compiled in {s:.2} s", b.label, b.variant),
            None => println!("driver {} {:?} reused", b.label, b.variant),
        }
    }
    built
}

/// A running driver.
pub struct Driver {
    label: String,
    child: Child,
    stdin: ChildStdin,
    lines: Receiver<String>,
}

impl Driver {
    /// Start the program of `built`.
    pub fn start(built: &Built) -> Self {
        let mut child = Command::new(&built.exe)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .unwrap_or_else(|e| panic!("the driver of {} does not start: {e}", built.label));
        let stdin = child.stdin.take().expect("the driver's input");
        let stdout = child.stdout.take().expect("the driver's output");
        let (send, lines) = channel();
        thread::spawn(move || {
            for line in BufReader::new(stdout).lines() {
                let Ok(line) = line else { break };
                if send.send(line).is_err() {
                    break;
                }
            }
        });
        Self {
            label: built.label.clone(),
            child,
            stdin,
            lines,
        }
    }

    /// The driver's answer to `request`, within the reply deadline; past
    /// it, the driver is killed and the case named.
    fn ask(&mut self, request: &str) -> String {
        let label = &self.label;
        writeln!(self.stdin, "{request}")
            .and_then(|()| self.stdin.flush())
            .unwrap_or_else(|e| panic!("{label}: `{request}` was not sent: {e}"));
        match self.lines.recv_timeout(REPLY_DEADLINE) {
            Ok(line) if line.starts_with("error ") => panic!("{label}: {line}"),
            Ok(line) => line,
            Err(RecvTimeoutError::Timeout) => {
                let _ = self.child.kill();
                panic!(
                    "{label}: no answer to `{request}` within {} s; the driver was killed",
                    REPLY_DEADLINE.as_secs()
                )
            }
            Err(RecvTimeoutError::Disconnected) => {
                panic!("{label}: the driver ended before it answered `{request}`")
            }
        }
    }

    /// The facts of one run of the case `key`.
    pub fn facts(&mut self, key: &str) -> Facts {
        let line = self.ask(&format!("facts {key}"));
        Facts::parse(&line).unwrap_or_else(|| panic!("{}: {key}: no facts in `{line}`", self.label))
    }

    /// The time of `iters` runs of the case `key`, measured by the driver.
    pub fn run(&mut self, key: &str, iters: u64) -> Duration {
        let line = self.ask(&format!("run {key} {iters}"));
        let nanos: u64 = line
            .parse()
            .unwrap_or_else(|e| panic!("{}: {key}: `{line}` is no time: {e}", self.label));
        Duration::from_nanos(nanos)
    }

    /// The blocks and the work of one run of the case `key`, after one warm
    /// run; the counting driver only.
    pub fn count(&mut self, key: &str) -> (usize, usize) {
        let line = self.ask(&format!("count {key}"));
        let field = |name: &str| {
            line.split(' ')
                .find_map(|w| w.strip_prefix(name))
                .and_then(|n| n.parse().ok())
                .unwrap_or_else(|| panic!("{}: {key}: no {name} in `{line}`", self.label))
        };
        (field("blocks="), field("work="))
    }
}

impl Drop for Driver {
    fn drop(&mut self) {
        let _ = writeln!(self.stdin, "quit").and_then(|()| self.stdin.flush());
        let started = Instant::now();
        while started.elapsed() < Duration::from_secs(5) {
            if let Ok(Some(_)) = self.child.try_wait() {
                return;
            }
            thread::sleep(Duration::from_millis(10));
        }
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Every driver of `plan` started, by the label of its chart.
pub fn start_all(
    target: &str,
    plan: &Plan,
    variant: Variant,
    mode: Mode,
) -> BTreeMap<String, Driver> {
    build_all(target, plan, variant, mode)
        .iter()
        .map(|b| (b.label.clone(), Driver::start(b)))
        .collect()
}
