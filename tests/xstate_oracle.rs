//! The XState bridge judged by XState itself.
//!
//! These tests run machines in a pinned copy of XState through the runner in
//! `tools/xstate-oracle` (see its README). They run only when the
//! environment variable `SCXML_XSTATE_ORACLE` names a JavaScript runtime and
//! the oracle's folder as a path list (`node:tools/xstate-oracle` on Unix,
//! `node;tools\xstate-oracle` on Windows; a relative folder is read from the
//! crate's root), and are skipped with a printed reason otherwise. They never
//! install or download anything: `scripts/xstate-oracle.sh` sets the variable
//! once the oracle is installed. The oracle's recorded cases are read from
//! that folder: no test reads `tools/`, which the package leaves out.
//!
//! `round_trip_through_xstate`: for each machine M that the strict importer
//! accepts (the oracle's recorded cases, the example files and machines from
//! a seeded generator), M is imported and exported again to M', both are run
//! over the same event sequences, and the active states and the actions run
//! must agree at every step. States are compared by their id in the chart:
//! the importer names a state by its key, or by the keys of its path joined
//! by `.` when the key names more than one state, and the exporter writes
//! that id as the key.
//!
//! The first set also holds the named machines: one machine for one form
//! each, with what the bridge must do with it. A form to be carried must be
//! accepted and run alike; a form to be refused must be refused under the
//! name given. Some are written here, the others are kept as data in
//! `tests/xstate_named`.
//!
//! `round_trip_of_the_second_set`: the same comparison over a second set of
//! generated machines, from the seeds of [`SECOND_SET_SEEDS`]. The list was
//! fixed before the bridge was changed against what the first set showed, so
//! the second set judges those changes on machines they were not made for.
//!
//! `round_trip_of_the_seeds_named`: the same comparison over machines from
//! seeds given at run time, so that a fresh set costs no change of code. Its
//! machines are the widest the generator makes (see `generate`). It
//! runs when the environment variable `SCXML_XSTATE_ORACLE_SEEDS` is set
//! beside the first one, to the number of machines per seed, a colon, and
//! the seeds in hexadecimal with commas between them
//! (`100:62c0c15cbccac7e5,70753575fc95f5fd`), and is skipped otherwise.
//!
//! `documented_differences`: each difference the bridge's rustdoc states
//! for a machine it accepts is run, and shown exactly as stated.
//!
//! With the feature `interpret`, the round trip also runs, for each machine
//! it compares, the chart the strict importer read in the crate's own
//! interpreter over the same sequences, beside XState's run of the machine:
//! the same steps, each with the status, the active states by chart id and
//! the actions run, each action in the form XState's stand-in records the
//! action the exporter writes for it. Each sequence agrees at every step,
//! ends in an error in both runs, or differs first at a step that shows a
//! difference the comparison states with its reason (`beside::STATED`);
//! any other difference fails the test, with its machine, its events and
//! both steps in the report.
//!
//! The strict importer refuses three forms where XState departs from the
//! Recommendation and the lenient importers read them (the bridge's
//! rustdoc states each). A machine the strict importer refuses for one of
//! them is not left out: the round trip reads it through the lenient
//! importer and compares it as every other, and each of its sequences must
//! agree, end in an error in both runs, or differ first at a step that
//! shows the stated difference of a departure, checked on the step
//! (`beside::STATED`). The report counts these machines by refusal and
//! their sequences by what each showed.
//!
//! `the_interpreter_answers_each_case_filed_for_it` runs the interpreter on
//! the charts of the cases filed for it, copied under
//! `tests/xstate_interpreter` with XState's recorded runs, and needs no
//! runtime; `the_cases_filed_for_the_interpreter_are_the_oracles` checks the
//! copies against the oracle's cases when the oracle is named.

#![cfg(feature = "xstate")]

use std::collections::{BTreeMap, BTreeSet};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::mpsc;
use std::time::Duration;

use scxml::parse::sanitize::InputLimits;
use scxml::xstate::{parse_xstate, parse_xstate_untrusted, to_xstate};
use serde_json::{Value, json};

const VAR: &str = "SCXML_XSTATE_ORACLE";
/// Names seeds for `round_trip_of_the_seeds_named`: the number of machines
/// per seed, a colon, and the seeds in hexadecimal with commas between them.
const SEEDS_VAR: &str = "SCXML_XSTATE_ORACLE_SEEDS";
const TIMEOUT: Duration = Duration::from_secs(120);

/// The seed of the first set of generated machines, and their number.
const FIRST_SET_SEED: u64 = 0x05EE_D0F0_AC1E;
/// Machines of each kind, plain and wide (see `generate`).
const FIRST_SET_MACHINES: usize = 400;

/// The seeds of the second set of generated machines, each the start of one
/// stream of [`SECOND_SET_MACHINES_PER_SEED`] machines: 2,000 machines in
/// all. The seeds were drawn from the system's random source and are never
/// changed: a difference a machine of this set shows is a defect of the
/// bridge, fixed there.
const SECOND_SET_SEEDS: [u64; 20] = [
    0x62C0_C15C_BCCA_C7E5,
    0x7075_3575_FC95_F5FD,
    0x2E07_E7A1_EB07_8435,
    0xE985_43C5_D551_B3C4,
    0x4904_B973_D7CD_734A,
    0xB876_4F40_52B6_BC5E,
    0x74BD_B768_640E_5668,
    0x3532_1A9E_C29E_94AA,
    0x1A64_4D31_0426_E1E0,
    0xAA2C_01A2_7064_97C2,
    0xBF04_B568_EE76_3F86,
    0x92A3_2BBE_1CC6_1E37,
    0x4E79_4621_7B6F_28AC,
    0xDE57_9124_F29A_261E,
    0xF3FA_F8A6_8336_7EDE,
    0x931A_3658_CF96_A422,
    0x9FD5_D464_6BDB_8B73,
    0x242E_B308_8C3C_A167,
    0xA90D_A9C7_2F25_B5DA,
    0x1F9F_2203_98BA_7965,
];
const SECOND_SET_MACHINES_PER_SEED: usize = 100;

/// How many machines run in XState at one time.
const WORKERS: usize = 6;

/// The refusals of the strict importer for a form where XState departs from
/// the Recommendation and the lenient importers read it.
const DEPARTURES: [&str; 3] = [
    "XStateMismatch::EventlessOrder",
    "XStateMismatch::RegionInitial",
    "XStateMismatch::RestoredInitial",
];

/// The departure a refusal of the strict importer names, if it names one.
fn departure(err: &scxml::ScxmlError) -> Option<&'static str> {
    let name = refusal_name(err);
    DEPARTURES.iter().copied().find(|d| *d == name)
}

/// The departure the strict importer refuses `text` for, if any.
#[cfg(feature = "interpret")]
fn departure_of(text: &str) -> Option<&'static str> {
    parse_xstate_untrusted(text, &InputLimits::default())
        .err()
        .and_then(|e| departure(&e))
}

// ---------------------------------------------------------------------------
// The oracle

/// The runtime and the folder named by the environment variable.
struct Oracle {
    runtime: PathBuf,
    folder: PathBuf,
}

impl Oracle {
    fn from_env() -> Result<Oracle, String> {
        let value = std::env::var_os(VAR).ok_or_else(|| format!("{VAR} is not set"))?;
        let mut parts = std::env::split_paths(&value);
        let runtime = parts
            .next()
            .filter(|p| !p.as_os_str().is_empty())
            .ok_or_else(|| format!("{VAR} names no runtime"))?;
        let folder = parts
            .next()
            .filter(|p| !p.as_os_str().is_empty())
            .ok_or_else(|| format!("{VAR} names no oracle folder"))?;
        if parts.next().is_some() {
            return Err(format!("{VAR} holds more than a runtime and a folder"));
        }
        let folder = if folder.is_relative() {
            Path::new(env!("CARGO_MANIFEST_DIR")).join(folder)
        } else {
            folder
        };
        if !folder.join("run.mjs").is_file() {
            return Err(format!("{} holds no run.mjs", folder.display()));
        }
        if !folder.join("node_modules/xstate/package.json").is_file() {
            return Err(format!(
                "XState is not installed in {} (see its README)",
                folder.display()
            ));
        }
        Ok(Oracle { runtime, folder })
    }

    /// Run the inputs (one JSON object each, on one line), one output per
    /// input, in order.
    fn run(&self, inputs: &[String]) -> Vec<Value> {
        self.try_run(inputs).unwrap_or_else(|e| panic!("{e}"))
    }

    /// As [`Oracle::run`], with a failure of the runtime as an error.
    fn try_run(&self, inputs: &[String]) -> Result<Vec<Value>, String> {
        let mut text = String::new();
        for (i, input) in inputs.iter().enumerate() {
            let rest = input.strip_prefix('{').expect("an input is a JSON object");
            text.push_str(&format!("{{\"id\":{i},{rest}\n"));
        }
        let mut child = Command::new(&self.runtime)
            .arg(self.folder.join("run.mjs"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap_or_else(|e| panic!("cannot start {}: {e}", self.runtime.display()));
        let mut stdin = child.stdin.take().unwrap();
        let writer = std::thread::spawn(move || stdin.write_all(text.as_bytes()));
        let mut stdout = child.stdout.take().unwrap();
        let (send, receive) = mpsc::channel();
        std::thread::spawn(move || {
            let mut out = String::new();
            let result = stdout.read_to_string(&mut out).map(|_| out);
            let _ = send.send(result);
        });
        let out = match receive.recv_timeout(TIMEOUT) {
            Ok(result) => result.map_err(|e| format!("reading the oracle's output: {e}")),
            Err(_) => {
                let _ = child.kill();
                Err(format!("the oracle ran longer than {TIMEOUT:?}"))
            }
        };
        let status = child.wait().unwrap();
        let out = out?;
        let written = writer.join().unwrap();
        let mut err = String::new();
        if let Some(mut stderr) = child.stderr.take() {
            let _ = stderr.read_to_string(&mut err);
        }
        if !status.success() {
            let tail: String = err.lines().rev().take(5).collect::<Vec<_>>().join(" | ");
            return Err(format!("the oracle failed ({status}): {tail}"));
        }
        written.map_err(|e| format!("writing the oracle's input: {e}"))?;
        let mut outputs: Vec<Value> = out
            .lines()
            .map(|l| serde_json::from_str(l).expect("an output line is JSON"))
            .collect();
        if outputs.len() != inputs.len() {
            return Err(format!(
                "{} outputs for {} inputs: {err}",
                outputs.len(),
                inputs.len()
            ));
        }
        outputs.sort_by_key(|o| o["id"].as_u64().unwrap());
        Ok(outputs)
    }
}

fn oracle_or_skip(test: &str) -> Option<Oracle> {
    match Oracle::from_env() {
        Ok(oracle) => Some(oracle),
        Err(reason) => {
            println!("{test} skipped: {reason}");
            None
        }
    }
}

// ---------------------------------------------------------------------------
// Runs, by chart id

/// One step of a run: the status, the active states by chart id (the
/// machine's root left out) and the actions run during the step.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Step {
    status: String,
    states: BTreeSet<String>,
    actions: Vec<Value>,
    error: bool,
}

/// A run: `Err` when the machine is refused at `createMachine` or start.
type Run = Result<Vec<Step>, String>;

/// The oracle's outputs for the inputs of one machine, or why it failed.
type Outcome = Result<Vec<Value>, String>;

/// How a node's key path becomes a chart id.
trait Naming {
    fn chart_id(&self, path: &[String]) -> String;
    /// Whether the path is left out of the states compared.
    fn hidden(&self, _path: &[String]) -> bool {
        false
    }
}

/// The importer's naming of an XState machine: the key, or the keys of the
/// path joined by `.` when the key names more than one node.
struct ImportNaming {
    count: BTreeMap<String, usize>,
}

impl ImportNaming {
    fn of(machine: &Value) -> Self {
        fn walk(node: &Value, count: &mut BTreeMap<String, usize>) {
            if let Some(states) = node.get("states").and_then(Value::as_object) {
                for (key, child) in states {
                    *count.entry(key.clone()).or_default() += 1;
                    walk(child, count);
                }
            }
        }
        let mut count = BTreeMap::new();
        walk(machine, &mut count);
        ImportNaming { count }
    }
}

impl Naming for ImportNaming {
    fn chart_id(&self, path: &[String]) -> String {
        let key = path.last().unwrap();
        if self.count.get(key).copied() == Some(1) {
            key.clone()
        } else {
            path.join(".")
        }
    }
}

/// The exporter's naming: every key is a chart id.
struct ExportNaming;

impl Naming for ExportNaming {
    fn chart_id(&self, path: &[String]) -> String {
        path.last().unwrap().clone()
    }
}

/// The exporter's naming of the export of a machine with keys of its own,
/// which the importer read through one state above the machine's states:
/// that state, the key given, is the one more level of the export's
/// configuration, and is left out of the comparison.
struct ExportBelow<'a>(Option<&'a str>);

impl Naming for ExportBelow<'_> {
    fn chart_id(&self, path: &[String]) -> String {
        path.last().unwrap().clone()
    }

    fn hidden(&self, path: &[String]) -> bool {
        matches!((self.0, path), (Some(level), [only]) if only == level)
    }
}

/// The key of the state the importer reads a machine's own keys through,
/// when the machine has them: its id, or `(machine)`.
fn own_level(machine: &Value) -> Option<String> {
    let holds = |key: &str| match machine.get(key) {
        None | Some(Value::Null) => false,
        Some(Value::String(t)) => !t.is_empty(),
        Some(Value::Array(a)) => !a.is_empty(),
        Some(Value::Object(o)) => !o.is_empty(),
        Some(_) => true,
    };
    let own = ["entry", "exit", "on", "after", "always"]
        .iter()
        .any(|k| holds(k))
        || machine.get("type").and_then(Value::as_str) == Some("parallel")
        || machine
            .get("initial")
            .and_then(|i| i.get("actions"))
            .and_then(Value::as_array)
            .is_some_and(|a| !a.is_empty());
    own.then(|| {
        machine
            .get("id")
            .and_then(Value::as_str)
            .filter(|id| !id.is_empty())
            .unwrap_or("(machine)")
            .to_string()
    })
}

fn to_run(output: &Value, naming: &dyn Naming) -> Run {
    if let Some(error) = output.get("error") {
        return Err(error.as_str().unwrap_or_default().to_string());
    }
    Ok(output["steps"]
        .as_array()
        .unwrap()
        .iter()
        .map(|s| Step {
            status: s["status"].as_str().unwrap().to_string(),
            states: s["paths"]
                .as_array()
                .unwrap()
                .iter()
                .map(|p| {
                    p.as_array()
                        .unwrap()
                        .iter()
                        .map(|k| k.as_str().unwrap().to_string())
                        .collect::<Vec<_>>()
                })
                .filter(|p| !p.is_empty() && !naming.hidden(p))
                .map(|p| naming.chart_id(&p))
                .collect(),
            actions: s["actions"].as_array().unwrap().clone(),
            error: s.get("error").is_some(),
        })
        .collect())
}

/// The input line for one run of a machine given as one line of JSON text,
/// which keeps its key order (a `serde_json::Value` here sorts keys).
fn input(machine: &str, sequence: &Sequence) -> String {
    format!(
        "{{\"machine\":{machine},\"events\":{},\"guards\":{},\"paths\":true}}",
        Value::Array(sequence.events.clone()),
        sequence.guards
    )
}

#[derive(Debug, Clone)]
struct Sequence {
    events: Vec<Value>,
    guards: Value,
}

/// The first step at which two runs differ, if any.
fn first_difference(a: &Run, b: &Run) -> Option<usize> {
    match (a, b) {
        (Err(_), Err(_)) => None,
        (Ok(_), Err(_)) | (Err(_), Ok(_)) => Some(0),
        (Ok(a), Ok(b)) => a.iter().zip(b).position(|(x, y)| x != y),
    }
}

// ---------------------------------------------------------------------------
// A seeded generator

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        // xorshift64*
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn chance(&mut self, percent: u64) -> bool {
        self.next() % 100 < percent
    }
    fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len())]
    }
}

/// How much of the generator a machine draws from (see `generate`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Width {
    Plain,
    Wide,
    Widest,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Atomic,
    Compound,
    Parallel,
    Final,
    History(bool),
}

/// The property names of `Object.prototype` (ECMA-262, 20.1.3 and Annex
/// B.2.2).
const PROTOTYPE_NAMES: [&str; 12] = [
    "constructor",
    "hasOwnProperty",
    "isPrototypeOf",
    "propertyIsEnumerable",
    "toLocaleString",
    "toString",
    "valueOf",
    "__proto__",
    "__defineGetter__",
    "__defineSetter__",
    "__lookupGetter__",
    "__lookupSetter__",
];

struct GenNode {
    key: String,
    /// An id of its own, when the machine gives the node one.
    id: Option<String>,
    kind: Kind,
    parent: Option<usize>,
    children: Vec<usize>,
}

// One machine takes its keys from one list: XState and SCXML read an exact
// key beside a wildcard key otherwise, and the strict importer refuses that.
const EXACT_KEYS: &[&str] = &["a", "b", "c", "d"];
const WILDCARD_KEYS: &[&str] = &["a.*", "b.*", "a.b.*", "c.*"];
const DELAYS: &[u64] = &[100, 250];
// Keys several states of one wide machine may share, under different
// parents, and the delays of a wide machine as written: plain, and with
// leading zeros.
const SHARED_KEYS: &[&str] = &["k0", "k1", "k2"];
const WIDE_DELAYS: &[(u64, &str)] = &[
    (100, "100"),
    (100, "0100"),
    (250, "250"),
    (250, "0250"),
    (400, "400"),
    (400, "0400"),
];

/// One form a wide machine may hold besides the forms every wide machine
/// draws from. Most are refused by the strict importer by name; the rest
/// are carried.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Spice {
    None,
    /// A node id that is `*` or ends in `.*`.
    WildcardId,
    /// A state key that is `*` or ends in `.*`.
    WildcardKey,
    /// A node id with a `*` that is literal text.
    StarInId,
    EmptyKey,
    EmptyInitial,
    HistoryTargetNull,
    HistoryTargetEmpty,
    /// A property name of Object.prototype as the key of a state, of a
    /// history node, as a node id, as a history node's id, as an event key.
    PrototypeKey,
    PrototypeHistoryKey,
    PrototypeId,
    PrototypeHistoryId,
    PrototypeEvent,
    /// An after key that is a number and not digits.
    FractionDelay,
    /// Two after keys of one duration.
    SameDelay,
    /// A string as an item of an after array.
    StringInAfter,
    /// A parallel state among the targets, after and before a state below
    /// it, and two targets in one compound state.
    ParallelLast,
    ParallelFirst,
    TwoInOne,
}

const SPICES: &[Spice] = &[
    Spice::WildcardId,
    Spice::WildcardKey,
    Spice::StarInId,
    Spice::StarInId,
    Spice::EmptyKey,
    Spice::EmptyInitial,
    Spice::HistoryTargetNull,
    Spice::HistoryTargetEmpty,
    Spice::HistoryTargetEmpty,
    Spice::PrototypeKey,
    Spice::PrototypeKey,
    Spice::PrototypeKey,
    Spice::PrototypeHistoryKey,
    Spice::PrototypeId,
    Spice::PrototypeId,
    Spice::PrototypeHistoryId,
    Spice::PrototypeEvent,
    Spice::PrototypeEvent,
    Spice::FractionDelay,
    Spice::SameDelay,
    Spice::StringInAfter,
    Spice::ParallelLast,
    Spice::ParallelLast,
    Spice::ParallelLast,
    Spice::ParallelFirst,
    Spice::TwoInOne,
];

/// A reference to a node by id that XState resolves from any source: `#`
/// and the id, each `.` and `\` of it escaped by a `\`.
fn id_reference(id: &str) -> String {
    let mut out = String::from("#");
    for ch in id.chars() {
        if ch == '.' || ch == '\\' {
            out.push('\\');
        }
        out.push(ch);
    }
    out
}

/// An action of SCXML in the reserved form, as the exporter writes it, so
/// that XState hands a machine and its export the same params: a raise or a
/// log, an if whose branches (an elseif and an else among them) hold
/// actions nested up to `depth` more levels, or a foreach with a body.
fn reserved_action(rng: &mut Rng, depth: usize) -> Value {
    fn nested(rng: &mut Rng, depth: usize) -> Vec<Value> {
        (0..rng.below(3))
            .map(|_| reserved_action(rng, depth - 1))
            .collect()
    }
    let kind = if depth == 0 {
        rng.below(2)
    } else {
        rng.below(4)
    };
    match kind {
        0 => json!({ "type": "scxml.raise", "params": { "event": format!("r{}", rng.below(3)) } }),
        1 => {
            json!({ "type": "scxml.log", "params": { "label": "l", "expr": format!("x{}", rng.below(3)) } })
        }
        2 => {
            let mut branches = vec![json!({ "cond": "c0", "actions": nested(rng, depth) })];
            if rng.chance(50) {
                branches.push(json!({ "cond": "c1", "actions": nested(rng, depth) }));
            }
            if rng.chance(50) {
                branches.push(json!({ "actions": nested(rng, depth) }));
            }
            json!({ "type": "scxml.if", "params": { "branches": branches } })
        }
        _ => {
            let mut params =
                json!({ "array": "xs", "item": "x", "actions": [reserved_action(rng, depth - 1)] });
            if rng.chance(50) {
                params["index"] = json!("i");
            }
            json!({ "type": "scxml.foreach", "params": params })
        }
    }
}

/// An invocation in the reserved form, as the exporter writes it, some with
/// a finalize of reserved actions.
fn reserved_invoke(rng: &mut Rng) -> Value {
    let mut params = json!({ "src": format!("child{}", rng.below(2)) });
    if rng.chance(50) {
        params["finalize"] = json!([reserved_action(rng, 1)]);
    }
    json!({ "type": "scxml.invoke", "params": params })
}

/// A machine over nesting, parallel regions, history, guards, eventless and
/// delayed transitions, wildcard keys and several keys per node. Every state
/// can be reached and every state that is not final has a transition.
///
/// The plain machine has a key of its own for every state, and in every
/// array of transitions a guard on every item but the last. The wide
/// machine also has: keys shared by states under different parents; ids of
/// their own on some nodes; arrays under `on`, `after`, `always` and
/// `onDone` with the item without a guard in any position, and under `on`,
/// `always` and `onDone` with a string as an item; after keys with leading
/// zeros and two delays on one state; and at most one [`Spice`]. A wide
/// machine also takes a target only where the strict importer reads the
/// transition (not across the regions of a parallel state, and into a
/// history state from inside its parent only with `reenter`), so that
/// machines with parallel states are compared and not all refused. The
/// plain machine of a seed is the machine the generator made before it was
/// widened. The widest machine also puts the item without a guard of an
/// `always` or `onDone` array before the guarded one, gives some actions
/// params, writes the missing default of some history states as the empty
/// string, holds actions of SCXML in the reserved form (ifs and foreaches
/// nesting others, invocations last in an entry list), gives some initials
/// actions, and gives some machines keys of their own, among them the
/// parallel type: only the seeds named at run time draw it, so the streams
/// of the first and second sets stay as they were.
fn generate(rng: &mut Rng, width: Width) -> Value {
    let wide = width != Width::Plain;
    let widest = width == Width::Widest;
    let mut nodes: Vec<GenNode> = vec![GenNode {
        key: String::new(),
        id: None,
        kind: Kind::Compound,
        parent: None,
        children: vec![],
    }];
    // The widest machine is sometimes parallel itself.
    if widest && rng.chance(10) {
        nodes[0].kind = Kind::Parallel;
    }
    fn fresh_key(rng: &mut Rng, nodes: &[GenNode], parent: usize, wide: bool) -> String {
        if wide && rng.chance(20) {
            let key = *rng.pick(SHARED_KEYS);
            if !nodes[parent].children.iter().any(|&c| nodes[c].key == key) {
                return key.to_string();
            }
        }
        format!("s{}", nodes.len())
    }
    fn add(rng: &mut Rng, nodes: &mut Vec<GenNode>, parent: usize, depth: usize, wide: bool) {
        let in_parallel = nodes[parent].kind == Kind::Parallel;
        let count = if in_parallel { 2 } else { 2 + rng.below(2) };
        for i in 0..count {
            let key = fresh_key(rng, nodes, parent, wide);
            let kind = if in_parallel || (depth < 3 && rng.chance(25)) {
                Kind::Compound
            } else if depth < 2 && rng.chance(12) {
                Kind::Parallel
            } else if i > 0 && rng.chance(10) {
                Kind::Final
            } else {
                Kind::Atomic
            };
            let id = nodes.len();
            nodes.push(GenNode {
                key,
                id: None,
                kind,
                parent: Some(parent),
                children: vec![],
            });
            nodes[parent].children.push(id);
            if matches!(kind, Kind::Compound | Kind::Parallel) {
                add(rng, nodes, id, depth + 1, wide);
            }
        }
        if nodes[parent].kind == Kind::Compound && parent != 0 && rng.chance(25) {
            let key = fresh_key(rng, nodes, parent, wide);
            let id = nodes.len();
            let deep = rng.chance(50);
            nodes.push(GenNode {
                key,
                id: None,
                kind: Kind::History(deep),
                parent: Some(parent),
                children: vec![],
            });
            nodes[parent].children.push(id);
        }
    }
    add(rng, &mut nodes, 0, 0, wide);
    let event_keys = if rng.chance(50) {
        EXACT_KEYS
    } else {
        WILDCARD_KEYS
    };

    let real: Vec<usize> = (1..nodes.len())
        .filter(|&n| !matches!(nodes[n].kind, Kind::History(_)))
        .collect();
    let histories: Vec<usize> = (1..nodes.len())
        .filter(|&n| matches!(nodes[n].kind, Kind::History(_)))
        .collect();

    // The forms only a wide machine holds.
    let spice = if wide && rng.chance(35) {
        *rng.pick(SPICES)
    } else {
        Spice::None
    };
    // The name and the state a spice is applied to; a plain machine draws
    // neither.
    let (prototype_name, spiced) = if wide {
        (*rng.pick(&PROTOTYPE_NAMES), *rng.pick(&real))
    } else {
        (PROTOTYPE_NAMES[0], real[0])
    };
    let spiced_history = histories.first().copied();
    if wide {
        for &n in &real {
            if rng.chance(15) {
                nodes[n].id = Some(format!("i{n}"));
            }
        }
        match spice {
            Spice::WildcardId => {
                nodes[spiced].id = Some(if rng.chance(50) {
                    "*".to_string()
                } else {
                    format!("w{spiced}.*")
                });
            }
            Spice::WildcardKey => {
                nodes[spiced].id = None;
                nodes[spiced].key = if rng.chance(50) {
                    "*".to_string()
                } else {
                    format!("w{spiced}.*")
                };
            }
            Spice::StarInId => {
                nodes[spiced].id = Some(if rng.chance(50) {
                    format!("a*b{spiced}")
                } else {
                    format!("w.*.x{spiced}")
                });
            }
            Spice::EmptyKey => nodes[spiced].key = String::new(),
            Spice::PrototypeKey => nodes[spiced].key = prototype_name.to_string(),
            Spice::PrototypeId => nodes[spiced].id = Some(prototype_name.to_string()),
            Spice::PrototypeHistoryKey => {
                if let Some(h) = spiced_history {
                    nodes[h].key = prototype_name.to_string();
                }
            }
            Spice::PrototypeHistoryId => {
                if let Some(h) = spiced_history {
                    nodes[h].id = Some(prototype_name.to_string());
                }
            }
            _ => {}
        }
    }

    // Parents come before their children, so one pass gives every path.
    let mut paths: Vec<Vec<String>> = Vec::with_capacity(nodes.len());
    for node in &nodes {
        let mut path = match node.parent {
            Some(p) => paths[p].clone(),
            None => vec![],
        };
        if node.parent.is_some() {
            path.push(node.key.clone());
        }
        paths.push(path);
    }
    let id_of = |n: usize| match &nodes[n].id {
        Some(id) => id_reference(id),
        None => format!("#m.{}", paths[n].join(".")),
    };
    let is_ancestor = |a: usize, mut n: usize| {
        while let Some(p) = nodes[n].parent {
            if p == a {
                return true;
            }
            n = p;
        }
        false
    };

    // Whether a transition of state `n` to `t` keeps a wide machine among
    // those the strict importer reads, as (reenter must be set, reenter may
    // be set); `None` when the importer refuses the transition, as it does
    // one whose domain in XState is a parallel state and one into a history
    // state whose domain can be one. Without this nearly every machine with
    // a parallel state is refused, and none is compared.
    let fits = |n: usize, t: usize| -> Option<(bool, bool)> {
        let region = |x: usize| {
            nodes[x]
                .parent
                .is_some_and(|p| nodes[p].kind == Kind::Parallel)
        };
        if let (Kind::History(_), Some(home)) = (nodes[t].kind, nodes[t].parent)
            && is_ancestor(home, n)
        {
            // From inside the history state's parent: with reenter, and
            // with no parallel state from the source up to that parent.
            let mut at = n;
            while let Some(up) = nodes[at].parent {
                if nodes[up].kind == Kind::Parallel {
                    return None;
                }
                if up == home {
                    break;
                }
                at = up;
            }
            return Some((true, true));
        }
        if t == n || is_ancestor(n, t) {
            // Inside the source: a parallel source must leave itself, and
            // a region of a parallel state cannot.
            return match nodes[n].kind {
                Kind::Parallel => (!region(n)).then_some((true, true)),
                _ => Some((false, !region(n))),
            };
        }
        // Otherwise the nearest state above the source that holds the
        // target is the domain.
        let mut at = n;
        while let Some(up) = nodes[at].parent {
            if is_ancestor(up, t) {
                return (nodes[up].kind != Kind::Parallel).then_some((false, true));
            }
            at = up;
        }
        Some((false, true))
    };
    // A state of a wide machine that `n` may go to without reenter, in a
    // few tries.
    let pick_fit = |rng: &mut Rng, n: usize| -> Option<usize> {
        (0..4)
            .map(|_| *rng.pick(&real))
            .find(|&t| fits(n, t).is_some_and(|(must, _)| !must))
    };

    let mut values: Vec<Value> = Vec::with_capacity(nodes.len());
    for n in 0..nodes.len() {
        let node = &nodes[n];
        let mut v = serde_json::Map::new();
        if let Some(id) = &node.id {
            v.insert("id".into(), json!(id));
        }
        match node.kind {
            Kind::Parallel => {
                v.insert("type".into(), json!("parallel"));
            }
            Kind::Final => {
                v.insert("type".into(), json!("final"));
            }
            Kind::History(deep) => {
                v.insert("type".into(), json!("history"));
                v.insert(
                    "history".into(),
                    json!(if deep { "deep" } else { "shallow" }),
                );
                if rng.chance(50) {
                    let parent = node.parent.unwrap();
                    let options: Vec<usize> = nodes[parent]
                        .children
                        .iter()
                        .copied()
                        .filter(|&c| !matches!(nodes[c].kind, Kind::History(_)))
                        .collect();
                    v.insert("target".into(), json!(nodes[*rng.pick(&options)].key));
                } else if widest && rng.chance(30) {
                    // No default, written as the empty string.
                    v.insert("target".into(), json!(""));
                }
                if Some(n) == spiced_history {
                    match spice {
                        Spice::HistoryTargetNull => {
                            v.insert("target".into(), Value::Null);
                        }
                        Spice::HistoryTargetEmpty => {
                            v.insert("target".into(), json!(""));
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
        if n == 0 || !matches!(node.kind, Kind::History(_)) {
            if n != 0 {
                let mut entry = vec![json!(format!("en_s{n}"))];
                let mut exit = vec![json!(format!("ex_s{n}"))];
                // The widest machine holds actions of SCXML in the reserved
                // form, an invocation last in an entry list.
                if widest && rng.chance(20) {
                    entry.push(reserved_action(rng, 3));
                }
                if widest && node.kind != Kind::Final && rng.chance(8) {
                    entry.push(reserved_invoke(rng));
                }
                if widest && rng.chance(10) {
                    exit.push(reserved_action(rng, 2));
                }
                v.insert("entry".into(), Value::Array(entry));
                v.insert("exit".into(), Value::Array(exit));
            }
            if node.kind == Kind::Compound {
                let first = node
                    .children
                    .iter()
                    .find(|&&c| !matches!(nodes[c].kind, Kind::History(_)))
                    .unwrap();
                if widest && rng.chance(20) {
                    // An initial with actions.
                    v.insert(
                        "initial".into(),
                        json!({ "target": nodes[*first].key, "actions": [format!("in_s{n}")] }),
                    );
                } else {
                    v.insert("initial".into(), json!(nodes[*first].key));
                }
                if spice == Spice::EmptyInitial && n == spiced {
                    v.insert("initial".into(), json!(""));
                }
            }
        }
        // The widest machine sometimes has keys of its own, which the
        // importer reads through a state of their own.
        if n == 0 && widest && rng.chance(30) {
            if rng.chance(60) {
                v.insert("entry".into(), json!(["en_m"]));
            }
            if rng.chance(40) {
                v.insert("exit".into(), json!(["ex_m"]));
            }
            if rng.chance(60) {
                let tops: Vec<usize> = node
                    .children
                    .iter()
                    .copied()
                    .filter(|&c| !matches!(nodes[c].kind, Kind::History(_)))
                    .collect();
                let target = *rng.pick(&tops);
                if let Some((must, _)) = fits(0, target) {
                    let mut item = serde_json::Map::new();
                    item.insert("target".into(), json!(id_of(target)));
                    if must {
                        item.insert("reenter".into(), json!(true));
                    }
                    item.insert("actions".into(), json!(["reset_m"]));
                    v.insert("on".into(), json!({ "reset": Value::Object(item) }));
                }
            }
            if rng.chance(40) {
                v.insert("after".into(), json!({ "300": { "actions": ["late_m"] } }));
            }
            if rng.chance(20) {
                v.insert(
                    "always".into(),
                    json!({ "guard": format!("g{}", rng.below(3)), "actions": ["tick_m"] }),
                );
            }
            let own = ["entry", "exit", "on", "after", "always"]
                .iter()
                .any(|k| v.contains_key(*k));
            if !own {
                v.insert("entry".into(), json!(["en_m"]));
            }
        }
        let transitions_here =
            n != 0 && matches!(node.kind, Kind::Atomic | Kind::Compound | Kind::Parallel);
        if transitions_here {
            let mut on = serde_json::Map::new();
            let keys = rng.below(3);
            for _ in 0..keys {
                let key = *rng.pick(event_keys);
                // In a wide machine the keys below a parallel state differ
                // from those on it and above it, which the importer refuses
                // to see matched by one event.
                let key = if wide {
                    let mut marks = String::new();
                    let mut at = n;
                    while let Some(up) = nodes[at].parent {
                        if nodes[up].kind == Kind::Parallel {
                            marks.push('r');
                        }
                        at = up;
                    }
                    format!("{marks}{key}")
                } else {
                    key.to_string()
                };
                let mut items = vec![];
                let count = 1 + rng.below(if wide { 3 } else { 2 });
                // In a wide machine one item at most has no guard (the
                // chart's check refuses two on one event), in any position.
                let open = if wide {
                    rng.below(count + 1)
                } else {
                    usize::MAX
                };
                for item in 0..count {
                    let mut t = serde_json::Map::new();
                    if !rng.chance(15) {
                        let target = if !histories.is_empty() && rng.chance(15) {
                            *rng.pick(&histories)
                        } else {
                            *rng.pick(&real)
                        };
                        let reenter = rng.chance(15);
                        // A wide machine takes the target only where the
                        // importer reads the transition.
                        let fit = if wide {
                            fits(n, target)
                        } else {
                            Some((false, true))
                        };
                        if let Some((must, may)) = fit {
                            t.insert("target".into(), json!(id_of(target)));
                            if must || (reenter && may) {
                                t.insert("reenter".into(), json!(true));
                            }
                        }
                    }
                    // In a plain machine every item but the last has a
                    // guard; in a wide one the item without a guard, which
                    // hides the rest, stands in any position.
                    let guarded = if wide {
                        item != open
                    } else {
                        item + 1 < count || rng.chance(30)
                    };
                    if guarded {
                        t.insert("guard".into(), json!(format!("g{}", rng.below(3))));
                    }
                    if rng.chance(40) {
                        let action = format!("t{}", rng.below(4));
                        // The widest machine gives some actions params, as
                        // strings.
                        if widest && rng.chance(30) {
                            t.insert(
                                "actions".into(),
                                json!([{ "type": action, "params": { "n": "1" } }]),
                            );
                        } else {
                            t.insert("actions".into(), json!([action]));
                        }
                    }
                    if widest && rng.chance(15) {
                        let action = reserved_action(rng, 3);
                        if let Value::Array(list) = t.entry("actions").or_insert_with(|| json!([]))
                        {
                            list.push(action);
                        }
                    }
                    // A transition that is only a target, written as a
                    // string.
                    if wide && t.len() == 1 && t.contains_key("target") && rng.chance(40) {
                        items.push(t.remove("target").unwrap());
                    } else {
                        items.push(Value::Object(t));
                    }
                }
                on.insert(key, Value::Array(items));
            }
            if spice == Spice::PrototypeEvent && n == spiced {
                on.insert(prototype_name.to_string(), json!({ "actions": ["named"] }));
            }
            if !on.is_empty() {
                v.insert("on".into(), Value::Object(on));
            }
            if rng.chance(15) {
                // An eventless transition goes only forward in document
                // order (or nowhere), so a run cannot loop.
                let forward: Vec<usize> = real
                    .iter()
                    .copied()
                    .filter(|&t| t > n && !is_ancestor(n, t) && nodes[t].kind != Kind::Final)
                    .filter(|&t| !wide || fits(n, t).is_some())
                    .collect();
                let mut t = serde_json::Map::new();
                t.insert("guard".into(), json!(format!("g{}", rng.below(3))));
                if !forward.is_empty() && rng.chance(70) {
                    t.insert("target".into(), json!(id_of(*rng.pick(&forward))));
                } else {
                    t.insert("actions".into(), json!(["tick"]));
                }
                if wide && rng.chance(40) {
                    // An array, with a second item without a guard: a
                    // string when it is only a target.
                    let second = if !forward.is_empty() && rng.chance(50) {
                        let target = json!(id_of(*rng.pick(&forward)));
                        if rng.chance(50) {
                            target
                        } else {
                            json!({ "target": target })
                        }
                    } else {
                        json!({ "actions": ["tock"] })
                    };
                    if widest && rng.chance(50) {
                        v.insert("always".into(), json!([second, Value::Object(t)]));
                    } else {
                        v.insert("always".into(), json!([Value::Object(t), second]));
                    }
                } else {
                    v.insert("always".into(), Value::Object(t));
                }
            }
            if rng.chance(15) {
                let mut after = serde_json::Map::new();
                if wide {
                    // One or two delays, some written with leading zeros,
                    // and in each array at most one item without a guard,
                    // in any position.
                    let first = rng.below(WIDE_DELAYS.len());
                    let mut delays = vec![WIDE_DELAYS[first]];
                    if rng.chance(40) {
                        let second = *rng.pick(WIDE_DELAYS);
                        if second.0 != delays[0].0 {
                            delays.push(second);
                        }
                    }
                    for (_, text) in delays {
                        let count = 1 + rng.below(3);
                        let open = rng.below(count + 1);
                        let mut items = vec![];
                        for item in 0..count {
                            let mut t = serde_json::Map::new();
                            if item != open {
                                t.insert("guard".into(), json!(format!("g{}", rng.below(3))));
                            }
                            match pick_fit(rng, n).filter(|_| rng.chance(70)) {
                                Some(target) => {
                                    t.insert("target".into(), json!(id_of(target)));
                                }
                                None => {
                                    t.insert("actions".into(), json!(["late"]));
                                }
                            }
                            items.push(Value::Object(t));
                        }
                        if spice == Spice::StringInAfter {
                            let at = rng.below(items.len() + 1);
                            items.insert(at, json!(id_of(*rng.pick(&real))));
                        }
                        after.insert(text.to_string(), Value::Array(items));
                    }
                    match spice {
                        Spice::FractionDelay => {
                            let key = *rng.pick(&["1.5", "1e2", "100.0", "0x64"]);
                            after.insert(key.to_string(), json!({ "actions": ["odd"] }));
                        }
                        Spice::SameDelay => {
                            for key in ["100", "0100"] {
                                if !after.contains_key(key) {
                                    after.insert(key.to_string(), json!({ "actions": [key] }));
                                }
                            }
                        }
                        _ => {}
                    }
                } else {
                    let ms = *rng.pick(DELAYS);
                    let count = 1 + rng.below(2);
                    let mut items = vec![];
                    for item in 0..count {
                        let mut t = serde_json::Map::new();
                        if item + 1 < count {
                            t.insert("guard".into(), json!(format!("g{}", rng.below(3))));
                        }
                        if rng.chance(70) {
                            t.insert("target".into(), json!(id_of(*rng.pick(&real))));
                        } else {
                            t.insert("actions".into(), json!(["late"]));
                        }
                        items.push(Value::Object(t));
                    }
                    after.insert(ms.to_string(), Value::Array(items));
                }
                v.insert("after".into(), Value::Object(after));
            }
            if node.kind == Kind::Compound
                && node.children.iter().any(|&c| nodes[c].kind == Kind::Final)
                && rng.chance(50)
            {
                let picked = *rng.pick(&real);
                // The importer refuses the completion of a region of a
                // parallel state, so a wide machine has none.
                let region = node.parent.is_some_and(|p| nodes[p].kind == Kind::Parallel);
                if !wide {
                    v.insert("onDone".into(), json!({ "target": id_of(picked) }));
                } else if let Some(target) = Some(picked)
                    .filter(|&t| !region && fits(n, t).is_some_and(|(must, _)| !must))
                    .or_else(|| pick_fit(rng, n).filter(|_| !region))
                {
                    let target = json!(id_of(target));
                    let first = pick_fit(rng, n).filter(|_| rng.chance(50));
                    let on_done = match first {
                        // An array: a guarded item, then one without a
                        // guard, as an object or as a string.
                        Some(first) => {
                            let first = json!({
                                "guard": format!("g{}", rng.below(3)),
                                "target": id_of(first),
                            });
                            let last = if rng.chance(50) {
                                target
                            } else {
                                json!({ "target": target })
                            };
                            if widest && rng.chance(50) {
                                json!([last, first])
                            } else {
                                json!([first, last])
                            }
                        }
                        None => json!({ "target": target }),
                    };
                    v.insert("onDone".into(), on_done);
                }
            }
        }
        values.push(Value::Object(v));
    }
    // A chain through the siblings of every compound state, on an event of
    // its own per depth, so every state is reachable and every state that is
    // not final has a transition: each sibling that is not final goes to the
    // next one, and the first one also to each final sibling.
    for parent in 0..nodes.len() {
        if nodes[parent].kind != Kind::Compound {
            continue;
        }
        let depth = paths[parent].len();
        let key = format!("n{depth}");
        let live: Vec<usize> = nodes[parent]
            .children
            .iter()
            .copied()
            .filter(|&c| {
                matches!(
                    nodes[c].kind,
                    Kind::Atomic | Kind::Compound | Kind::Parallel
                )
            })
            .collect();
        let finals: Vec<usize> = nodes[parent]
            .children
            .iter()
            .copied()
            .filter(|&c| nodes[c].kind == Kind::Final)
            .collect();
        for (i, &c) in live.iter().enumerate() {
            let mut items = vec![];
            if live.len() > 1 {
                items.push(json!({ "target": id_of(live[(i + 1) % live.len()]) }));
            } else {
                items.push(json!({ "actions": ["stay"] }));
            }
            let on = values[c]
                .as_object_mut()
                .unwrap()
                .entry("on")
                .or_insert_with(|| json!({}));
            on[key.as_str()] = Value::Array(items);
            if i == 0 {
                for (j, &f) in finals.iter().enumerate() {
                    on[format!("f{depth}{j}").as_str()] = json!(id_of(f));
                }
            }
        }
    }
    // Several targets on one transition of the spiced state: a parallel
    // state after or before a state below it, or two children of one
    // compound state.
    let below_a_parallel: Vec<(usize, usize)> = real
        .iter()
        .copied()
        .filter(|&p| nodes[p].kind == Kind::Parallel)
        .flat_map(|p| {
            real.iter()
                .copied()
                .filter(move |&d| d != p)
                .map(move |d| (p, d))
        })
        .filter(|&(p, d)| is_ancestor(p, d))
        .collect();
    let targets = match spice {
        Spice::ParallelLast | Spice::ParallelFirst if !below_a_parallel.is_empty() => {
            let (p, d) = *rng.pick(&below_a_parallel);
            // The domain is that of a transition to the parallel state.
            match (spice, fits(spiced, p)) {
                (Spice::ParallelFirst, _) => Some((json!([id_of(p), id_of(d)]), false)),
                (_, Some((must, _))) => Some((json!([id_of(d), id_of(p)]), must)),
                (_, None) => None,
            }
        }
        Spice::TwoInOne if real.len() > 1 => {
            let first = *rng.pick(&real);
            let siblings: Vec<usize> = real
                .iter()
                .copied()
                .filter(|&s| s != first && nodes[s].parent == nodes[first].parent)
                .collect();
            (!siblings.is_empty())
                .then(|| (json!([id_of(first), id_of(*rng.pick(&siblings))]), false))
        }
        _ => None,
    };
    if let (Some((targets, reenter)), false) = (targets, nodes[spiced].kind == Kind::Final) {
        let on = values[spiced]
            .as_object_mut()
            .unwrap()
            .entry("on")
            .or_insert_with(|| json!({}));
        on["several"] = if reenter {
            json!({ "target": targets, "reenter": true })
        } else {
            json!({ "target": targets })
        };
    }
    // Attach children bottom-up.
    for n in (0..nodes.len()).rev() {
        if nodes[n].children.is_empty() {
            continue;
        }
        let mut states = serde_json::Map::new();
        for &c in &nodes[n].children {
            states.insert(nodes[c].key.clone(), values[c].take());
        }
        values[n]["states"] = Value::Object(states);
    }
    let mut machine = values[0].take();
    machine["id"] = json!("m");
    machine
}

// ---------------------------------------------------------------------------
// Event sequences

/// The events a machine names (an exact key as written; a wildcard key
/// `a.*` as `a` and `a.x`), the guards and the delays it holds.
/// Every key of `on` in a machine that is not a wildcard.
fn exact_keys(machine: &Value) -> BTreeSet<String> {
    fn walk(node: &Value, keys: &mut BTreeSet<String>) {
        match node {
            Value::Object(obj) => {
                for (key, value) in obj {
                    if key == "on"
                        && let Some(on) = value.as_object()
                    {
                        keys.extend(
                            on.keys()
                                .filter(|k| *k != "*" && !k.ends_with(".*"))
                                .cloned(),
                        );
                    }
                    walk(value, keys);
                }
            }
            Value::Array(items) => items.iter().for_each(|i| walk(i, keys)),
            _ => {}
        }
    }
    let mut keys = BTreeSet::new();
    walk(machine, &mut keys);
    keys
}

/// The documented difference a step shows, if any: an exact key `a` comes
/// back from the round trip as the wildcard key `a.*`, which also takes `a.b`.
fn documented(machine: &Value, sequence: &Sequence, step: usize) -> Option<&'static str> {
    let event = sequence.events.get(step.checked_sub(1)?)?;
    let kind = event
        .as_str()
        .or_else(|| event.get("type").and_then(Value::as_str))?;
    exact_keys(machine)
        .iter()
        .any(|k| kind.starts_with(&format!("{k}.")))
        .then_some("an exact key comes back as a wildcard key and also takes the events it extends")
}

fn vocabulary(machine: &Value) -> (BTreeSet<String>, BTreeSet<String>, BTreeSet<u64>) {
    fn walk(
        node: &Value,
        events: &mut BTreeSet<String>,
        guards: &mut BTreeSet<String>,
        delays: &mut BTreeSet<u64>,
    ) {
        let Some(obj) = node.as_object() else { return };
        for (key, value) in obj {
            match key.as_str() {
                "on" => {
                    if let Some(on) = value.as_object() {
                        // An internal event key names a node by its XState
                        // id, which the round trip renames.
                        for k in on.keys().filter(|k| !k.starts_with("xstate.")) {
                            match k.strip_suffix(".*") {
                                Some(base) => {
                                    events.insert(base.to_string());
                                    events.insert(format!("{base}.x"));
                                }
                                None if k != "*" => {
                                    events.insert(k.clone());
                                }
                                None => {}
                            }
                        }
                    }
                }
                "after" => {
                    if let Some(after) = value.as_object() {
                        for k in after.keys() {
                            if let Ok(ms) = k.parse::<u64>() {
                                delays.insert(ms);
                            }
                        }
                    }
                }
                "guard" => {
                    if let Some(g) = value.as_str() {
                        guards.insert(g.to_string());
                    } else if let Some(g) = value.get("type").and_then(Value::as_str) {
                        guards.insert(g.to_string());
                    }
                }
                _ => {}
            }
            match value {
                Value::Object(_) => walk(value, events, guards, delays),
                Value::Array(items) => {
                    for item in items {
                        walk(item, events, guards, delays);
                    }
                }
                _ => {}
            }
        }
    }
    let (mut e, mut g, mut d) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    walk(machine, &mut e, &mut g, &mut d);
    (e, g, d)
}

fn sequences(machine: &Value, rng: &mut Rng, count: usize, length: usize) -> Vec<Sequence> {
    let (events, guards, delays) = vocabulary(machine);
    let mut steps: Vec<Value> = events.iter().map(|e| json!(e)).collect();
    // Events that match nothing in either machine.
    steps.push(json!("zz0"));
    steps.push(json!("zz1"));
    // Each delay, half of it, and a step past every delay at once.
    let mut advances: Vec<Value> = delays
        .iter()
        .flat_map(|&d| [json!({ "advance": d }), json!({ "advance": d / 2 })])
        .collect();
    if let Some(longest) = delays.iter().max() {
        advances.push(json!({ "advance": 2 * longest }));
    }
    (0..count)
        .map(|_| {
            let events = (0..length)
                .map(|_| {
                    if !advances.is_empty() && rng.chance(25) {
                        rng.pick(&advances).clone()
                    } else {
                        rng.pick(&steps).clone()
                    }
                })
                .collect();
            let guards: serde_json::Map<String, Value> = guards
                .iter()
                .map(|g| (g.clone(), json!(rng.chance(60))))
                .collect();
            Sequence {
                events,
                guards: Value::Object(guards),
            }
        })
        .collect()
}

// ---------------------------------------------------------------------------
// The round trip

struct Subject {
    name: String,
    text: String,
    machine: Value,
    own: Vec<Sequence>,
    /// What the bridge must do with a named machine; `None` for the others.
    expect: Option<Expect>,
}

/// What the bridge must do with a named machine.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Expect {
    /// The strict importer accepts it, and its export runs in XState as it
    /// does.
    Carried,
    /// The strict importer refuses it with a refusal of this name.
    Refused(&'static str),
}

/// One line of JSON text for a machine given as text, keeping its key order:
/// JSON strings hold no raw line breaks, so they can be blanked.
fn one_line(text: &str) -> String {
    text.replace(['\n', '\r'], " ")
}

/// The oracle's recorded cases, read from the folder the environment
/// variable names, so that no test reads a file the package leaves out.
fn case_subjects(oracle: &Oracle) -> Vec<Subject> {
    let root = oracle.folder.join("cases");
    let mut files = vec![];
    let mut stack = vec![root.clone()];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().is_some_and(|e| e == "json") {
                files.push(path);
            }
        }
    }
    files.sort();
    let mut subjects = vec![];
    for file in files {
        let case: Value = serde_json::from_str(&std::fs::read_to_string(&file).unwrap()).unwrap();
        let name = Path::new("cases")
            .join(file.strip_prefix(&root).unwrap())
            .display()
            .to_string();
        for (i, run) in case["runs"].as_array().into_iter().flatten().enumerate() {
            let input = &run["input"];
            // A case run on the development build, or with named delays or
            // missing implementations, is about XState alone.
            if input.get("build").is_some()
                || input.get("missingGuards").is_some()
                || input.get("missingActions").is_some()
                || input.get("delays").is_some()
            {
                continue;
            }
            let machine = input["machine"].clone();
            subjects.push(Subject {
                name: format!("{name} run {i}"),
                text: machine.to_string(),
                own: vec![Sequence {
                    // An internal event sent by hand names a node by its XState
                    // id, which the round trip renames, so it is left out.
                    events: input["events"]
                        .as_array()
                        .cloned()
                        .unwrap_or_default()
                        .into_iter()
                        .filter(|e| {
                            let kind = e.as_str().or_else(|| e.get("type").and_then(Value::as_str));
                            !kind.is_some_and(|k| k.starts_with("xstate."))
                        })
                        .collect(),
                    guards: input.get("guards").cloned().unwrap_or(json!({})),
                }],
                machine,
                expect: None,
            });
        }
    }
    subjects
}

fn example_subjects() -> Vec<Subject> {
    [
        "document_lifecycle.xstate.json",
        "onboarding_approval.xstate.json",
    ]
    .iter()
    .map(|f| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("examples")
            .join(f);
        let text = one_line(&std::fs::read_to_string(&path).unwrap());
        Subject {
            name: format!("examples/{f}"),
            machine: serde_json::from_str(&text).unwrap(),
            text,
            own: vec![],
            expect: None,
        }
    })
    .collect()
}

struct Pair {
    name: String,
    m: String,
    m2: String,
    naming: ImportNaming,
    /// The state of the machine's own keys in the export, if any.
    level: Option<String>,
    sequences: Vec<Sequence>,
    forms: BTreeSet<&'static str>,
    /// The departure the strict importer refused the machine for, when the
    /// chart is the lenient importer's reading of it.
    #[cfg(feature = "interpret")]
    departure: Option<&'static str>,
    /// The chart the strict importer read, or the lenient importer for a
    /// departure, which the interpreter runs.
    #[cfg(feature = "interpret")]
    chart: scxml::Statechart,
}

#[derive(Default)]
struct Tally {
    subjects: usize,
    refused_by_import: usize,
    /// The refusals of the strict importer by name, and those of generated
    /// machines among them.
    refusals: BTreeMap<String, usize>,
    generated_refusals: BTreeMap<String, usize>,
    refused_by_export: Vec<(String, String)>,
    /// The machines the strict importer refused for a departure and the
    /// lenient importer read, which are compared, by the refusal's name.
    departures: BTreeMap<&'static str, usize>,
    /// The machines the strict importer refused for a departure and the
    /// lenient importer refused as well, which could not be compared.
    departures_unread: Vec<Value>,
    /// What became of each subject that is not generated: compared, or
    /// refused under which name.
    outcomes: BTreeMap<String, String>,
    sequences: usize,
    steps: usize,
}

/// The name of a refusal: its variant, followed for `XStateMismatch` by
/// the value of its gap and for `LimitExceeded` by its quantity, as the
/// refusal table of tests/xstate.rs names it. Every match is exhaustive, so
/// a later variant or value fails to compile here.
fn refusal_name(err: &scxml::ScxmlError) -> String {
    use scxml::{Limit, ScxmlError, XStateGap};
    let name = match err {
        ScxmlError::Xml(_) => "Xml",
        ScxmlError::Json(_) => "Json",
        ScxmlError::MissingAttribute { .. } => "MissingAttribute",
        ScxmlError::InvalidAttribute { .. } => "InvalidAttribute",
        ScxmlError::XState(_) => "XState",
        ScxmlError::Archive(_) => "Archive",
        ScxmlError::OutputRefused => "OutputRefused",
        ScxmlError::ForbiddenDeclaration => "ForbiddenDeclaration",
        ScxmlError::UnexpectedElement { .. } => "UnexpectedElement",
        ScxmlError::UnexpectedAttribute { .. } => "UnexpectedAttribute",
        ScxmlError::MissingElement { .. } => "MissingElement",
        ScxmlError::UnexpectedKey { .. } => "UnexpectedKey",
        ScxmlError::MissingKey { .. } => "MissingKey",
        ScxmlError::InvalidValue { .. } => "InvalidValue",
        ScxmlError::XStateMismatch { gap, .. } => {
            let gap = match gap {
                XStateGap::EventKey { .. } => "EventKey",
                XStateGap::MatchOrder { .. } => "MatchOrder",
                XStateGap::WildcardBelowDelay { .. } => "WildcardBelowDelay",
                XStateGap::Domain { .. } => "Domain",
                XStateGap::Delay { .. } => "Delay",
                XStateGap::DelayCollision { .. } => "DelayCollision",
                XStateGap::KeyOrder { .. } => "KeyOrder",
                XStateGap::MachineId { .. } => "MachineId",
                XStateGap::Initial { .. } => "Initial",
                XStateGap::EventWithDelay => "EventWithDelay",
                XStateGap::Quorum => "Quorum",
                XStateGap::DataSrc { .. } => "DataSrc",
                XStateGap::DataValue { .. } => "DataValue",
                XStateGap::StateData { .. } => "StateData",
                XStateGap::RepeatedParam { .. } => "RepeatedParam",
                XStateGap::ReservedAction { .. } => "ReservedAction",
                XStateGap::ChartAttribute { .. } => "ChartAttribute",
                XStateGap::NoReenter { .. } => "NoReenter",
                XStateGap::UnusableId { .. } => "UnusableId",
                XStateGap::ChartScript => "ChartScript",
                XStateGap::DoneData { .. } => "DoneData",
                XStateGap::DatamodelLanguage => "DatamodelLanguage",
                XStateGap::Completion { .. } => "Completion",
                XStateGap::HistoryDefault { .. } => "HistoryDefault",
                XStateGap::PlatformEvent { .. } => "PlatformEvent",
                XStateGap::TargetSet { .. } => "TargetSet",
                XStateGap::WildcardTakesDelay { .. } => "WildcardTakesDelay",
                XStateGap::Extension { .. } => "Extension",
                XStateGap::EventlessOrder { .. } => "EventlessOrder",
                XStateGap::RegionInitial { .. } => "RegionInitial",
                XStateGap::RestoredInitial { .. } => "RestoredInitial",
            };
            return format!("XStateMismatch::{gap}");
        }
        ScxmlError::DepthLimitExceeded { .. } => "DepthLimitExceeded",
        ScxmlError::LimitExceeded { what, .. } => {
            let what = match what {
                Limit::InputBytes => "InputBytes",
                Limit::States => "States",
                Limit::Transitions => "Transitions",
                Limit::Actions => "Actions",
                Limit::ActionNesting => "ActionNesting",
                Limit::EffectiveTransitions => "EffectiveTransitions",
                Limit::InheritedActions => "InheritedActions",
                Limit::InheritedTargets => "InheritedTargets",
                Limit::Targets => "Targets",
                Limit::TransitionTargets => "TransitionTargets",
                Limit::AttributeBytes => "AttributeBytes",
                Limit::NameBytes => "NameBytes",
                Limit::NamespaceBindings => "NamespaceBindings",
                Limit::ElementNesting => "ElementNesting",
                Limit::JsonNesting => "JsonNesting",
                Limit::EntryIds => "EntryIds",
                Limit::HistorySteps => "HistorySteps",
            };
            return format!("LimitExceeded::{what}");
        }
        ScxmlError::UnsafeIdentifier { .. } => "UnsafeIdentifier",
        ScxmlError::UnsafeText { .. } => "UnsafeText",
        ScxmlError::UnknownTarget { .. } => "UnknownTarget",
        ScxmlError::DuplicateStateId { .. } => "DuplicateStateId",
        ScxmlError::InvalidInitial(_) => "InvalidInitial",
        ScxmlError::UnknownInitial { .. } => "UnknownInitial",
        ScxmlError::InitialNotDescendant { .. } => "InitialNotDescendant",
        ScxmlError::IllegalInitialSet { .. } => "IllegalInitialSet",
        ScxmlError::IllegalTargetSet { .. } => "IllegalTargetSet",
        ScxmlError::FinalHasTransitions(_) => "FinalHasTransitions",
        ScxmlError::CompoundNoInitial(_) => "CompoundNoInitial",
        ScxmlError::ParallelWithoutRegion(_) => "ParallelWithoutRegion",
        ScxmlError::FinalInParallel { .. } => "FinalInParallel",
        ScxmlError::OrphanHistory(_) => "OrphanHistory",
        ScxmlError::ChildrenNotAllowed(_) => "ChildrenNotAllowed",
        ScxmlError::InitialNotAllowed(_) => "InitialNotAllowed",
        ScxmlError::InitialActionsWithoutTarget(_) => "InitialActionsWithoutTarget",
        ScxmlError::HistoryHasActions(_) => "HistoryHasActions",
        ScxmlError::ContentNotAllowed { .. } => "ContentNotAllowed",
        ScxmlError::EmptyStateId { .. } => "EmptyStateId",
        ScxmlError::InvalidDelay { .. } => "InvalidDelay",
        ScxmlError::EmptyEventDescriptor { .. } => "EmptyEventDescriptor",
        ScxmlError::InternalTargetNotDescendant { .. } => "InternalTargetNotDescendant",
        ScxmlError::ZeroQuorum { .. } => "ZeroQuorum",
        ScxmlError::ConflictingTransitions { .. } => "ConflictingTransitions",
        ScxmlError::HistorySeveralTransitions(_) => "HistorySeveralTransitions",
        ScxmlError::HistoryTransitionConditional(_) => "HistoryTransitionConditional",
        ScxmlError::HistoryTransitionWithoutTarget(_) => "HistoryTransitionWithoutTarget",
        ScxmlError::HistoryTargetOutsideParent { .. } => "HistoryTargetOutsideParent",
        ScxmlError::HistoryDefaultCycle(_) => "HistoryDefaultCycle",
        ScxmlError::DuplicateId { .. } => "DuplicateId",
        ScxmlError::BlankIfCondition { .. } => "BlankIfCondition",
        ScxmlError::Unreachable(_) => "Unreachable",
        ScxmlError::Deadlock(_) => "Deadlock",
        ScxmlError::ErrorsOmitted { .. } => "ErrorsOmitted",
        ScxmlError::Ir(_) => "Ir",
        ScxmlError::SimNoTransition { .. } => "SimNoTransition",
        ScxmlError::SimFinal { .. } => "SimFinal",
        ScxmlError::SimGuardBlocked { .. } => "SimGuardBlocked",
        ScxmlError::SimQuorumBlocked { .. } => "SimQuorumBlocked",
        ScxmlError::SimStep(_) => "SimStep",
    };
    name.to_string()
}

/// The forms of the wide generator that a machine holds, for the report:
/// what the machines that were compared exercised.
fn forms(machine: &Value) -> BTreeSet<&'static str> {
    fn walk(node: &Value, keys: &mut BTreeMap<String, usize>, out: &mut BTreeSet<&'static str>) {
        let Some(states) = node.get("states").and_then(Value::as_object) else {
            return;
        };
        for (key, child) in states {
            *keys.entry(key.clone()).or_default() += 1;
            if PROTOTYPE_NAMES.contains(&key.as_str()) {
                out.insert("a property name of Object.prototype as a state key");
            }
            if let Some(id) = child.get("id").and_then(Value::as_str) {
                out.insert("a node id of its own");
                if PROTOTYPE_NAMES.contains(&id) {
                    out.insert("a property name of Object.prototype as a node id");
                }
                if id.contains('*') {
                    out.insert("a star inside a node id");
                }
            }
            match child.get("type").and_then(Value::as_str) {
                Some("parallel") => {
                    out.insert("a parallel state");
                }
                Some("history") => {
                    out.insert("a history state");
                    let target = child.get("target").and_then(Value::as_str);
                    if target == Some("") {
                        out.insert("a history target that is the empty string");
                    }
                    let deep = child.get("history").and_then(Value::as_str) == Some("deep");
                    let default = target.is_some_and(|t| !t.is_empty());
                    out.insert(match (deep, default) {
                        (false, true) => "a shallow history state with a default",
                        (false, false) => "a shallow history state without a default",
                        (true, true) => "a deep history state with a default",
                        (true, false) => "a deep history state without a default",
                    });
                }
                _ => {}
            }
            if child.get("always").is_some() {
                out.insert("an eventless transition");
            }
            if child.get("onDone").is_some() {
                out.insert("a completion transition");
            }
            let mut values: Vec<(&str, &Value)> = vec![];
            for name in ["always", "onDone"] {
                if let Some(value) = child.get(name) {
                    values.push((name, value));
                }
            }
            if let Some(on) = child.get("on").and_then(Value::as_object) {
                if on.keys().any(|k| PROTOTYPE_NAMES.contains(&k.as_str())) {
                    out.insert("a property name of Object.prototype as an event key");
                }
                if on.keys().any(|k| k == "*" || k.ends_with(".*")) {
                    out.insert("a wildcard event key");
                }
                values.extend(on.values().map(|v| ("on", v)));
            }
            if let Some(after) = child.get("after").and_then(Value::as_object) {
                if !after.is_empty() {
                    out.insert("a delayed transition");
                }
                if after.values().any(Value::is_array) {
                    out.insert("an after array");
                }
                if after.len() > 1 {
                    out.insert("two delays on one state");
                }
                if after.keys().any(|k| k.len() > 1 && k.starts_with('0')) {
                    out.insert("an after key with leading zeros");
                }
                values.extend(after.values().map(|v| ("after", v)));
            }
            for (name, value) in values {
                let items: Vec<&Value> = match value {
                    Value::Array(items) => items.iter().collect(),
                    other => vec![other],
                };
                for (i, item) in items.iter().enumerate() {
                    if item
                        .get("target")
                        .and_then(Value::as_array)
                        .is_some_and(|targets| targets.len() > 1)
                    {
                        out.insert("several targets on one transition");
                    }
                    if item
                        .get("actions")
                        .and_then(Value::as_array)
                        .is_some_and(|actions| actions.iter().any(|a| a.get("params").is_some()))
                    {
                        out.insert("an action with params");
                    }
                    if !value.is_array() {
                        continue;
                    }
                    if item.is_string() && name != "after" {
                        out.insert("a string as an item of an on, always or onDone array");
                    }
                    let open = item.is_string() || item.get("guard").is_none();
                    if open && i + 1 < items.len() {
                        out.insert(match name {
                            "after" => "an item without a guard before the last of an after array",
                            "on" => "an item without a guard before the last of an on array",
                            _ => "an item without a guard before the last of an always or onDone array",
                        });
                    }
                }
            }
            walk(child, keys, out);
        }
    }
    /// Whether `value` holds an action of the reserved kind `kind` that
    /// holds actions.
    fn holds(value: &Value, kind: &str) -> bool {
        match value {
            Value::Array(items) => items.iter().any(|v| holds(v, kind)),
            Value::Object(object) => {
                let nests = object.get("type").and_then(Value::as_str) == Some(kind)
                    && object
                        .get("params")
                        .is_some_and(|p| p.get("branches").is_some() || p.get("actions").is_some());
                nests || object.values().any(|v| holds(v, kind))
            }
            _ => false,
        }
    }
    let mut keys = BTreeMap::new();
    let mut out = BTreeSet::new();
    walk(machine, &mut keys, &mut out);
    if keys.values().any(|&count| count > 1) {
        out.insert("a key shared by several states");
    }
    if holds(machine, "scxml.if") {
        out.insert("a reserved if");
    }
    if holds(machine, "scxml.foreach") {
        out.insert("a reserved foreach with a body");
    }
    if text_holds(machine, "scxml.invoke") {
        out.insert("a reserved invocation");
    }
    if text_holds(machine, "\"initial\":{") {
        out.insert("an initial with actions");
    }
    if own_level(machine).is_some() {
        out.insert("keys of the machine's own");
    }
    out
}

/// Whether the text of `machine` holds `needle`.
fn text_holds(machine: &Value, needle: &str) -> bool {
    machine.to_string().contains(needle)
}

/// A seed from a text (FNV-1a), never zero.
fn seed_of(text: &str) -> u64 {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.bytes() {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    hash | 1
}

/// Shorten a differing sequence: cut it after the first difference, then
/// drop every step whose removal keeps a difference.
fn minimise(oracle: &Oracle, pair: &Pair, sequence: &Sequence) -> (Sequence, Run, Run) {
    let runs = |s: &Sequence| {
        let out = oracle.run(&[input(&pair.m, s), input(&pair.m2, s)]);
        (
            to_run(&out[0], &pair.naming),
            to_run(&out[1], &ExportBelow(pair.level.as_deref())),
        )
    };
    let mut best = sequence.clone();
    let (a, b) = runs(&best);
    let at = first_difference(&a, &b).unwrap_or(best.events.len());
    best.events.truncate(at);
    let mut i = 0;
    while i < best.events.len() {
        let mut shorter = best.clone();
        shorter.events.remove(i);
        let (a, b) = runs(&shorter);
        if first_difference(&a, &b).is_some() {
            best = shorter;
        } else {
            i += 1;
        }
    }
    let (a, b) = runs(&best);
    (best, a, b)
}

fn describe(run: &Run, at: usize) -> Value {
    match run {
        Err(e) => json!({ "error": e }),
        Ok(steps) => match steps.get(at) {
            Some(s) => json!({
                "status": s.status,
                "states": s.states,
                "actions": s.actions,
                "error": s.error,
            }),
            None => json!(null),
        },
    }
}

// ---------------------------------------------------------------------------
// Named machines

/// One machine for one form: its name, what the bridge must do with it, the
/// machine as text (the order of its keys is part of the form), the event
/// sequences to run besides the generated ones, and the guard table.
fn named(
    name: impl Into<String>,
    expect: Expect,
    machine: impl Into<String>,
    sequences: &[&str],
    guards: &str,
) -> Subject {
    let text = machine.into();
    let guards: Value = serde_json::from_str(guards).unwrap();
    Subject {
        name: format!("named: {}", name.into()),
        machine: serde_json::from_str(&text).unwrap_or_else(|e| panic!("{text}: {e}")),
        text,
        own: sequences
            .iter()
            .map(|events| Sequence {
                events: serde_json::from_str::<Vec<Value>>(events).unwrap(),
                guards: guards.clone(),
            })
            .collect(),
        expect: Some(expect),
    }
}

/// Machines written for one form each, which the strict importer's check of
/// the chart accepts (every state reachable, every state that is not final
/// with a transition), so that a form meant to be carried is compared in
/// XState and a form meant to be refused is refused for the form alone.
fn named_machines() -> Vec<Subject> {
    use Expect::{Carried, Refused};
    let mut out = vec![];

    // Arrays of transitions under after, on, always and onDone, with an
    // item without a guard in every position, and with a string as an item.
    let delayed = |items: &str| {
        format!(
            r##"{{"id":"m","initial":"s","states":{{"s":{{"after":{{"1000":{items}}}}},"x":{{"id":"x","type":"final"}},"y":{{"id":"y","type":"final"}}}}}}"##
        )
    };
    let on = |items: &str| {
        format!(
            r##"{{"id":"m","initial":"s","states":{{"s":{{"on":{{"e":{items}}}}},"x":{{"id":"x","type":"final"}},"y":{{"id":"y","type":"final"}}}}}}"##
        )
    };
    let always = |items: &str| {
        format!(
            r##"{{"id":"m","initial":"s","states":{{"s":{{"always":{items}}},"x":{{"id":"x","type":"final"}},"y":{{"id":"y","type":"final"}}}}}}"##
        )
    };
    let on_done = |items: &str| {
        format!(
            r##"{{"id":"m","initial":"p","states":{{"p":{{"initial":"a","onDone":{items},"states":{{"a":{{"on":{{"fin":"f"}}}},"f":{{"type":"final"}}}}}},"x":{{"id":"x","type":"final"}},"y":{{"id":"y","type":"final"}}}}}}"##
        )
    };
    let positions: [(&str, &str, &str); 3] = [
        (
            "after a guarded one",
            r##"[{"guard":"g","target":"#x"},{"target":"#y"}]"##,
            r#"{"g":false}"#,
        ),
        (
            "before a guarded one",
            r##"[{"target":"#y"},{"guard":"g","target":"#x"}]"##,
            r#"{"g":true}"#,
        ),
        (
            "between guarded ones",
            r##"[{"guard":"g","target":"#x"},{"target":"#y"},{"guard":"h","target":"#x"}]"##,
            r#"{"g":false,"h":true}"#,
        ),
    ];
    for (place, items, guards) in positions {
        out.push(named(
            format!("after array, an item without guard {place}"),
            Carried,
            delayed(items),
            &[r#"[{"advance":1000}]"#],
            guards,
        ));
        out.push(named(
            format!("on array, an item without guard {place}"),
            Carried,
            on(items),
            &[r#"["e"]"#],
            guards,
        ));
        out.push(named(
            format!("always array, an item without guard {place}"),
            Carried,
            always(items),
            &["[]"],
            guards,
        ));
        out.push(named(
            format!("onDone array, an item without guard {place}"),
            Carried,
            on_done(items),
            &[r#"["fin"]"#],
            guards,
        ));
    }
    let with_string = r##"[{"guard":"g","target":"#x"},"#y"]"##;
    let off = r#"{"g":false}"#;
    out.push(named(
        "after array, a string item",
        Refused("InvalidValue"),
        delayed(with_string),
        &[r#"[{"advance":1000}]"#],
        off,
    ));
    out.push(named(
        "on array, a string item",
        Carried,
        on(with_string),
        &[r#"["e"]"#],
        off,
    ));
    out.push(named(
        "always array, a string item",
        Carried,
        always(with_string),
        &["[]"],
        off,
    ));
    out.push(named(
        "onDone array, a string item",
        Carried,
        on_done(with_string),
        &[r#"["fin"]"#],
        off,
    ));

    // Node ids and state keys with a `*`.
    let wildcard = Refused("XStateMismatch::UnusableId");
    out.push(named(
        "node id that is a star",
        wildcard,
        r#"{"id":"m","initial":"y","states":{"y":{"after":{"1000":"z"},"initial":"k","states":{"k":{"id":"*","after":{"1000":"w"}},"w":{}}},"z":{"type":"final"}}}"#,
        &[r#"[{"advance":1000}]"#],
        "{}",
    ));
    out.push(named(
        "node id that ends in a star token",
        wildcard,
        r#"{"id":"m","initial":"p","states":{"p":{"type":"parallel","states":{"x":{"id":"x.q","after":{"1000":{"actions":["a"]}}},"y":{"id":"x.*","after":{"1000":{"actions":["b"]}}}}}}}"#,
        &[r#"[{"advance":1000}]"#],
        "{}",
    ));
    out.push(named(
        "state key that is a star",
        wildcard,
        r#"{"id":"m","initial":"y","states":{"y":{"after":{"1000":"z"},"initial":"*","states":{"*":{"after":{"1000":"w"}},"w":{}}},"z":{"type":"final"}}}"#,
        &[r#"[{"advance":1000}]"#],
        "{}",
    ));
    out.push(named(
        "state key that ends in a star token",
        wildcard,
        r#"{"id":"m","initial":"p","states":{"p":{"type":"parallel","states":{"x.q":{"after":{"1000":{"actions":["a"]}}},"x.*":{"after":{"1000":{"actions":["b"]}}}}}}}"#,
        &[r#"[{"advance":1000}]"#],
        "{}",
    ));
    out.push(named(
        "node id with a star in the middle",
        Carried,
        r#"{"id":"m","initial":"p","states":{"p":{"type":"parallel","states":{"x":{"id":"a.c.b","after":{"1000":{"actions":["a"]}}},"y":{"id":"a.*.b","after":{"1000":{"actions":["b"]}}}}}}}"#,
        &[r#"[{"advance":1000}]"#],
        "{}",
    ));

    // The empty state key and the empty initial.
    out.push(named(
        "empty state key in a region",
        Refused("UnexpectedKey"),
        r##"{"id":"m","initial":"p","states":{"p":{"type":"parallel","on":{"STOP":"end"},"states":{"r1":{"initial":"a","states":{"a":{"on":{"GO":"#e1"}},"":{"id":"e1","on":{"E":{"actions":["act"]}}}}},"r2":{"initial":"x","states":{"x":{"on":{"GO2":"#e2"}},"":{"id":"e2"}}}}},"end":{"type":"final"}}}"##,
        &[r#"["GO","E","STOP"]"#],
        "{}",
    ));
    out.push(named(
        "empty initial of a state beside an empty key",
        Refused("UnexpectedKey"),
        r##"{"id":"m","initial":"c1","states":{"c1":{"initial":"","states":{"":{"on":{"GO":"#k"}}}},"c2":{"id":"k","initial":"","states":{"":{"on":{"BACK":"#j"}}}},"j":{"id":"j","type":"final"}}}"##,
        &[r#"["GO"]"#],
        "{}",
    ));
    out.push(named(
        "empty initial of a state",
        Refused("InvalidValue"),
        r##"{"id":"m","initial":"c","states":{"c":{"initial":"","states":{"a":{"on":{"GO":"#j"}}}},"j":{"id":"j","type":"final"}}}"##,
        &[r#"["GO"]"#],
        "{}",
    ));
    out.push(named(
        "empty initial of the machine",
        Refused("InvalidValue"),
        r#"{"id":"m","initial":"","states":{"a":{"on":{"GO":"b"}},"b":{"type":"final"}}}"#,
        &[r#"["GO"]"#],
        "{}",
    ));

    // The target of a history node.
    let history = |target: &str| {
        format!(
            r#"{{"id":"m","initial":"x","states":{{"x":{{"on":{{"GO":"p.h"}}}},"p":{{"initial":"a","on":{{"OUT":"x"}},"states":{{"a":{{"on":{{"NEXT":"b"}}}},"b":{{}},"h":{{"type":"history"{target}}}}}}}}}}}"#
        )
    };
    let visits = [r#"["GO","NEXT","OUT","GO"]"#];
    out.push(named(
        "history target that is null",
        Refused("InvalidValue"),
        history(r#","target":null"#),
        &visits,
        "{}",
    ));
    out.push(named(
        "history target that is the empty string",
        Carried,
        history(r#","target":"""#),
        &visits,
        "{}",
    ));
    out.push(named(
        "history without target",
        Carried,
        history(""),
        &visits,
        "{}",
    ));

    // The property names of Object.prototype as a state key, a node id, a
    // history node's key and id, and an event name.
    let body = r##""initial":"a","entry":["enN"],"exit":["exN"],"after":{"100":{"actions":["late"]}},"onDone":{"actions":["done"]},"on":{"E":{"actions":["actN"]},"OUT":"#m.s"},"states":{"a":{"on":{"NEXT":"b","FIN":"f"}},"b":{},"f":{"type":"final"},"h":{"type":"history"}}"##;
    let tour = [r#"["GO","E","NEXT","OUT","GOH","E",{"advance":100},"OUT","GO","FIN"]"#];
    let proto_key = Refused("XStateMismatch::UnusableId");
    let history_id = Refused("XStateMismatch::UnusableId");
    for name in PROTOTYPE_NAMES {
        let proto = name == "__proto__";
        out.push(named(
            format!("state key {name}"),
            if proto { proto_key } else { Carried },
            format!(
                r##"{{"id":"m","initial":"s","states":{{"s":{{"on":{{"GO":"{name}","GOH":"#m.{name}.h"}}}},"{name}":{{{body}}}}}}}"##
            ),
            &tour,
            "{}",
        ));
        out.push(named(
            format!("region key {name}"),
            if proto { proto_key } else { Carried },
            format!(
                r#"{{"id":"m","initial":"p","states":{{"p":{{"type":"parallel","states":{{"{name}":{{"initial":"x","states":{{"x":{{"on":{{"E":{{"actions":["actN"]}}}}}}}}}},"r2":{{"initial":"y","states":{{"y":{{"on":{{"E2":{{"actions":["act2"]}}}}}}}}}}}}}}}}}}"#
            ),
            &[r#"["E","E2"]"#],
            "{}",
        ));
        out.push(named(
            format!("node id {name}"),
            Carried,
            format!(
                r##"{{"id":"m","initial":"s","states":{{"s":{{"on":{{"GO":"#{name}","GOH":"#{name}.h"}}}},"k":{{"id":"{name}",{body}}}}}}}"##
            ),
            &tour,
            "{}",
        ));
        out.push(named(
            format!("history node key {name}"),
            if proto { proto_key } else { history_id },
            format!(
                r#"{{"id":"m","initial":"x","states":{{"p":{{"initial":"a","on":{{"OUT":"x"}},"states":{{"a":{{"on":{{"NEXT":"b"}}}},"b":{{}},"{name}":{{"type":"history"}}}}}},"x":{{"on":{{"GO":"p.{name}","IN":"p.b"}}}}}}}}"#
            ),
            &[r#"["GO","OUT","IN","OUT","GO"]"#],
            "{}",
        ));
        out.push(named(
            format!("history node id {name}"),
            history_id,
            format!(
                r##"{{"id":"m","initial":"x","states":{{"p":{{"initial":"a","on":{{"OUT":"x"}},"states":{{"a":{{"on":{{"NEXT":"b"}}}},"b":{{}},"h":{{"type":"history","id":"{name}"}}}}}},"x":{{"on":{{"GO":"#{name}","IN":"p.b"}}}}}}}}"##
            ),
            &[r#"["GO","OUT","IN","OUT","GO"]"#],
            "{}",
        ));
        out.push(named(
            format!("event name {name}"),
            Carried,
            format!(
                r#"{{"id":"m","initial":"s","states":{{"s":{{"on":{{"{name}":{{"actions":["act"]}},"other":{{"target":"t"}}}}}},"t":{{"on":{{"{name}":"s"}}}}}}}}"#
            ),
            &[&format!(r#"["{name}","other","{name}","zz"]"#)],
            "{}",
        ));
    }

    // After keys.
    let whole = Refused("XStateMismatch::Delay");
    out.push(named(
        "after key with leading zeros",
        Carried,
        r#"{"id":"m","initial":"a","states":{"a":{"after":{"01000":"b"}},"b":{"type":"final"}}}"#,
        &[r#"[{"advance":999},{"advance":1}]"#],
        "{}",
    ));
    for (first, second) in [
        ("2000", "01000"),
        ("01000", "2000"),
        ("0250", "0100"),
        ("250", "0100"),
    ] {
        out.push(named(
            format!("after keys {first} and {second}"),
            Carried,
            format!(
                r#"{{"id":"m","initial":"a","states":{{"a":{{"after":{{"{first}":{{"actions":["first"]}},"{second}":{{"actions":["second"]}}}}}}}}}}"#
            ),
            &[
                r#"[{"advance":5000}]"#,
                r#"[{"advance":100},{"advance":150},{"advance":750},{"advance":1000}]"#,
            ],
            "{}",
        ));
    }
    out.push(named(
        "after key with a fraction",
        whole,
        r#"{"id":"m","initial":"a","states":{"a":{"after":{"1.5":"b"}},"b":{"type":"final"}}}"#,
        &[r#"[{"advance":1},{"advance":0.5}]"#],
        "{}",
    ));
    out.push(named(
        "after keys 1000 and 1e3",
        whole,
        r#"{"id":"m","initial":"a","states":{"a":{"after":{"1000":{"actions":["k1"]},"1e3":{"actions":["k2"]}}}}}"#,
        &[r#"[{"advance":1000}]"#],
        "{}",
    ));
    for (first, second) in [("1000", "01000"), ("01000", "1000")] {
        out.push(named(
            format!("after keys {first} and {second}"),
            Refused("XStateMismatch::DelayCollision"),
            format!(
                r#"{{"id":"m","initial":"a","states":{{"a":{{"after":{{"{first}":{{"actions":["k1"]}},"{second}":{{"actions":["k2"]}}}}}}}}}}"#
            ),
            &[r#"[{"advance":1000}]"#],
            "{}",
        ));
    }
    // With a guard that fails on the first-listed key, XState runs the
    // other key's transition twice, once for each timer.
    out.push(named(
        "after keys 1000 and 01000, the first with a guard",
        Refused("XStateMismatch::DelayCollision"),
        r#"{"id":"m","initial":"a","states":{"a":{"after":{"1000":{"guard":"g","actions":["k1"]},"01000":{"actions":["k2"]}}}}}"#,
        &[r#"[{"advance":1000}]"#],
        r#"{"g":false}"#,
    ));
    out.push(named(
        "after key that is empty",
        Refused("XStateMismatch::Delay"),
        r#"{"id":"m","initial":"a","states":{"a":{"after":{"":"b"}},"b":{"type":"final"}}}"#,
        &[r#"[{"advance":1}]"#],
        "{}",
    ));

    // A parallel state among the targets of one transition, and targets
    // that are not in separate regions.
    let regions = r##""states":{"r1":{"entry":["enR1"],"initial":"a","states":{"a":{"id":"a","entry":["enA"],"on":{"N1":"b"A_GO}},"b":{"id":"b","entry":["enB"],"on":{"N1":"a"}}}},"r2":{"id":"r2","entry":["enR2"],"initial":"x","states":{"x":{"id":"x","entry":["enX"],"on":{"N2":"y"}},"y":{"id":"y","entry":["enY"],"on":{"N2":"x"}}}}}"##;
    let from_outside = |targets: &str| {
        format!(
            r##"{{"id":"m","initial":"s","states":{{"s":{{"on":{{"GO":{{"target":{targets}}}}}}},"P":{{"id":"P","type":"parallel","entry":["enP"],"exit":["exP"],"on":{{"OUT":"s"}},{}}}}}}}"##,
            regions.replace("A_GO", "")
        )
    };
    let from_inside = |targets: &str| {
        format!(
            r##"{{"id":"m","initial":"P","states":{{"P":{{"id":"P","type":"parallel","entry":["enP"],"exit":["exP"],{}}}}}}}"##,
            regions.replace("A_GO", &format!(r#","GO":{{"target":{targets}}}"#))
        )
    };
    let from_itself = |targets: &str| {
        format!(
            r##"{{"id":"m","initial":"P","states":{{"P":{{"id":"P","type":"parallel","entry":["enP"],"exit":["exP"],"on":{{"GO":{{"target":{targets},"reenter":true}}}},{}}}}}}}"##,
            regions.replace("A_GO", "")
        )
    };
    let walk = [r#"["GO","N2","N1","OUT","GO","GO"]"#];
    let clash = Refused("XStateMismatch::TargetSet");
    for (targets, expect) in [
        (r##"["#y","#P"]"##, clash),
        (r##"["#b","#y","#P"]"##, clash),
        (r##"["#b","#y"]"##, Carried),
        (r##"["#y","#y"]"##, Carried),
        (r##"["#P","#y"]"##, clash),
        (r##"["#b","#P","#y"]"##, clash),
        (r##"["#x","#y"]"##, clash),
        (r##"["#r2","#y"]"##, clash),
        (r##"["#y","#r2"]"##, clash),
    ] {
        out.push(named(
            format!("targets {targets} from outside"),
            expect,
            from_outside(targets),
            &walk,
            "{}",
        ));
    }
    // From inside a region, targets that all lie in the parallel state have
    // it as their domain, which the importer refuses for another reason.
    for (targets, expect) in [
        (r##"["#y","#P"]"##, clash),
        (r##"["#b","#y","#P"]"##, clash),
        (r##"["#b","#y"]"##, Refused("XStateMismatch::Domain")),
        (r##"["#P","#y"]"##, clash),
        (r##"["#b","#P","#y"]"##, clash),
        (r##"["#x","#y"]"##, clash),
        (r##"["#r2","#y"]"##, clash),
    ] {
        out.push(named(
            format!("targets {targets} from inside a region"),
            expect,
            from_inside(targets),
            &walk,
            "{}",
        ));
    }
    out.push(named(
        "targets [\"#y\",\"#P\"] from the parallel state with reenter",
        clash,
        from_itself(r##"["#y","#P"]"##),
        &walk,
        "{}",
    ));
    out.push(named(
        "targets [\"#P\",\"#y\"] from the parallel state with reenter",
        clash,
        from_itself(r##"["#P","#y"]"##),
        &walk,
        "{}",
    ));
    for (targets, expect) in [(r##"["#c","#d"]"##, clash), (r##"["#d","#c"]"##, clash)] {
        out.push(named(
            format!("targets {targets}, a compound state and its child"),
            expect,
            format!(
                r##"{{"id":"m","initial":"s","states":{{"s":{{"on":{{"GO":{{"target":{targets}}}}}}},"c":{{"id":"c","initial":"a","on":{{"OUT":"s"}},"states":{{"a":{{"on":{{"N":"d"}}}},"d":{{"id":"d","on":{{"N":"a"}}}}}}}}}}}}"##
            ),
            &[r#"["GO","N","OUT","GO"]"#],
            "{}",
        ));
    }

    // A transition of a compound state into a deep history state of the
    // state above it. Without reenter XState's domain is the source or the
    // parent, by what the history restores; the refusal names that form.
    let into_deep_history = |transition: &str| {
        format!(
            r##"{{"id":"m","initial":"p","states":{{"p":{{"initial":"s","on":{{"OUT":"q"}},"states":{{"h":{{"type":"history","history":"deep","target":"s.a"}},"s":{{"initial":"a","entry":["enS"],"exit":["exS"],"on":{{"BACK":{transition}}},"states":{{"a":{{"on":{{"N":"b"}}}},"b":{{"on":{{"P":"a"}}}}}}}}}}}},"q":{{"on":{{"IN":"p"}}}}}}}}"##
        )
    };
    let back = [r#"["BACK","N","BACK","OUT","IN","BACK"]"#];
    out.push(named(
        "transition of a compound state into a deep history state above it, without reenter",
        Refused("XStateMismatch::NoReenter"),
        into_deep_history(r##""#m.p.h""##),
        &back,
        "{}",
    ));
    out.push(named(
        "transition of a compound state into a deep history state above it, with reenter",
        Carried,
        into_deep_history(r##"{"target":"#m.p.h","reenter":true}"##),
        &back,
        "{}",
    ));

    // Guards and actions named as a property of Object.prototype: XState
    // runs the implementation given under the name, as under any name.
    for name in PROTOTYPE_NAMES {
        for answer in [true, false] {
            out.push(named(
                format!("guard named {name}, {answer}"),
                Carried,
                format!(
                    r#"{{"id":"m","initial":"a","states":{{"a":{{"on":{{"GO":[{{"guard":"{name}","target":"b","actions":["took"]}},{{"target":"c"}}]}}}},"b":{{"type":"final"}},"c":{{"type":"final"}}}}}}"#
                ),
                &[r#"["GO"]"#],
                &format!(r#"{{"{name}":{answer}}}"#),
            ));
        }
        out.push(named(
            format!("action named {name}"),
            Carried,
            format!(
                r#"{{"id":"m","initial":"a","states":{{"a":{{"entry":["{name}"],"exit":[{{"type":"{name}","params":{{"k":"v"}}}}],"on":{{"GO":{{"target":"b","actions":["before","{name}","after"]}}}}}},"b":{{"type":"final"}}}}}}"#
            ),
            &[r#"["GO"]"#],
            "{}",
        ));
    }

    // An action's params: the chart holds a param as text, so a value that
    // is not a string would come back as a string, and params that are null
    // or empty as no params.
    let with_action = |action: &str| {
        format!(
            r#"{{"id":"m","initial":"a","states":{{"a":{{"entry":[{action}],"on":{{"go":{{"target":"b","actions":[{action}]}}}}}},"b":{{"type":"final"}}}}}}"#
        )
    };
    let unheld = Refused("InvalidValue");
    for (what, action, expect) in [
        (
            "a string",
            r#"{"type":"notify","params":{"count":"3"}}"#,
            Carried,
        ),
        (
            "a number",
            r#"{"type":"notify","params":{"count":3}}"#,
            unheld,
        ),
        (
            "an object",
            r#"{"type":"notify","params":{"deep":{"k":[1]}}}"#,
            unheld,
        ),
        (
            "without an entry",
            r#"{"type":"notify","params":{}}"#,
            unheld,
        ),
        ("null", r#"{"type":"notify","params":null}"#, unheld),
    ] {
        out.push(named(
            format!("action params: {what}"),
            expect,
            with_action(action),
            &[r#"["go"]"#],
            "{}",
        ));
    }
    out
}

/// Named machines kept as data: every file of `tests/xstate_named`
/// is a list of `{name, expect, machine, sequences, guards}`, where
/// `expect` is `Carried` or `Refused: ` and the name of the refusal, and
/// `machine` is the machine as text. Each holds a form the bridge once
/// treated otherwise, with what it must do with it now.
fn named_machines_from_files() -> Vec<Subject> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/xstate_named");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&root)
        .unwrap_or_else(|e| panic!("{}: {e}", root.display()))
        .flatten()
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|e| e == "json"))
        .collect();
    files.sort();
    let mut out = vec![];
    for file in files {
        let text = std::fs::read_to_string(&file).unwrap();
        let list: Vec<Value> =
            serde_json::from_str(&text).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
        for entry in list {
            let expect = match entry["expect"].as_str() {
                Some("Carried") => Expect::Carried,
                Some(other) => match other.strip_prefix("Refused: ") {
                    // The name lives as long as the test.
                    Some(name) => Expect::Refused(Box::leak(name.to_string().into_boxed_str())),
                    None => panic!("{}: {other}", file.display()),
                },
                None => panic!("{}: an entry without expect", file.display()),
            };
            let sequences: Vec<String> = entry["sequences"]
                .as_array()
                .into_iter()
                .flatten()
                .map(Value::to_string)
                .collect();
            let sequences: Vec<&str> = sequences.iter().map(String::as_str).collect();
            let guards = match &entry["guards"] {
                Value::Null => "{}".to_string(),
                table => table.to_string(),
            };
            out.push(named(
                entry["name"].as_str().unwrap(),
                expect,
                entry["machine"].as_str().unwrap(),
                &sequences,
                &guards,
            ));
        }
    }
    out
}

/// The machines of one seed's stream, named by the seed and their place.
fn generated_subjects(
    seed: u64,
    count: usize,
    width: Width,
    name: impl Fn(usize) -> String,
) -> Vec<Subject> {
    let mut rng = Rng(seed);
    (0..count)
        .map(|i| {
            let machine = generate(&mut rng, width);
            Subject {
                name: name(i),
                text: machine.to_string(),
                machine,
                own: vec![],
                expect: None,
            }
        })
        .collect()
}

#[test]
fn round_trip_through_xstate() {
    let Some(oracle) = oracle_or_skip("round_trip_through_xstate") else {
        return;
    };
    let mut subjects = named_machines();
    subjects.extend(named_machines_from_files());
    subjects.extend(case_subjects(&oracle));
    subjects.extend(example_subjects());
    // The machines the generator made from this seed before it was widened,
    // then the wide machines of the same seed.
    subjects.extend(generated_subjects(
        FIRST_SET_SEED,
        FIRST_SET_MACHINES,
        Width::Plain,
        |i| format!("generated {i}"),
    ));
    subjects.extend(generated_subjects(
        FIRST_SET_SEED,
        FIRST_SET_MACHINES,
        Width::Wide,
        |i| format!("generated wide {i}"),
    ));
    round_trip(&oracle, subjects, "xstate-oracle-round-trip.json");
}

#[test]
fn round_trip_of_the_second_set() {
    let Some(oracle) = oracle_or_skip("round_trip_of_the_second_set") else {
        return;
    };
    let mut subjects = vec![];
    for seed in SECOND_SET_SEEDS {
        subjects.extend(generated_subjects(
            seed,
            SECOND_SET_MACHINES_PER_SEED,
            Width::Wide,
            |i| format!("generated {seed:016x} {i}"),
        ));
    }
    round_trip(
        &oracle,
        subjects,
        "xstate-oracle-round-trip-second-set.json",
    );
}

/// The machines per seed and the seeds that a value of [`SEEDS_VAR`] names.
fn seeds_named(value: &str) -> Result<(usize, Vec<u64>), String> {
    let (count, seeds) = value
        .split_once(':')
        .ok_or("no colon between the number of machines per seed and the seeds")?;
    let count: usize = count
        .trim()
        .parse()
        .map_err(|e| format!("the number of machines per seed, {count:?}: {e}"))?;
    if count == 0 {
        return Err("no machine per seed".to_string());
    }
    let mut out = vec![];
    for seed in seeds.split(',') {
        let digits = seed.trim().replace('_', "");
        let digits = digits
            .strip_prefix("0x")
            .or_else(|| digits.strip_prefix("0X"))
            .unwrap_or(&digits);
        let seed =
            u64::from_str_radix(digits, 16).map_err(|e| format!("the seed {seed:?}: {e}"))?;
        // The generator's state never leaves zero.
        if seed == 0 {
            return Err("a seed of zero".to_string());
        }
        out.push(seed);
    }
    Ok((count, out))
}

#[test]
fn seeds_are_named_as_a_count_and_a_list_in_hexadecimal() {
    assert_eq!(
        seeds_named("100:62c0c15cbccac7e5,0x7075_3575_FC95_F5FD, 1f"),
        Ok((
            100,
            vec![0x62C0_C15C_BCCA_C7E5, 0x7075_3575_FC95_F5FD, 0x1F]
        ))
    );
    for wrong in [
        "",
        "100",
        "100:",
        ":1f",
        "0:1f",
        "x:1f",
        "100:1f,",
        "100:0",
        "100:g",
        "100:1f;2f",
    ] {
        assert!(seeds_named(wrong).is_err(), "{wrong:?}");
    }
}

#[test]
fn round_trip_of_the_seeds_named() {
    let Some(oracle) = oracle_or_skip("round_trip_of_the_seeds_named") else {
        return;
    };
    let Ok(value) = std::env::var(SEEDS_VAR) else {
        println!("round_trip_of_the_seeds_named skipped: {SEEDS_VAR} is not set");
        return;
    };
    let (count, seeds) = seeds_named(&value).unwrap_or_else(|e| panic!("{SEEDS_VAR}: {e}"));
    println!(
        "seeds named: {count} machines from each of {} seeds: {}",
        seeds.len(),
        seeds
            .iter()
            .map(|seed| format!("{seed:016x}"))
            .collect::<Vec<_>>()
            .join(",")
    );
    let mut subjects = vec![];
    for seed in seeds {
        subjects.extend(generated_subjects(seed, count, Width::Widest, |i| {
            format!("generated {seed:016x} {i}")
        }));
    }
    round_trip(
        &oracle,
        subjects,
        "xstate-oracle-round-trip-seeds-named.json",
    );
}

/// Import and export every subject the strict importer accepts, run both
/// machines over the same sequences in XState, and fail on a difference.
/// The sequences of a subject come from a seed of its name, so they do not
/// move when another subject is added or refused.
fn round_trip(oracle: &Oracle, subjects: Vec<Subject>, report_file: &str) {
    let mut tally = Tally::default();
    let mut pairs = vec![];
    // The named machines the importer did not treat as they expect.
    let mut unexpected = vec![];
    for subject in subjects {
        tally.subjects += 1;
        let generated = subject.name.starts_with("generated");
        let (chart, departed) = match parse_xstate_untrusted(&subject.text, &InputLimits::default())
        {
            Ok(chart) => (chart, None),
            Err(e) => {
                tally.refused_by_import += 1;
                let name = refusal_name(&e);
                let as_expected = match subject.expect {
                    None => true,
                    Some(Expect::Refused(expected)) => expected == name,
                    Some(Expect::Carried) => false,
                };
                if !as_expected {
                    unexpected.push(json!({
                        "subject": subject.name,
                        "expected": format!("{:?}", subject.expect),
                        "refused": e.to_string(),
                    }));
                }
                if generated {
                    *tally.generated_refusals.entry(name.clone()).or_default() += 1;
                } else {
                    tally.outcomes.insert(
                        subject.name.clone(),
                        format!("refused by the strict importer: {name}"),
                    );
                }
                *tally.refusals.entry(name).or_default() += 1;
                // A departure is compared through the lenient importer; one
                // the lenient importer refuses too is reported, never left out.
                let Some(d) = departure(&e) else {
                    continue;
                };
                let chart = match parse_xstate(&subject.text) {
                    Ok(chart) => chart,
                    Err(lenient) => {
                        tally.departures_unread.push(json!({
                            "subject": subject.name,
                            "departure": d,
                            "lenient": lenient.to_string(),
                        }));
                        continue;
                    }
                };
                *tally.departures.entry(d).or_default() += 1;
                (chart, Some(d))
            }
        };
        if let (Some(Expect::Refused(name)), None) = (subject.expect, departed) {
            unexpected.push(json!({
                "subject": subject.name,
                "expected": format!("refused: {name}"),
                "accepted": true,
            }));
        }
        let exported = match to_xstate(&chart) {
            Ok(text) => text,
            Err(e) => {
                tally
                    .outcomes
                    .insert(subject.name.clone(), "refused by the exporter".to_string());
                tally
                    .refused_by_export
                    .push((subject.name.clone(), e.to_string()));
                continue;
            }
        };
        if !generated {
            let outcome = match departed {
                None => "compared".to_string(),
                Some(d) => format!(
                    "refused by the strict importer: {d}; compared through the lenient importer"
                ),
            };
            tally.outcomes.insert(subject.name.clone(), outcome);
        }
        let mut sequences = subject.own.clone();
        let mut rng = Rng(seed_of(&subject.name));
        sequences.extend(generated_sequences(&subject.machine, &mut rng));
        pairs.push(Pair {
            forms: if generated {
                forms(&subject.machine)
            } else {
                BTreeSet::new()
            },
            name: subject.name,
            naming: ImportNaming::of(&subject.machine),
            level: own_level(&subject.machine),
            m: one_line(&subject.text),
            m2: one_line(&exported),
            sequences,
            #[cfg(feature = "interpret")]
            departure: departed,
            #[cfg(feature = "interpret")]
            chart,
        });
    }

    // Each machine runs in a process of its own, so a machine the runtime
    // cannot finish is reported and the others still run.
    let next = std::sync::atomic::AtomicUsize::new(0);
    let results: std::sync::Mutex<Vec<Option<Outcome>>> =
        std::sync::Mutex::new(pairs.iter().map(|_| None).collect());
    std::thread::scope(|scope| {
        for _ in 0..WORKERS {
            scope.spawn(|| {
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                    let Some(pair) = pairs.get(i) else { break };
                    let mut inputs = vec![];
                    for s in &pair.sequences {
                        inputs.push(input(&pair.m, s));
                        inputs.push(input(&pair.m2, s));
                    }
                    let result = oracle.try_run(&inputs);
                    results.lock().unwrap()[i] = Some(result);
                }
            });
        }
    });
    let results = results.into_inner().unwrap();

    let mut differences = vec![];
    let mut failures = vec![];
    let mut documented_seen: BTreeMap<&str, usize> = BTreeMap::new();
    let mut ran = vec![];
    for (pair, result) in pairs.iter().zip(results) {
        let outputs = match result.expect("every machine was run") {
            Ok(outputs) => outputs,
            Err(e) => {
                failures.push(json!({ "subject": pair.name, "machine": serde_json::from_str::<Value>(&pair.m).unwrap(), "failure": e }));
                continue;
            }
        };
        let mut at = 0;
        let mut shown = false;
        for s in &pair.sequences {
            let a = to_run(&outputs[at], &pair.naming);
            let b = to_run(&outputs[at + 1], &ExportBelow(pair.level.as_deref()));
            at += 2;
            tally.sequences += 1;
            tally.steps += a.as_ref().map(Vec::len).unwrap_or(1);
            // One difference per machine is enough to show it.
            if let Some(step) = first_difference(&a, &b) {
                let machine: Value = serde_json::from_str(&pair.m).unwrap();
                if let Some(why) = documented(&machine, s, step) {
                    *documented_seen.entry(why).or_default() += 1;
                    continue;
                }
            }
            if !shown && first_difference(&a, &b).is_some() {
                shown = true;
                let (short, a, b) = minimise(oracle, pair, s);
                let step = first_difference(&a, &b).unwrap_or(0);
                differences.push(json!({
                    "subject": pair.name,
                    "machine": serde_json::from_str::<Value>(&pair.m).unwrap(),
                    "export": serde_json::from_str::<Value>(&pair.m2).unwrap(),
                    "events": short.events,
                    "guards": short.guards,
                    "step": step,
                    "xstate_on_machine": describe(&a, step),
                    "xstate_on_export": describe(&b, step),
                }));
            }
        }
        ran.push((pair, outputs));
    }
    #[cfg(feature = "interpret")]
    let interpreter = beside_xstate(&ran);
    #[cfg(not(feature = "interpret"))]
    let interpreter = {
        let _ = &ran;
        json!("not run: the feature interpret is off")
    };

    // How many of the generated machines that were compared hold each form
    // of the wide generator.
    let mut forms_compared: BTreeMap<&str, usize> = BTreeMap::new();
    for form in pairs.iter().flat_map(|p| &p.forms) {
        *forms_compared.entry(form).or_default() += 1;
    }
    let report = json!({
        "subjects": tally.subjects,
        "refused_by_strict_import": tally.refused_by_import,
        "refusals_by_name": tally.refusals,
        "refusals_of_generated_machines_by_name": tally.generated_refusals,
        "refused_by_export": tally.refused_by_export,
        "refused_for_a_departure_and_compared_through_the_lenient_importer": tally.departures,
        "refused_for_a_departure_and_by_the_lenient_importer": tally.departures_unread,
        "machines_compared": pairs.len(),
        "generated_compared": pairs.iter().filter(|p| p.name.starts_with("generated")).count(),
        "forms_of_the_generated_machines_compared": forms_compared,
        "sequences": tally.sequences,
        "steps": tally.steps,
        "documented_differences_seen": documented_seen,
        "oracle_failures": failures,
        "named_machines_not_as_expected": unexpected,
        "differences": differences,
        "outcomes_of_the_subjects_not_generated": tally.outcomes,
        "interpreter": interpreter,
    });
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(report_file);
    std::fs::write(&path, serde_json::to_string_pretty(&report).unwrap()).unwrap();
    println!(
        "round trip: {} machines compared ({} refused by the strict importer, {} of them for a departure and compared through the lenient importer, {} by the exporter), {} sequences, {} steps, {} sequences showing a documented difference, {} named machines not as expected, {} differences; report at {}",
        pairs.len(),
        tally.refused_by_import,
        tally.departures.values().sum::<usize>(),
        tally.refused_by_export.len(),
        tally.sequences,
        tally.steps,
        documented_seen.values().sum::<usize>(),
        unexpected.len(),
        differences.len(),
        path.display()
    );
    if let Some(line) = report["interpreter"]["line"].as_str() {
        println!("{line}");
    }
    assert!(
        tally.refused_by_export.is_empty()
            && tally.departures_unread.is_empty()
            && differences.is_empty()
            && failures.is_empty()
            && unexpected.is_empty(),
        "the round trip through XState differs; see {}",
        path.display()
    );
    assert!(
        report["interpreter"]["differences"]
            .as_array()
            .is_none_or(Vec::is_empty)
            && report["interpreter"]["not_run"]
                .as_array()
                .is_none_or(Vec::is_empty),
        "the interpreter's run differs from XState's otherwise than stated; see {}",
        path.display()
    );
}

/// Run the chart of every machine compared in the interpreter over the
/// machine's sequences, beside XState's run of the machine, and count how
/// each sequence compares: every step agreeing, both runs ending in an
/// error, a stated difference by name, or another difference, reported
/// with its machine, its events and both steps.
#[cfg(feature = "interpret")]
fn beside_xstate(ran: &[(&Pair, Vec<Value>)]) -> Value {
    let started = std::time::Instant::now();
    let mut machines = 0;
    let mut sequences = 0;
    let mut steps = 0;
    let mut agree = 0;
    let mut both_fail = 0;
    let mut stated: BTreeMap<&str, usize> = BTreeMap::new();
    // For each departure, its machines and what their sequences showed.
    let mut departures: BTreeMap<&str, BTreeMap<String, usize>> = BTreeMap::new();
    let mut differences = vec![];
    let mut not_run = vec![];
    for (pair, outputs) in ran {
        let machine: Value = serde_json::from_str(&pair.m).unwrap();
        let ir = match scxml::resolve(&pair.chart) {
            Ok(ir) => ir,
            Err(e) => {
                not_run.push(json!({ "subject": pair.name, "resolve": e.to_string() }));
                continue;
            }
        };
        // Each machine runs in a thread of its own, joined with a bound, so
        // that a run the interpreter could not finish is reported.
        let (send, receive) = mpsc::channel();
        let job = (
            ir,
            pair.sequences.clone(),
            pair.level.clone(),
            machine.clone(),
        );
        std::thread::spawn(move || {
            let (ir, sequences, level, _) = &job;
            let runs: Vec<Result<beside::ChartRun, String>> = sequences
                .iter()
                .map(|s| beside::run(ir, s, level.as_deref(), 0))
                .collect();
            let _ = send.send((job, runs));
        });
        let Ok(((ir, _, _, _), runs)) = receive.recv_timeout(Duration::from_secs(60)) else {
            not_run.push(json!({ "subject": pair.name, "interpreter": "ran longer than 60 s" }));
            continue;
        };
        machines += 1;
        if let Some(d) = pair.departure {
            *departures
                .entry(d)
                .or_default()
                .entry("machines".to_string())
                .or_default() += 1;
        }
        let mut shown = false;
        for (k, (sequence, run)) in pair.sequences.iter().zip(runs).enumerate() {
            sequences += 1;
            let xstate = to_run(&outputs[2 * k], &pair.naming);
            let run = match run {
                Ok(run) => run,
                Err(e) => {
                    not_run.push(json!({ "subject": pair.name, "interpreter": e }));
                    break;
                }
            };
            let Ok(xstate) = xstate else {
                differences.push(json!({ "subject": pair.name, "xstate": "refused the machine" }));
                break;
            };
            let verdict = beside::verdict(&machine, sequence, &ir, &xstate, &run, pair.departure);
            if let Some(d) = pair.departure {
                let shown = match &verdict {
                    beside::Verdict::Agree => "sequences alike".to_string(),
                    beside::Verdict::BothFail(_) => {
                        "sequences ending in an error in both".to_string()
                    }
                    beside::Verdict::Stated(name, _) => format!("sequences showing: {name}"),
                    beside::Verdict::Differ(_) => "sequences differing otherwise".to_string(),
                };
                *departures.entry(d).or_default().entry(shown).or_default() += 1;
            }
            steps += match verdict {
                beside::Verdict::Agree => run.steps.len(),
                beside::Verdict::BothFail(at)
                | beside::Verdict::Stated(_, at)
                | beside::Verdict::Differ(at) => at + 1,
            };
            match verdict {
                beside::Verdict::Agree => agree += 1,
                beside::Verdict::BothFail(_) => both_fail += 1,
                beside::Verdict::Stated(name, _) => *stated.entry(name).or_default() += 1,
                beside::Verdict::Differ(at) => {
                    // One difference per machine is enough to show it.
                    if !shown {
                        shown = true;
                        differences.push(json!({
                            "subject": pair.name,
                            "departure": pair.departure,
                            "machine": machine,
                            "events": sequence.events,
                            "guards": sequence.guards,
                            "step": at,
                            "xstate": describe(&Ok(xstate.clone()), at),
                            "interpreter": describe(&Ok(run.steps.clone()), at),
                        }));
                    }
                }
            }
        }
    }
    let line = format!(
        "beside the interpreter: {machines} machines compared ({} refused by the strict importer for a departure, read by the lenient one), {sequences} sequences, {steps} steps, {agree} sequences alike, {both_fail} ending in an error in both, {} showing a stated difference, {} differences, {} machines not run; {} ms",
        departures
            .values()
            .map(|d| d.get("machines").copied().unwrap_or(0))
            .sum::<usize>(),
        stated.values().sum::<usize>(),
        differences.len(),
        not_run.len(),
        started.elapsed().as_millis()
    );
    json!({
        "line": line,
        "machines_compared": machines,
        "sequences": sequences,
        "steps": steps,
        "sequences_alike": agree,
        "sequences_ending_in_an_error_in_both": both_fail,
        "stated_differences": stated,
        "departures_read_by_the_lenient_importer": departures,
        "stated_reasons": beside::STATED
            .iter()
            .map(|d| json!({ "name": d.name, "reason": d.reason }))
            .collect::<Vec<_>>(),
        "differences": differences,
        "not_run": not_run,
    })
}

/// Generated event sequences for a machine: every event name it holds and
/// two that match nothing, in seeded random orders, with the clock moved
/// where it has delays.
fn generated_sequences(machine: &Value, rng: &mut Rng) -> Vec<Sequence> {
    sequences(machine, rng, 6, 12)
}

// ---------------------------------------------------------------------------
// Documented differences

/// Run one machine and return its steps by chart id.
fn run_one(oracle: &Oracle, machine: &Value, events: &[Value], naming: &dyn Naming) -> Run {
    let machine = machine.to_string();
    let machine = machine.as_str();
    let sequence = Sequence {
        events: events.to_vec(),
        guards: json!({}),
    };
    to_run(&oracle.run(&[input(machine, &sequence)])[0], naming)
}

fn export_of(text: &str) -> Value {
    let chart = parse_xstate(text).unwrap();
    serde_json::from_str(&to_xstate(&chart).unwrap()).unwrap()
}

fn states(run: &Run, step: usize) -> BTreeSet<String> {
    run.as_ref().unwrap()[step].states.clone()
}

fn actions(run: &Run, step: usize) -> Vec<Value> {
    run.as_ref().unwrap()[step].actions.clone()
}

fn set(items: &[&str]) -> BTreeSet<String> {
    items.iter().map(|s| s.to_string()).collect()
}

/// Run one check, keeping its failure instead of stopping at it.
fn check(failures: &mut Vec<String>, name: &str, f: impl FnOnce()) {
    if let Err(e) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)) {
        let text = e
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()))
            .unwrap_or_default();
        failures.push(format!("{name}: {text}"));
    }
}

/// Run a machine in XState and the chart a reader reads from it in the
/// interpreter, over the same events and guards: XState's run, the
/// interpreter's, and how they compare when XState ran the machine.
#[cfg(feature = "interpret")]
fn beside_once(
    oracle: &Oracle,
    text: &str,
    strict: bool,
    events: &[Value],
    guards: Value,
) -> (Run, beside::ChartRun, Option<beside::Verdict>) {
    let machine: Value = serde_json::from_str(text).unwrap();
    let sequence = Sequence {
        events: events.to_vec(),
        guards,
    };
    let xstate = to_run(
        &oracle.run(&[input(&one_line(text), &sequence)])[0],
        &ImportNaming::of(&machine),
    );
    let chart = if strict {
        parse_xstate_untrusted(text, &InputLimits::default())
    } else {
        parse_xstate(text)
    }
    .unwrap_or_else(|e| panic!("{text}: {e}"));
    let ir = scxml::resolve(&chart).unwrap();
    let ours = beside::run(&ir, &sequence, own_level(&machine).as_deref(), 0).unwrap();
    let departure = departure_of(text);
    let verdict = xstate
        .as_ref()
        .ok()
        .map(|steps| beside::verdict(&machine, &sequence, &ir, steps, &ours, departure));
    (xstate, ours, verdict)
}

/// The stated difference of this name, at this step.
#[cfg(feature = "interpret")]
fn stated_at(name: &str, step: usize) -> Option<beside::Verdict> {
    let stated = beside::STATED
        .iter()
        .find(|d| d.name.starts_with(name))
        .unwrap();
    Some(beside::Verdict::Stated(stated.name, step))
}

#[test]
fn documented_differences() {
    let Some(oracle) = oracle_or_skip("documented_differences") else {
        return;
    };

    let mut failures: Vec<String> = vec![];

    // An exact key `a` comes back as the wildcard key `a.*`: in XState the
    // machine read takes the event `a` only, its export also `a.b`.
    check(
        &mut failures,
        "an exact key comes back as a wildcard key",
        || {
            let text = r#"{"id": "m", "initial": "s", "states": {"s": {"on": {"a": "x"}}, "x": {"type": "final"}}}"#;
            if let Err(e) = parse_xstate_untrusted(text, &InputLimits::default()) {
                panic!("{e}");
            }
            let m: Value = serde_json::from_str(text).unwrap();
            let m2 = export_of(text);
            assert!(m2.to_string().contains("a.*"), "{m2}");
            let events = [json!("a.b"), json!("a")];
            let before = run_one(&oracle, &m, &events, &ImportNaming::of(&m));
            let after = run_one(&oracle, &m2, &events, &ExportNaming);
            assert_eq!(states(&before, 1), set(&["s"]));
            assert_eq!(states(&after, 1), set(&["x"]));
            assert_eq!(states(&before, 2), set(&["x"]));
        },
    );

    // A transition of a parallel state and one below it on one event: XState
    // runs only the lower one (`log`) and stays; the exporter refuses the
    // chart read from it, and so does the strict entry.
    check(
        &mut failures,
        "a parallel state and a state below it on one event",
        || {
            let text = r#"{"id": "m", "initial": "p", "states": {"p": {"type": "parallel", "on": {"go": "out"}, "states": {"r1": {"initial": "x", "states": {"x": {"on": {"go": {"actions": ["log"]}}}}}, "r2": {"initial": "y", "states": {"y": {}}}}}, "out": {}}}"#;
            let m: Value = serde_json::from_str(text).unwrap();
            let run = run_one(&oracle, &m, &[json!("go")], &ImportNaming::of(&m));
            assert_eq!(actions(&run, 1), vec![json!("log")]);
            assert_eq!(states(&run, 1), set(&["p", "r1", "x", "r2", "y"]));
            assert!(parse_xstate_untrusted(text, &InputLimits::default()).is_err());
            assert!(to_xstate(&parse_xstate(text).unwrap()).is_err());
        },
    );

    // A `*` transition below a delayed state takes XState's delay event, so
    // the delay never fires; every reader refuses such a machine.
    check(
        &mut failures,
        "a star transition below a delayed state",
        || {
            let text = r#"{"id": "m", "initial": "p", "states": {"p": {"initial": "c", "after": {"100": "late"}, "states": {"c": {"on": {"*": {"actions": ["star"]}}}}}, "late": {}}}"#;
            let m: Value = serde_json::from_str(text).unwrap();
            let run = run_one(
                &oracle,
                &m,
                &[json!({"advance": 100}), json!({"advance": 1000})],
                &ImportNaming::of(&m),
            );
            assert_eq!(actions(&run, 1), vec![json!("star")]);
            assert_eq!(states(&run, 2), set(&["p", "c"]));
            assert!(matches!(
                parse_xstate(text),
                Err(scxml::ScxmlError::XStateMismatch {
                    gap: scxml::XStateGap::WildcardBelowDelay { .. },
                    ..
                })
            ));
        },
    );

    // An eventless transition that changes nothing runs once per event in
    // XState, in the machine read and in its export alike.
    check(
        &mut failures,
        "an eventless transition that changes nothing",
        || {
            let text = r#"{"id": "m", "initial": "s", "states": {"s": {"always": {"actions": ["tick"]}, "on": {"go": {"actions": ["g"]}}}}}"#;
            let m: Value = serde_json::from_str(text).unwrap();
            let m2 = export_of(text);
            for (machine, naming) in [
                (&m, &ImportNaming::of(&m) as &dyn Naming),
                (&m2, &ExportNaming as &dyn Naming),
            ] {
                let run = run_one(&oracle, machine, &[json!("go"), json!("zz")], naming);
                assert_eq!(actions(&run, 0), vec![json!("tick")]);
                assert_eq!(actions(&run, 1), vec![json!("g"), json!("tick")]);
                // An event that nothing takes is a macrostep too.
                assert_eq!(actions(&run, 2), vec![json!("tick")]);
            }
        },
    );

    // A compound state without `initial`, which XState refuses at
    // createMachine, is read with its first child that is not a history
    // state, and its export runs from there; the strict entry refuses it.
    check(&mut failures, "a compound state without initial", || {
        let text = r#"{"id": "m", "initial": "p", "states": {"p": {"states": {"h": {"type": "history"}, "z": {}, "a": {}}}}}"#;
        let m: Value = serde_json::from_str(text).unwrap();
        assert!(run_one(&oracle, &m, &[], &ImportNaming::of(&m)).is_err());
        let m2 = export_of(text);
        assert_eq!(
            states(&run_one(&oracle, &m2, &[], &ExportNaming), 0),
            set(&["p", "z"])
        );
        assert!(parse_xstate_untrusted(text, &InputLimits::default()).is_err());
    });

    // A bare target that names no state below the source's parent is read
    // as a chart id; XState refuses it at createMachine.
    check(
        &mut failures,
        "a bare target that names no state below the parent",
        || {
            let text = r#"{"id": "m", "initial": "p", "states": {"p": {"initial": "a", "states": {"a": {"on": {"go": "q"}}}}, "q": {}}}"#;
            let m: Value = serde_json::from_str(text).unwrap();
            assert!(run_one(&oracle, &m, &[], &ImportNaming::of(&m)).is_err());
            let m2 = export_of(text);
            assert_eq!(
                states(&run_one(&oracle, &m2, &[json!("go")], &ExportNaming), 1),
                set(&["q"])
            );
        },
    );

    // An empty string inside a target array is a path that names the
    // source's parent: alone, the parent is entered again, in the machine
    // read and in its export alike. Beside a target below that parent,
    // XState enters two children of the parent, which no chart runs alike;
    // every entry refuses the machine.
    check(&mut failures, "an empty string in a target array", || {
        let text = r#"{"id": "m", "initial": "p", "states": {"p": {"initial": "a", "entry": ["enP"], "states": {"a": {"entry": ["enA"], "on": {"go": {"target": [""]}}}, "b": {}}}}}"#;
        let m: Value = serde_json::from_str(text).unwrap();
        let run = run_one(&oracle, &m, &[json!("go")], &ImportNaming::of(&m));
        let m2 = export_of(text);
        let run2 = run_one(&oracle, &m2, &[json!("go")], &ExportNaming);
        assert_eq!(actions(&run, 1), vec![json!("enP"), json!("enA")]);
        assert_eq!(
            run.as_ref().map(|r| r[1].clone()),
            run2.as_ref().map(|r| r[1].clone())
        );
        let both = text.replace(r#"[""]"#, r#"["", "b"]"#);
        let m: Value = serde_json::from_str(&both).unwrap();
        let run = run_one(&oracle, &m, &[json!("go")], &ImportNaming::of(&m));
        assert_eq!(states(&run, 1), set(&["p", "a", "b"]));
        assert!(matches!(
            parse_xstate(&both),
            Err(scxml::ScxmlError::XStateMismatch {
                gap: scxml::XStateGap::TargetSet { .. },
                ..
            })
        ));
        assert!(parse_xstate_untrusted(&both, &InputLimits::default()).is_err());
    });

    // A history state without a target directly under the machine enters
    // the machine's initial state.
    check(&mut failures, "a history state under the machine", || {
        let text = r#"{"id": "m", "initial": "a", "states": {"a": {"on": {"go": "b"}}, "b": {"on": {"back": "h"}}, "h": {"type": "history"}}}"#;
        let m: Value = serde_json::from_str(text).unwrap();
        let run = run_one(
            &oracle,
            &m,
            &[json!("go"), json!("back")],
            &ImportNaming::of(&m),
        );
        assert_eq!(states(&run, 2), set(&["a"]));
        // The lenient entries read it; SCXML has no such state, so the
        // strict entry refuses the machine and to_xstate the chart.
        let chart = parse_xstate(text).unwrap();
        assert!(to_xstate(&chart).is_err());
        assert!(parse_xstate_untrusted(text, &InputLimits::default()).is_err());
    });

    // A history state whose id is a property name of Object.prototype is
    // read; XState fails when it enters it before a record exists.
    check(
        &mut failures,
        "a history id named like a prototype property",
        || {
            let text = r#"{"id": "m", "initial": "a", "states": {"a": {"on": {"go": "p.h"}}, "p": {"initial": "x", "states": {"x": {}, "h": {"type": "history", "id": "constructor"}}}}}"#;
            let m: Value = serde_json::from_str(text).unwrap();
            assert!(parse_xstate(text).is_ok());
            let run = run_one(&oracle, &m, &[json!("go")], &ImportNaming::of(&m));
            assert!(run.as_ref().unwrap()[1].error, "{run:?}");
            assert!(parse_xstate_untrusted(text, &InputLimits::default()).is_err());
        },
    );

    // XState never raises `done.state.p` for the completion of p: the key is
    // read as written and means another thing to SCXML.
    check(&mut failures, "the key done.state.p", || {
        let text = r#"{"id": "m", "initial": "p", "states": {"p": {"initial": "a", "on": {"done.state.p": "q"}, "states": {"a": {"on": {"fin": "f"}}, "f": {"type": "final"}}}, "q": {}}}"#;
        let m: Value = serde_json::from_str(text).unwrap();
        let run = run_one(&oracle, &m, &[json!("fin")], &ImportNaming::of(&m));
        assert_eq!(states(&run, 1), set(&["p", "f"]));
        assert!(parse_xstate_untrusted(text, &InputLimits::default()).is_err());
    });

    // A string inside an array under `after` is a transition with no target
    // in XState, taken in place of the items after it. The lenient entry
    // reads it so, and its export runs alike; the strict entry refuses it.
    check(&mut failures, "a string inside an after array", || {
        let text = r##"{"id": "m", "initial": "s", "states": {"s": {"after": {"1000": ["#y", {"target": "#x"}]}}, "x": {"id": "x"}, "y": {"id": "y"}}}"##;
        let m: Value = serde_json::from_str(text).unwrap();
        let m2 = export_of(text);
        let events = [json!({"advance": 1000}), json!({"advance": 1000})];
        let before = run_one(&oracle, &m, &events, &ImportNaming::of(&m));
        let after = run_one(&oracle, &m2, &events, &ExportNaming);
        for step in [1, 2] {
            assert_eq!(states(&before, step), set(&["s"]));
            assert_eq!(states(&after, step), set(&["s"]));
        }
        assert!(parse_xstate_untrusted(text, &InputLimits::default()).is_err());
    });

    // A node id that is `*` is a wildcard in the node's own delay event:
    // the child takes its parent's delay in XState. The lenient entry reads
    // the id as any other, so its export fires the parent's delay; the
    // strict entry refuses the id.
    check(&mut failures, "a node id that is a wildcard", || {
        let text = r#"{"id": "m", "initial": "y", "states": {"y": {"after": {"1000": "z"}, "initial": "k", "states": {"k": {"id": "*", "after": {"1000": "w"}}, "w": {}}}, "z": {"type": "final"}}}"#;
        let m: Value = serde_json::from_str(text).unwrap();
        let m2 = export_of(text);
        let events = [json!({"advance": 1000})];
        let before = run_one(&oracle, &m, &events, &ImportNaming::of(&m));
        let after = run_one(&oracle, &m2, &events, &ExportNaming);
        assert_eq!(states(&before, 1), set(&["y", "w"]));
        assert_eq!(states(&after, 1), set(&["z"]));
        assert!(parse_xstate_untrusted(text, &InputLimits::default()).is_err());
    });

    // An initial that is the empty string is no initial: XState refuses the
    // machine at createMachine. The lenient entry reads it as absent and
    // takes the first child that is not a history state; the strict entry
    // refuses it.
    check(&mut failures, "an initial that is the empty string", || {
        let text = r#"{"id": "m", "initial": "p", "states": {"p": {"initial": "", "states": {"h": {"type": "history"}, "z": {}, "a": {}}}}}"#;
        let m: Value = serde_json::from_str(text).unwrap();
        assert!(run_one(&oracle, &m, &[], &ImportNaming::of(&m)).is_err());
        let m2 = export_of(text);
        assert_eq!(
            states(&run_one(&oracle, &m2, &[], &ExportNaming), 0),
            set(&["p", "z"])
        );
        assert!(parse_xstate_untrusted(text, &InputLimits::default()).is_err());
    });

    // A history target that is null: XState fails when it enters the
    // history state before a record exists. The lenient entry reads the
    // target as absent, so its export enters the parent's initial state;
    // the strict entry refuses it.
    check(&mut failures, "a history target that is null", || {
        let text = r#"{"id": "m", "initial": "x", "states": {"x": {"on": {"go": "p.h"}}, "p": {"initial": "a", "states": {"a": {}, "h": {"type": "history", "target": null}}}}}"#;
        let m: Value = serde_json::from_str(text).unwrap();
        let before = run_one(&oracle, &m, &[json!("go")], &ImportNaming::of(&m));
        assert!(before.as_ref().unwrap()[1].error, "{before:?}");
        let m2 = export_of(text);
        let after = run_one(&oracle, &m2, &[json!("go")], &ExportNaming);
        assert_eq!(states(&after, 1), set(&["p", "a"]));
        assert!(parse_xstate_untrusted(text, &InputLimits::default()).is_err());
    });

    // Each difference the comparison with the interpreter accepts, run in
    // XState and in the interpreter, and shown exactly.
    #[cfg(feature = "interpret")]
    {
        check(&mut failures, "the interpreter: an exact key", || {
            let text = r#"{"id": "m", "initial": "s", "states": {"s": {"on": {"a": "x"}}, "x": {"type": "final"}}}"#;
            let (xstate, ours, verdict) =
                beside_once(&oracle, text, true, &[json!("a.b"), json!("a")], json!({}));
            assert_eq!(states(&xstate, 1), set(&["s"]));
            assert_eq!(ours.steps[1].states, set(&["x"]));
            assert_eq!(ours.steps[1].status, "done");
            assert_eq!(verdict, stated_at("an exact key", 1));
        });
        check(
            &mut failures,
            "the interpreter: an eventless transition that changes nothing",
            || {
                let text = r#"{"id": "m", "initial": "s", "states": {"s": {"always": {"actions": ["tick"]}, "on": {"go": {"actions": ["g"]}}}}}"#;
                let (xstate, ours, verdict) =
                    beside_once(&oracle, text, true, &[json!("go")], json!({}));
                assert_eq!(actions(&xstate, 0), vec![json!("tick")]);
                assert_eq!(actions(&xstate, 1), vec![json!("g"), json!("tick")]);
                assert!(matches!(
                    ours.details[0].error,
                    Some(scxml::interpret::StepError::Livelock { .. })
                ));
                assert!(ours.steps.iter().all(|s| s.error && s.actions.is_empty()));
                assert_eq!(verdict, stated_at("an eventless transition", 0));
            },
        );
        check(&mut failures, "the interpreter: a bare target", || {
            let text = r#"{"id": "m", "initial": "p", "states": {"p": {"initial": "a", "states": {"a": {"on": {"go": "q"}}}}, "q": {}}}"#;
            let (xstate, ours, verdict) =
                beside_once(&oracle, text, false, &[json!("go")], json!({}));
            assert!(xstate.is_err());
            assert_eq!(verdict, None);
            assert_eq!(ours.steps[1].states, set(&["q"]));
            assert!(parse_xstate_untrusted(text, &InputLimits::default()).is_err());
        });
        check(
            &mut failures,
            "the interpreter: a star key beside a delay",
            || {
                let text = r#"{"id": "m", "initial": "p", "states": {"p": {"type": "parallel", "states": {"r1": {"initial": "a", "states": {"a": {"after": {"100": "b"}}, "b": {}}}, "r2": {"initial": "c", "states": {"c": {"on": {"*": {"actions": ["star"]}}}}}}}}}"#;
                let (xstate, ours, verdict) =
                    beside_once(&oracle, text, false, &[json!({"advance": 100})], json!({}));
                let after = set(&["p", "r1", "b", "r2", "c"]);
                assert_eq!(states(&xstate, 1), after);
                assert_eq!(actions(&xstate, 1), vec![json!("star")]);
                assert_eq!(ours.steps[1].states, after);
                assert!(ours.steps[1].actions.is_empty());
                assert_eq!(verdict, stated_at("a star key", 1));
                assert!(to_xstate(&parse_xstate(text).unwrap()).is_err());
            },
        );
        check(&mut failures, "the interpreter: a reserved raise", || {
            let text = r#"{"id": "m", "initial": "a", "states": {"a": {"on": {"go": "b"}}, "b": {"entry": [{"type": "scxml.raise", "params": {"event": "next"}}], "on": {"next": "c"}}, "c": {"on": {"back": "a"}}}}"#;
            let (xstate, ours, verdict) =
                beside_once(&oracle, text, true, &[json!("go")], json!({}));
            let raise = json!({"type": "scxml.raise", "params": {"event": "next"}});
            assert_eq!(states(&xstate, 1), set(&["b"]));
            assert_eq!(actions(&xstate, 1), vec![raise.clone()]);
            assert_eq!(ours.steps[1].states, set(&["c"]));
            assert_eq!(ours.steps[1].actions, vec![raise]);
            assert_eq!(verdict, stated_at("XState runs a reserved action", 1));
        });
        check(
            &mut failures,
            "the interpreter: a reserved invocation",
            || {
                let text = r#"{"id": "m", "initial": "a", "states": {"a": {"on": {"go": "b"}}, "b": {"entry": ["enterB", {"type": "scxml.invoke", "params": {"src": "child.scxml"}}], "on": {"back": "a"}}}}"#;
                let (xstate, ours, verdict) =
                    beside_once(&oracle, text, false, &[json!("go")], json!({}));
                let invoke = json!({"type": "scxml.invoke", "params": {"src": "child.scxml"}});
                assert_eq!(actions(&xstate, 1), vec![json!("enterB"), invoke]);
                assert_eq!(ours.steps[1].actions, vec![json!("enterB")]);
                assert_eq!(ours.steps[1].states, set(&["b"]));
                assert_eq!(verdict, stated_at("an invocation", 1));
            },
        );
        // The three departures the strict importer refuses and the lenient
        // importers read, each run in XState and in the interpreter on the
        // lenient reading.
        check(
            &mut failures,
            "the interpreter: eventless transitions in two regions",
            || {
                let text = r#"{"id":"m","initial":"p","states":{"p":{"type":"parallel","states":{"r1":{"initial":"a","states":{"a":{"on":{"go":"b"}},"b":{"always":{"target":"c","actions":["fromB"]}},"c":{}}},"r2":{"initial":"d","states":{"d":{"always":{"target":"e","guard":"onGo","actions":["fromD"]}},"e":{}}}}}}}"#;
                let guards = json!({"onGo": {"eventTypes": ["go"]}});
                let (xstate, ours, verdict) =
                    beside_once(&oracle, text, false, &[json!("go")], guards);
                let after = set(&["p", "r1", "c", "r2", "e"]);
                assert_eq!(states(&xstate, 1), after);
                assert_eq!(actions(&xstate, 1), vec![json!("fromD"), json!("fromB")]);
                assert_eq!(ours.steps[1].states, after);
                assert_eq!(ours.steps[1].actions, vec![json!("fromB"), json!("fromD")]);
                assert_eq!(
                    verdict,
                    stated_at("XState selects eventless transitions", 1)
                );
                assert_eq!(departure_of(text), Some("XStateMismatch::EventlessOrder"));
            },
        );
        check(
            &mut failures,
            "the interpreter: a region entered beside a target in another region",
            || {
                let text = r##"{"id":"m","initial":"a","states":{"a":{"on":{"go":"#m.p.r1.y"}},"p":{"type":"parallel","states":{"r1":{"initial":"x","states":{"x":{},"y":{"entry":["enY"]}}},"r2":{"initial":{"target":"u","actions":["initR2"]},"entry":["enR2"],"states":{"u":{"entry":["enU"]}}}}}}}"##;
                let (xstate, ours, verdict) =
                    beside_once(&oracle, text, false, &[json!("go")], json!({}));
                let after = set(&["p", "r1", "y", "r2", "u"]);
                assert_eq!(states(&xstate, 1), after);
                assert_eq!(
                    actions(&xstate, 1),
                    vec![json!("enY"), json!("enR2"), json!("enU")]
                );
                assert_eq!(ours.steps[1].states, after);
                assert_eq!(
                    ours.steps[1].actions,
                    vec![json!("enY"), json!("enR2"), json!("initR2"), json!("enU")]
                );
                assert_eq!(
                    verdict,
                    stated_at("XState runs no initial actions of a region", 1)
                );
                assert_eq!(departure_of(text), Some("XStateMismatch::RegionInitial"));
            },
        );
        check(
            &mut failures,
            "the interpreter: a state a shallow history state restores",
            || {
                let text = r##"{"id":"m","initial":"q","states":{"q":{"initial":"c","entry":["enQ"],"states":{"h":{"type":"history","target":"d"},"c":{"initial":{"target":"c1","actions":["initC"]},"entry":["enC"],"states":{"c1":{"entry":["enC1"],"on":{"next":"c2"}},"c2":{"entry":["enC2"]}}},"d":{}},"on":{"out":"o"}},"o":{"on":{"back":"#m.q.h"}}}}"##;
                let events = [json!("next"), json!("out"), json!("back")];
                let (xstate, ours, verdict) = beside_once(&oracle, text, false, &events, json!({}));
                let after = set(&["q", "c", "c1"]);
                assert_eq!(
                    actions(&xstate, 0),
                    vec![json!("enQ"), json!("enC"), json!("initC"), json!("enC1")]
                );
                assert_eq!(states(&xstate, 3), after);
                assert_eq!(
                    actions(&xstate, 3),
                    vec![json!("enQ"), json!("enC"), json!("enC1")]
                );
                assert_eq!(ours.steps[3].states, after);
                assert_eq!(
                    ours.steps[3].actions,
                    vec![json!("enQ"), json!("enC"), json!("initC"), json!("enC1")]
                );
                assert_eq!(
                    verdict,
                    stated_at("XState runs no initial actions of a state", 3)
                );
                assert_eq!(departure_of(text), Some("XStateMismatch::RestoredInitial"));
            },
        );
        // An eventless transition of a parallel state taken with a targetless
        // one in its region: XState runs their actions in the order the
        // states selected them, `inner` first; the chart places `p`'s
        // transition before its regions, and section 3.13 runs its content
        // first. The rest of the step agrees exactly: an XState step with
        // the exits in another order is not the stated difference.
        check(
            &mut failures,
            "the interpreter: eventless transitions of a state and of a state below it",
            || {
                let text = r#"{"id": "m", "initial": "p", "states": {"p": {"type": "parallel", "always": {"target": "out", "actions": ["outer"]}, "states": {"r1": {"initial": "x", "states": {"x": {"exit": ["exX"], "always": {"actions": ["inner"]}}}}, "r2": {"initial": "y", "states": {"y": {"exit": ["exY"]}}}}}, "out": {"type": "final"}}}"#;
                let (xstate, ours, verdict) = beside_once(&oracle, text, true, &[], json!({}));
                assert_eq!(states(&xstate, 0), set(&["out"]));
                assert_eq!(
                    actions(&xstate, 0),
                    vec![json!("exY"), json!("exX"), json!("inner"), json!("outer")]
                );
                assert_eq!(ours.steps[0].states, set(&["out"]));
                assert_eq!(
                    ours.steps[0].actions,
                    vec![json!("exY"), json!("exX"), json!("outer"), json!("inner")]
                );
                assert_eq!(
                    verdict,
                    stated_at(
                        "XState runs the actions of the transitions of one microstep",
                        0
                    )
                );
                let chart = parse_xstate_untrusted(text, &InputLimits::default())
                    .unwrap_or_else(|e| panic!("{e}"));
                let ir = scxml::resolve(&chart).unwrap();
                let row_of = |id: &str| {
                    ir.transitions
                        .iter()
                        .position(|t| ir.states[t.source.index()].id == id)
                        .unwrap()
                };
                assert!(
                    row_of("p") < row_of("x"),
                    "p's transition comes first in document order"
                );
                let mut swapped = xstate.unwrap();
                swapped[0].actions.swap(0, 1);
                let machine: Value = serde_json::from_str(text).unwrap();
                let sequence = Sequence {
                    events: vec![],
                    guards: json!({}),
                };
                assert_eq!(
                    beside::verdict(&machine, &sequence, &ir, &swapped, &ours, None),
                    beside::Verdict::Differ(0)
                );
            },
        );
    }

    assert!(
        failures.is_empty(),
        "documented differences not shown as stated:\n{}",
        failures.join("\n")
    );
}

// ---------------------------------------------------------------------------
// The cases filed for the interpreter

/// The cases filed for the interpreter, as copied under
/// `tests/xstate_interpreter`: each file holds the question, the chart (SCXML
/// text) or none when the chart is the one the strict importer reads from
/// each run's machine, the machine or one per run, and runs, each with its
/// events, its guard table, XState's recorded steps (the status, the ids of
/// the active nodes and the actions) and the answer the interpreter's run
/// gives. `oracle_run` names the run of the oracle's case a copied run is,
/// where the copy holds only some of them.
fn filed_cases() -> Vec<(String, Value)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/xstate_interpreter");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&root)
        .unwrap_or_else(|e| panic!("{}: {e}", root.display()))
        .flatten()
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|e| e == "json"))
        .collect();
    files.sort();
    files
        .into_iter()
        .map(|file| {
            let name = file.file_name().unwrap().to_string_lossy().into_owned();
            let text = std::fs::read_to_string(&file).unwrap();
            let case = serde_json::from_str(&text).unwrap_or_else(|e| panic!("{name}: {e}"));
            (name, case)
        })
        .collect()
}

#[cfg(all(feature = "interpret", feature = "xml"))]
/// XState's recorded steps of a filed case by chart id: a node is named by
/// its id, which is its own `id` or its key path from the machine joined by
/// `.` after the machine's id, and each node but the machine's is given the
/// chart id the importer gives it.
fn recorded_steps(machine: &Value, steps: &Value) -> Vec<Step> {
    fn walk(
        node: &Value,
        id: &str,
        path: &mut Vec<String>,
        out: &mut BTreeMap<String, Vec<String>>,
    ) {
        let Some(states) = node.get("states").and_then(Value::as_object) else {
            return;
        };
        for (key, child) in states {
            path.push(key.clone());
            let own = child.get("id").and_then(Value::as_str).map(str::to_string);
            let child_id = own.unwrap_or_else(|| format!("{id}.{key}"));
            out.insert(child_id.clone(), path.clone());
            walk(child, &child_id, path, out);
            path.pop();
        }
    }
    let root = machine
        .get("id")
        .and_then(Value::as_str)
        .unwrap_or("(machine)");
    let mut paths = BTreeMap::new();
    walk(machine, root, &mut vec![], &mut paths);
    let naming = ImportNaming::of(machine);
    steps
        .as_array()
        .unwrap()
        .iter()
        .map(|s| Step {
            status: s["status"].as_str().unwrap().to_string(),
            states: s["nodes"]
                .as_array()
                .unwrap()
                .iter()
                .filter_map(|n| paths.get(n.as_str().unwrap()))
                .map(|path| naming.chart_id(path))
                .collect(),
            actions: s["actions"].as_array().unwrap().clone(),
            error: s.get("error").is_some(),
        })
        .collect()
}

/// The answer a comparison gives, in the words a filed case records.
#[cfg(all(feature = "interpret", feature = "xml"))]
fn answer(verdict: &beside::Verdict) -> String {
    match verdict {
        beside::Verdict::Agree => "the runs agree".to_string(),
        beside::Verdict::BothFail(at) => format!("both runs end in an error at step {at}"),
        beside::Verdict::Stated(name, at) => format!("at step {at}, the stated difference: {name}"),
        beside::Verdict::Differ(at) => format!("the runs differ at step {at}"),
    }
}

#[cfg(all(feature = "interpret", feature = "xml"))]
#[test]
fn the_interpreter_answers_each_case_filed_for_it() {
    let mut failures = vec![];
    let mut runs = 0;
    for (name, case) in filed_cases() {
        for (i, run) in case["runs"].as_array().unwrap().iter().enumerate() {
            runs += 1;
            let machine = run.get("machine").unwrap_or(&case["machine"]);
            let chart = match case["chart"].as_str() {
                Some(text) => scxml::parse_xml(text),
                None => parse_xstate_untrusted(&machine.to_string(), &InputLimits::default()),
            }
            .unwrap_or_else(|e| panic!("{name} run {i}: {e}"));
            let ir = scxml::resolve(&chart).unwrap_or_else(|e| panic!("{name} run {i}: {e}"));
            let sequence = Sequence {
                events: run["events"].as_array().unwrap().clone(),
                guards: run["guards"].clone(),
            };
            let xstate = recorded_steps(machine, &run["xstate"]);
            let ours = beside::run(&ir, &sequence, own_level(machine).as_deref(), 0)
                .unwrap_or_else(|e| panic!("{name} run {i}: {e}"));
            let departure = departure_of(&machine.to_string());
            let verdict = beside::verdict(machine, &sequence, &ir, &xstate, &ours, departure);
            let given = answer(&verdict);
            if run["answer"].as_str() != Some(given.as_str()) {
                failures.push(format!(
                    "{name} run {i}: the answer is {given:?}, the case says {}\n  xstate:      {:?}\n  interpreter: {:?}",
                    run["answer"], xstate, ours.steps
                ));
            }
        }
    }
    assert!(runs > 0, "no case was read");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The machines of the filed case `history-row-from-inside-its-parent`: a
/// state of `s` takes `BACK` into the history state `h` of `p`, with
/// `reenter`. Into the deep history state the transition's domain is `s`,
/// and the interpreter exits and enters only below it; into the shallow one
/// the domain is `p`, and `s` exits and enters. The answers compare these
/// runs with XState's recorded ones.
#[cfg(feature = "interpret")]
#[test]
fn the_interpreter_enters_only_below_the_domain_of_a_history_row_from_inside_its_parent() {
    let (_, case) = filed_cases()
        .into_iter()
        .find(|(name, _)| name == "history-row-from-inside-its-parent.json")
        .unwrap();
    let expected: [(usize, &[&str]); 5] = [
        (2, &["ex_b", "en_a"]),
        (5, &["ex_b", "en_b"]),
        (1, &["ex_a", "en_a"]),
        (2, &["ex_b", "ex_s", "en_s", "en_a"]),
        (5, &["ex_b", "ex_s", "en_s", "en_a"]),
    ];
    let runs = case["runs"].as_array().unwrap();
    assert_eq!(runs.len(), expected.len());
    for (run, (step, actions)) in runs.iter().zip(expected) {
        let chart =
            parse_xstate_untrusted(&run["machine"].to_string(), &InputLimits::default()).unwrap();
        let ir = scxml::resolve(&chart).unwrap();
        let sequence = Sequence {
            events: run["events"].as_array().unwrap().clone(),
            guards: json!({}),
        };
        let ours = beside::run(&ir, &sequence, None, 0).unwrap();
        let actions: Vec<Value> = actions.iter().map(|a| json!(a)).collect();
        assert_eq!(ours.steps[step].actions, actions, "{}", run["events"]);
        assert_eq!(ours.steps.len(), step + 1);
    }
}

/// The copies under `tests/xstate_interpreter` hold what the oracle's cases
/// hold: the same chart, machine and events, and XState's recorded steps.
#[test]
fn the_cases_filed_for_the_interpreter_are_the_oracles() {
    let Some(oracle) = oracle_or_skip("the_cases_filed_for_the_interpreter_are_the_oracles") else {
        return;
    };
    let mut failures = vec![];
    for (name, copy) in filed_cases() {
        let file = oracle.folder.join("cases/interpreter").join(&name);
        let Ok(text) = std::fs::read_to_string(&file) else {
            failures.push(format!("{name}: no such case in {}", file.display()));
            continue;
        };
        let case: Value = serde_json::from_str(&text).unwrap();
        let given = &case["for_the_interpreter"];
        if given.get("chart") != copy.get("chart") || given["question"] != copy["question"] {
            failures.push(format!("{name}: the chart or the question moved"));
        }
        let runs = case["runs"].as_array().unwrap();
        let copies = copy["runs"].as_array().unwrap();
        let some = copies.iter().any(|c| c.get("oracle_run").is_some());
        if !some && runs.len() != copies.len() {
            failures.push(format!(
                "{name}: {} runs, {} copied",
                runs.len(),
                copies.len()
            ));
            continue;
        }
        for (i, copied) in copies.iter().enumerate() {
            let at = copied["oracle_run"].as_u64().map_or(i, |n| n as usize);
            let Some(run) = runs.get(at) else {
                failures.push(format!("{name} run {i}: the oracle's case has no run {at}"));
                continue;
            };
            let input = &run["input"];
            let machine = copied.get("machine").unwrap_or(&copy["machine"]);
            let recorded: Vec<Value> = run["recorded"]["steps"]
                .as_array()
                .unwrap()
                .iter()
                .map(|s| {
                    let mut step = json!({
                        "status": s["status"],
                        "nodes": s["nodes"],
                        "actions": s["actions"],
                    });
                    if let Some(error) = s.get("error") {
                        step["error"] = error.clone();
                    }
                    step
                })
                .collect();
            if input["machine"] != *machine
                || input.get("events").cloned().unwrap_or(json!([])) != copied["events"]
                || input.get("guards").cloned().unwrap_or(json!({})) != copied["guards"]
                || Value::Array(recorded) != copied["xstate"]
            {
                failures.push(format!("{name} run {i}: the copy is not the recorded run"));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

// ---------------------------------------------------------------------------
// Controls of the comparison

/// A machine with entry actions, an event and a delay, read by the strict
/// importer, and the interpreter's run of it over `events`, with each timer
/// `late` milliseconds late.
#[cfg(feature = "interpret")]
fn control_run(
    events: &[Value],
    late: u64,
) -> (Value, Sequence, scxml::ResolvedChart, beside::ChartRun) {
    let text = r#"{"id": "m", "initial": "a", "states": {"a": {"entry": ["enterA", "markA"], "after": {"100": "b"}, "on": {"go": "b"}}, "b": {"entry": ["enterB"], "on": {"back": "a"}}}}"#;
    let machine: Value = serde_json::from_str(text).unwrap();
    let chart = parse_xstate_untrusted(text, &InputLimits::default()).unwrap();
    let ir = scxml::resolve(&chart).unwrap();
    let sequence = Sequence {
        events: events.to_vec(),
        guards: json!({}),
    };
    let run = beside::run(&ir, &sequence, None, late).unwrap();
    (machine, sequence, ir, run)
}

#[cfg(feature = "interpret")]
#[test]
fn the_comparison_notices_an_interpreter_step_that_differs() {
    let (machine, sequence, ir, run) = control_run(&[json!("go"), json!("back")], 0);
    let same = run.steps.clone();
    assert_eq!(
        beside::verdict(&machine, &sequence, &ir, &same, &run, None),
        beside::Verdict::Agree
    );
    let mut other = same;
    other[1].states.insert("a".to_string());
    assert_eq!(
        beside::verdict(&machine, &sequence, &ir, &other, &run, None),
        beside::Verdict::Differ(1)
    );
}

#[cfg(feature = "interpret")]
#[test]
fn the_comparison_notices_an_action_out_of_order() {
    let (machine, sequence, ir, run) = control_run(&[json!("go"), json!("back")], 0);
    assert_eq!(run.steps[2].actions, vec![json!("enterA"), json!("markA")]);
    let mut other = run.steps.clone();
    other[2].actions.reverse();
    assert_eq!(
        beside::verdict(&machine, &sequence, &ir, &other, &run, None),
        beside::Verdict::Differ(2)
    );
}

#[cfg(feature = "interpret")]
#[test]
fn the_comparison_notices_a_timer_fired_late() {
    let events = [
        json!({"advance": 99}),
        json!({"advance": 1}),
        json!({"advance": 1}),
    ];
    let (machine, sequence, ir, on_time) = control_run(&events, 0);
    assert_eq!(on_time.steps[2].states, set(&["b"]));
    let (_, _, _, late) = control_run(&events, 1);
    assert_eq!(late.steps[3].states, set(&["b"]));
    assert_eq!(
        beside::verdict(&machine, &sequence, &ir, &on_time.steps, &late, None),
        beside::Verdict::Differ(2)
    );
}

// ---------------------------------------------------------------------------
// The crate's interpreter beside XState

/// The crate's interpreter run on a chart, step by step as XState runs the
/// machine the chart was read from, and the comparison of the two runs.
///
/// The driver starts with [`Machine::initial`], takes an event with
/// [`Machine::step`], and moves a clock of its own on `{"advance": ms}`,
/// firing each timer that runs out through [`Machine::fire`], as XState's
/// `SimulatedClock` fires its timeouts: the earliest end first, timeouts
/// with one end in the order they were set, and a timeout set while the
/// clock moves counted from the time the clock moved to. The transitions of
/// one `after` key are one timer, which takes the first of them whose guard
/// holds, as XState's one delayed event does. A guard answers from the
/// sequence's table as the runner's stand-in does. Each action is written in
/// the form XState's stand-in records the action the exporter writes for it.
#[cfg(feature = "interpret")]
mod beside {
    use std::collections::{BTreeSet, HashMap};

    use scxml::interpret::{
        Configuration, Env, Event, GuardContext, GuardError, GuardEvaluator, Machine, Microstep,
        Phase, StepError, StepResult, TimerRequest,
    };
    use scxml::{
        ActionId, GuardId, HistoryKind, ResolvedChart, State, StateId, StateKind, Statechart,
        TransitionId,
    };
    use serde_json::{Value, json};

    use super::{Sequence, Step};

    /// The interpreter's run of a chart over one sequence: its steps, and
    /// for each step what the comparison classifies a difference by.
    pub(super) struct ChartRun {
        pub(super) steps: Vec<Step>,
        pub(super) details: Vec<Detail>,
    }

    /// What one step of the interpreter's run did.
    #[derive(Default)]
    pub(super) struct Detail {
        /// The interpreter's refusal of the step, if any.
        pub(super) error: Option<StepError>,
        /// For each microstep that took a transition into a history state
        /// from inside that state's parent, the entry actions of the states
        /// between the transition's domain and that parent, outermost first,
        /// which the interpreter does not enter.
        pub(super) above_domain: Vec<Vec<Value>>,
        /// The content of the `<initial>` of each compound state the step
        /// entered by default, in the order run.
        pub(super) initial_content: Vec<InitialContent>,
        /// Whether a microstep of the step took an eventless transition of
        /// a state in one region of a parallel state while a state in
        /// another region of it, active before the microstep, had an
        /// eventless transition of its own.
        pub(super) eventless_beside: bool,
        /// Whether a microstep of the step ran the content of its
        /// transitions in another order than the order they were selected
        /// in, their document order (section 3.13).
        pub(super) content_reordered: bool,
        /// The step's actions with each microstep's transition content put
        /// back in the order the transitions were selected in, as Appendix
        /// D's pseudocode runs it.
        pub(super) in_selection_order: Vec<Value>,
        /// Whether a microstep's transition content was not found where it
        /// runs, so that `in_selection_order` is not known.
        pub(super) selection_unknown: bool,
    }

    /// The content of a compound state's `<initial>` that one step ran.
    pub(super) struct InitialContent {
        /// Its actions, as records.
        pub(super) records: Vec<Value>,
        /// The state is a region of a parallel state.
        pub(super) region: bool,
        /// The state was entered in a microstep that took a transition into
        /// a shallow history state beside it.
        pub(super) restored: bool,
    }

    /// Guards answered from a sequence's table, as the runner's stand-in
    /// answers them: true or false, or `{"eventTypes": [...]}`, true when
    /// the event's name is listed (an eventless transition is asked with the
    /// event the step took, as XState asks it); a guard the table does not
    /// name holds.
    struct Table<'a> {
        table: &'a Value,
        event: &'a str,
    }

    impl GuardEvaluator for Table<'_> {
        fn holds(
            &self,
            _: GuardId,
            text: &str,
            ctx: &GuardContext<'_>,
        ) -> Result<bool, GuardError> {
            match self.table.get(text) {
                None => Ok(true),
                Some(Value::Bool(answer)) => Ok(*answer),
                Some(entry) => match entry.get("eventTypes").and_then(Value::as_array) {
                    Some(types) => {
                        let name = ctx.event.map_or(self.event, |e| e.name.as_str());
                        Ok(types.iter().any(|t| t.as_str() == Some(name)))
                    }
                    None => Err(GuardError::new(format!(
                        "the guard table's entry for {text} is not understood"
                    ))),
                },
            }
        }

        fn quorum_met(
            &self,
            _: TransitionId,
            _: u32,
            _: &GuardContext<'_>,
        ) -> Result<bool, GuardError> {
            Ok(true)
        }
    }

    /// The transitions of one `after` key of one state: one timeout.
    struct Timer {
        set: u64,
        start: u64,
        ms: u64,
        state: StateId,
        transitions: Vec<TransitionId>,
    }

    /// The record of each action of a chart's action table, as XState's
    /// stand-in records the action the exporter writes for it: its name, or
    /// `{"type", "params"}` when it has params.
    struct Records<'c> {
        ir: &'c ResolvedChart,
        known: HashMap<ActionId, Value>,
    }

    impl Records<'_> {
        fn of(&mut self, id: ActionId) -> Value {
            if let Some(record) = self.known.get(&id) {
                return record.clone();
            }
            let record = match self.ir.action(id) {
                Some(action) => written(action),
                None => json!({ "action not in the table": id.index() }),
            };
            self.known.insert(id, record.clone());
            record
        }
    }

    /// An action as the exporter writes it in an entry list, in the form the
    /// runner records it.
    pub(super) fn written(action: &scxml::Action) -> Value {
        let mut state = State::atomic("s");
        state.on_entry = vec![action.clone()];
        let chart = Statechart::new("s", vec![state]);
        let item = match scxml::xstate::to_xstate_value(&chart) {
            Ok(value) => match &value["states"]["s"]["entry"] {
                Value::Array(items) if items.len() == 1 => items[0].clone(),
                other => other.clone(),
            },
            Err(e) => return json!({ "not written": e.to_string() }),
        };
        match (&item, item.get("type"), item.get("params")) {
            (Value::String(_), _, _) => item.clone(),
            (_, Some(kind), None) => kind.clone(),
            (_, Some(kind), Some(params)) => json!({ "type": kind, "params": params }),
            _ => item.clone(),
        }
    }

    /// Run `ir` over `sequence`. `hidden` is the chart's state that holds a
    /// machine's own keys, which XState's run has as its root and leaves
    /// out. `late` delays every timer by that many milliseconds; it is zero
    /// but in the control that shows the comparison notices a late timer.
    pub(super) fn run(
        ir: &ResolvedChart,
        sequence: &Sequence,
        hidden: Option<&str>,
        late: u64,
    ) -> Result<ChartRun, String> {
        let machine = Machine::try_new(ir).map_err(|e| format!("Machine::try_new: {e}"))?;
        let mut driver = Driver {
            ir,
            machine,
            records: Records {
                ir,
                known: HashMap::new(),
            },
            hidden,
            late,
            now: 0,
            set: 0,
            timers: vec![],
            cfg: None,
            failed: false,
            out: ChartRun {
                steps: vec![],
                details: vec![],
            },
        };
        let table = &sequence.guards;
        let start = {
            let guards = Table {
                table,
                event: "xstate.init",
            };
            driver.machine.initial(&Env::new(&guards))
        };
        let mut step = Taken::default();
        driver.take(start, &mut step);
        driver.finish(step);
        for event in &sequence.events {
            let mut step = Taken::default();
            if driver.failed {
                driver.finish(step);
                continue;
            }
            match event.get("advance").and_then(Value::as_u64) {
                Some(ms) if event.get("type").is_none() => driver.advance(ms, table, &mut step),
                _ => {
                    let name = event
                        .as_str()
                        .or_else(|| event.get("type").and_then(Value::as_str))
                        .unwrap_or_default()
                        .to_string();
                    let guards = Table {
                        table,
                        event: &name,
                    };
                    if let Some(cfg) = driver.cfg.clone() {
                        let result = driver.machine.step(
                            &cfg,
                            &Event::new(name.as_str()),
                            &Env::new(&guards),
                        );
                        driver.take(result, &mut step);
                    }
                }
            }
            driver.finish(step);
        }
        Ok(driver.out)
    }

    /// What one step gathers before it is recorded.
    #[derive(Default)]
    struct Taken {
        actions: Vec<Value>,
        detail: Detail,
    }

    struct Driver<'c, 'h> {
        ir: &'c ResolvedChart,
        machine: Machine<&'c ResolvedChart>,
        records: Records<'c>,
        hidden: Option<&'h str>,
        late: u64,
        now: u64,
        set: u64,
        timers: Vec<Timer>,
        cfg: Option<Configuration>,
        failed: bool,
        out: ChartRun,
    }

    impl Driver<'_, '_> {
        /// Take one result into the step: its actions, its configuration and
        /// its timers, or its refusal.
        fn take(&mut self, result: Result<StepResult, StepError>, step: &mut Taken) {
            match result {
                Ok(result) => {
                    let restored = self.restored(&result);
                    let first = step.actions.len();
                    let mut open: Option<StateId> = None;
                    for action in &result.actions {
                        let record = self.records.of(action.id);
                        step.actions.push(record.clone());
                        // The content of an `<initial>` is run in the
                        // transition phase, owned by its compound state.
                        let initial = self.ir.state_id(&action.state).filter(|&id| {
                            action.phase == Phase::Transition
                                && self
                                    .ir
                                    .state(id)
                                    .is_some_and(|s| s.initial_action_ids.contains(&action.id))
                        });
                        match initial {
                            Some(id) if open == Some(id) => {
                                if let Some(block) = step.detail.initial_content.last_mut() {
                                    block.records.push(record);
                                }
                            }
                            Some(id) => {
                                let region = self
                                    .ir
                                    .state(id)
                                    .and_then(|s| s.parent)
                                    .and_then(|p| self.ir.state(p))
                                    .is_some_and(|p| p.kind == StateKind::Parallel);
                                step.detail.initial_content.push(InitialContent {
                                    records: vec![record],
                                    region,
                                    restored: restored.contains(&id),
                                });
                                open = Some(id);
                            }
                            None => open = None,
                        }
                    }
                    step.detail.eventless_beside |= self.eventless_beside(&result);
                    step.detail.content_reordered |=
                        result.microsteps.iter().any(|m| !m.transitions.is_sorted());
                    match self.in_selection_order(&result) {
                        Some(order) => {
                            let taken = &step.actions[first..];
                            let again: Vec<Value> =
                                order.into_iter().map(|i| taken[i].clone()).collect();
                            step.detail.in_selection_order.extend(again);
                        }
                        None => step.detail.selection_unknown = true,
                    }
                    for micro in &result.microsteps {
                        let blocks = self.above_domain(micro);
                        step.detail.above_domain.extend(blocks);
                    }
                    self.timers_of(&result);
                    self.cfg = Some(result.configuration);
                }
                Err(e) => {
                    self.failed = true;
                    step.detail.error = Some(e);
                }
            }
        }

        /// The timers a result starts and cancels, the starts of one state
        /// with one delay joined into one timer.
        fn timers_of(&mut self, result: &StepResult) {
            let mut started: Option<usize> = None;
            for request in result.timers(self.ir) {
                match request {
                    TimerRequest::Cancel { state } => {
                        self.timers.retain(|t| t.state != state);
                        started = None;
                    }
                    TimerRequest::Start {
                        state,
                        transition,
                        delay,
                    } => {
                        let ms = delay
                            .fixed()
                            .map(|d| u64::try_from(d.as_millis()).unwrap_or(u64::MAX))
                            .unwrap_or(u64::MAX)
                            .saturating_add(self.late);
                        if let Some(at) = started
                            && let Some(timer) = self.timers.get_mut(at)
                            && timer.state == state
                            && timer.ms == ms
                            && timer.start == self.now
                        {
                            timer.transitions.push(transition);
                            continue;
                        }
                        self.set += 1;
                        self.timers.push(Timer {
                            set: self.set,
                            start: self.now,
                            ms,
                            state,
                            transitions: vec![transition],
                        });
                        started = Some(self.timers.len() - 1);
                    }
                }
            }
        }

        /// Move the clock by `ms` and fire, one at a time, each timer that
        /// has run out: the earliest end first, then the one set first.
        fn advance(&mut self, ms: u64, table: &Value, step: &mut Taken) {
            self.now = self.now.saturating_add(ms);
            loop {
                let now = self.now;
                let due = self
                    .timers
                    .iter()
                    .enumerate()
                    .filter(|(_, t)| now - t.start >= t.ms)
                    .min_by_key(|(_, t)| (t.start.saturating_add(t.ms), t.set))
                    .map(|(at, _)| at);
                let Some(at) = due else { break };
                let timer = self.timers.remove(at);
                let name = format!("xstate.after.{}", timer.ms);
                let guards = Table {
                    table,
                    event: &name,
                };
                for transition in timer.transitions {
                    let Some(cfg) = self.cfg.clone() else {
                        return;
                    };
                    match self.machine.fire(&cfg, transition, &Env::new(&guards)) {
                        Err(StepError::Blocked { .. }) => continue,
                        result => {
                            self.take(result, step);
                            break;
                        }
                    }
                }
                if self.failed {
                    return;
                }
            }
        }

        /// The positions of the result's actions in the order they would
        /// run if each microstep ran its transitions' content in the order
        /// the transitions were selected in. A microstep runs that content
        /// as one block, in the order of the rows: the actions of each
        /// transition, in the transition phase, owned by its source. The
        /// block is looked for from the end of the previous microstep's,
        /// and rebuilt in selection order. `None` when a block is not found.
        fn in_selection_order(&self, result: &StepResult) -> Option<Vec<usize>> {
            let ir = self.ir;
            let actions = &result.actions;
            let mut order: Vec<usize> = (0..actions.len()).collect();
            let mut from = 0;
            for micro in &result.microsteps {
                let mut by_row = micro.transitions.clone();
                by_row.sort();
                // Each transition's content: its action ids and its source.
                let content = |t: TransitionId| {
                    let row = ir.transition(t)?;
                    Some((row.action_ids.as_slice(), ir.state(row.source)?.id.as_str()))
                };
                let mut block: Vec<(ActionId, &str)> = vec![];
                let mut starts: HashMap<TransitionId, (usize, usize)> = HashMap::new();
                for &t in &by_row {
                    let (ids, source) = content(t)?;
                    starts.insert(t, (block.len(), ids.len()));
                    block.extend(ids.iter().map(|&id| (id, source)));
                }
                if block.is_empty() {
                    continue;
                }
                let last = actions.len().checked_sub(block.len())?;
                let at = (from..=last).find(|&i| {
                    actions[i..i + block.len()]
                        .iter()
                        .zip(&block)
                        .all(|(a, &(id, source))| {
                            a.id == id && a.phase == Phase::Transition && a.state == source
                        })
                })?;
                let mut next = at;
                for t in &micro.transitions {
                    let &(start, len) = starts.get(t)?;
                    for i in at + start..at + start + len {
                        order[next] = i;
                        next += 1;
                    }
                }
                from = at + block.len();
            }
            Some(order)
        }

        /// The entry actions of the states between the domain of a
        /// microstep's transition into a history state and that state's
        /// parent, when the transition starts inside that parent: the states
        /// that are proper ancestors of a state entered, below the parent,
        /// and neither exited nor entered.
        fn above_domain(&mut self, micro: &Microstep) -> Vec<Vec<Value>> {
            let ir = self.ir;
            let mut blocks = vec![];
            for &transition in &micro.transitions {
                let Some(row) = ir.transition(transition) else {
                    continue;
                };
                let parent = row.targets.iter().find_map(|&target| {
                    let state = ir.state(target)?;
                    let parent = state.parent?;
                    (matches!(state.kind, scxml::StateKind::History(_))
                        && below(ir, row.source, parent))
                    .then_some(parent)
                });
                let Some(parent) = parent else { continue };
                let mut between: Vec<StateId> = vec![];
                for &entered in micro.entered.iter().filter(|&&e| below(ir, e, parent)) {
                    let mut at = ir.state(entered).and_then(|s| s.parent);
                    while let Some(state) = at {
                        if state == parent {
                            break;
                        }
                        if !micro.entered.contains(&state)
                            && !micro.exited.contains(&state)
                            && !between.contains(&state)
                        {
                            between.push(state);
                        }
                        at = ir.state(state).and_then(|s| s.parent);
                    }
                }
                between.sort_by_key(|s| s.index());
                let mut block = vec![];
                for state in between {
                    let ids = ir
                        .state(state)
                        .map(|s| s.on_entry_ids.clone())
                        .unwrap_or_default();
                    for id in ids {
                        block.push(self.records.of(id));
                    }
                }
                blocks.push(block);
            }
            blocks
        }

        /// The states a result entered in a microstep that took a
        /// transition into a shallow history state of their parent.
        fn restored(&self, result: &StepResult) -> Vec<StateId> {
            let ir = self.ir;
            let mut out = vec![];
            for micro in &result.microsteps {
                for row in micro.transitions.iter().filter_map(|&t| ir.transition(t)) {
                    for &target in &row.targets {
                        let Some(history) = ir.state(target) else {
                            continue;
                        };
                        if history.kind != StateKind::History(HistoryKind::Shallow) {
                            continue;
                        }
                        out.extend(
                            micro.entered.iter().copied().filter(|&e| {
                                ir.state(e).is_some_and(|s| s.parent == history.parent)
                            }),
                        );
                    }
                }
            }
            out
        }

        /// Whether a microstep of the result took an eventless transition of
        /// a state in one region of a parallel state while a state in
        /// another region of it, active before the microstep, had an
        /// eventless transition of its own.
        fn eventless_beside(&self, result: &StepResult) -> bool {
            let ir = self.ir;
            let eventless = |t: TransitionId| {
                ir.transition(t)
                    .is_some_and(|row| row.descriptors.is_empty() && row.delay.is_none())
            };
            let mut active: Vec<StateId> = self
                .cfg
                .iter()
                .flat_map(|cfg| &cfg.active)
                .filter_map(|id| ir.state_id(id))
                .collect();
            for micro in &result.microsteps {
                let selectable: Vec<StateId> = active
                    .iter()
                    .copied()
                    .filter(|&a| {
                        ir.state(a).is_some_and(|s| {
                            !matches!(s.kind, StateKind::History(_))
                                && s.transitions.iter().any(|&t| eventless(t))
                        })
                    })
                    .collect();
                for row in micro
                    .transitions
                    .iter()
                    .filter(|&&t| eventless(t))
                    .filter_map(|&t| ir.transition(t))
                {
                    let mut child = row.source;
                    let mut at = ir.state(row.source).and_then(|s| s.parent);
                    while let Some(p) = at {
                        let parallel = ir.state(p).is_some_and(|s| s.kind == StateKind::Parallel);
                        if parallel
                            && selectable
                                .iter()
                                .any(|&a| region_of(ir, a, p).is_some_and(|r| r != child))
                        {
                            return true;
                        }
                        child = p;
                        at = ir.state(p).and_then(|s| s.parent);
                    }
                }
                active.retain(|a| !micro.exited.contains(a));
                active.extend(micro.entered.iter().copied());
            }
            false
        }

        /// Record the step.
        fn finish(&mut self, step: Taken) {
            let halted = self
                .cfg
                .as_ref()
                .is_some_and(|cfg| cfg.is_halted(&self.machine));
            let states: BTreeSet<String> = self
                .cfg
                .iter()
                .flat_map(|cfg| &cfg.active)
                .filter(|id| Some(id.as_str()) != self.hidden)
                .map(|id| id.to_string())
                .collect();
            let status = if self.failed {
                "error"
            } else if halted {
                "done"
            } else {
                "active"
            };
            self.out.steps.push(Step {
                status: status.to_string(),
                states,
                actions: step.actions,
                error: self.failed,
            });
            self.out.details.push(step.detail);
        }
    }

    /// The child of `parallel` that `state` is or lies below, if any.
    fn region_of(ir: &ResolvedChart, state: StateId, parallel: StateId) -> Option<StateId> {
        let mut at = state;
        loop {
            let parent = ir.state(at)?.parent?;
            if parent == parallel {
                return Some(at);
            }
            at = parent;
        }
    }

    /// Whether `state` is a proper descendant of `ancestor`.
    fn below(ir: &ResolvedChart, state: StateId, ancestor: StateId) -> bool {
        let mut at = ir.state(state).and_then(|s| s.parent);
        while let Some(s) = at {
            if s == ancestor {
                return true;
            }
            at = ir.state(s).and_then(|x| x.parent);
        }
        false
    }

    /// A difference between XState's run of a machine and the interpreter's
    /// run of the chart read from it that the comparison accepts: its name,
    /// why it is accepted, and the predicate that tells it at the first step
    /// where the runs differ.
    pub(super) struct Stated {
        pub(super) name: &'static str,
        pub(super) reason: &'static str,
        pub(super) shown: fn(&Witness<'_>) -> bool,
    }

    /// The first step where two runs differ, and what the predicates read.
    pub(super) struct Witness<'a> {
        pub(super) machine: &'a Value,
        pub(super) sequence: &'a Sequence,
        pub(super) step: usize,
        pub(super) ir: &'a ResolvedChart,
        pub(super) xstate: Option<&'a Step>,
        pub(super) chart: &'a Step,
        pub(super) detail: &'a Detail,
        /// The departure the strict importer refused the machine for, when
        /// the chart is the lenient importer's reading of it.
        pub(super) departure: Option<&'static str>,
    }

    /// The differences the comparison accepts, each with its reason.
    pub(super) const STATED: &[Stated] = &[
        Stated {
            name: "an exact key is read as a descriptor that also takes the events it extends",
            reason: "the mapping table of the bridge's rustdoc: an exact key a is read as the descriptor a, which also matches a.b",
            shown: |w| super::documented(w.machine, w.sequence, w.step).is_some(),
        },
        Stated {
            name: "an eventless transition that changes nothing runs once per macrostep in XState",
            reason: "the bridge's rustdoc, among the forms the readers read and the chart runs otherwise: a targetless or atomic self eventless transition whose guard stays true is taken again at once under SCXML, so the interpreter stops at its bound",
            shown: eventless_loop,
        },
        Stated {
            name: "a bare target that names no sibling is read as the id of a state",
            reason: "the bridge's rustdoc, among the forms the lenient readers read and the chart runs otherwise",
            shown: |w| bare_target(w.machine),
        },
        Stated {
            name: "a star key can take the event of a delay in XState",
            reason: "the bridge's rustdoc, among the forms the lenient readers read and the chart runs otherwise; SCXML raises no event for a delay",
            shown: |w| {
                w.step > 0
                    && w.sequence.events[w.step - 1].get("advance").is_some()
                    && super::text_holds(w.machine, "\"*\"")
                    && super::text_holds(w.machine, "\"after\"")
            },
        },
        Stated {
            name: "XState runs a reserved action as one action of that name and never what it holds",
            reason: "the bridge's rustdoc of the reserved form: the interpreter raises the event of a reserved raise, and refuses to return content only its caller can run",
            shown: reserved_stand_in,
        },
        Stated {
            name: "an invocation is an entry action in XState and the caller's to start beside the chart",
            reason: "the bridge's rustdoc of the reserved form writes an invocation as scxml.invoke in a state's entry list, after its actions; the interpreter leaves invocations to its caller, so its step holds no action for one",
            shown: invocations,
        },
        Stated {
            name: "a transition into a history state from inside its parent",
            reason: "Appendix D's pseudocode enters the ancestors of the restored states up to the history state's parent, so the states between the transition's domain and that parent run their entry actions again without their exit actions, and XState runs it so; the interpreter enters only below the domain, as the prose of computeEntrySet says",
            shown: history_from_inside,
        },
        Stated {
            name: "XState runs the actions of the transitions of one microstep in the order they were selected",
            reason: "the bridge's rustdoc, among the forms the readers read and the chart runs otherwise: section 3.13 runs the content of the transitions one microstep takes in document order, and the readers place a state's transitions before its children, so an eventless transition of a state taken with one of a state below it runs first in the chart; XState runs them in the order the atomic states selected them, so its step has the interpreter's states, status and actions, in another order",
            shown: content_reordered,
        },
        Stated {
            name: "XState selects eventless transitions in the order their states were entered",
            reason: "the bridge's rustdoc, among the forms the lenient readers read where XState departs from the Recommendation: SCXML selects eventless transitions in document order, so once one region of a parallel state has moved, XState runs eventless transitions of two regions in another order, or takes the other of two that conflict; the strict importer refuses the machine (XStateMismatch::EventlessOrder), and the step took an eventless transition in one region while another region held a state with one",
            shown: eventless_order,
        },
        Stated {
            name: "XState runs no initial actions of a region entered beside a target in another region",
            reason: "the bridge's rustdoc, among the forms the lenient readers read where XState departs from the Recommendation: SCXML enters every region that holds no target by default and runs the content of its initial; the strict importer refuses the machine, and XState's step, its invocations set aside, is the interpreter's without the initial content of regions of parallel states, each block whole",
            shown: |w| initial_skipped(w, |c| c.region),
        },
        Stated {
            name: "XState runs no initial actions of a state a shallow history state restores",
            reason: "the bridge's rustdoc, among the forms the lenient readers read where XState departs from the Recommendation: SCXML enters the restored state by default and runs the content of its initial; the strict importer refuses the machine, and XState's step, its invocations set aside, is the interpreter's without the initial content of states entered through a shallow history state beside them, each block whole",
            shown: |w| initial_skipped(w, |c| c.restored),
        },
    ];

    /// The machine is refused by the strict importer for the eventless
    /// order, XState's step is not an error, and the interpreter's step
    /// took an eventless transition in one region of a parallel state while
    /// another region held an active state with an eventless transition.
    fn eventless_order(w: &Witness<'_>) -> bool {
        w.departure == Some("XStateMismatch::EventlessOrder")
            && w.detail.eventless_beside
            && w.xstate.is_some_and(|x| !x.error)
    }

    /// The machine is refused by the strict importer for a departure, and
    /// XState's step has the interpreter's states and status, and its
    /// actions, with the invocations it records set aside as the stated
    /// difference of invocations says, are the interpreter's without one or
    /// more blocks of initial content that `pick` names, each block whole.
    fn initial_skipped(w: &Witness<'_>, pick: fn(&InitialContent) -> bool) -> bool {
        if w.departure.is_none() {
            return false;
        }
        let Some(xstate) = w.xstate.filter(|x| !x.error) else {
            return false;
        };
        if xstate.states != w.chart.states || xstate.status != w.chart.status {
            return false;
        }
        let theirs: Vec<Value> = xstate
            .actions
            .iter()
            .filter(|r| r.get("type").and_then(Value::as_str) != Some("scxml.invoke"))
            .cloned()
            .collect();
        let candidates: Vec<&Vec<Value>> = w
            .detail
            .initial_content
            .iter()
            .filter(|c| pick(c))
            .map(|c| &c.records)
            .collect();
        // Each subset of the candidates, in order; past twelve the subsets
        // are too many to try, and the step is not shown as stated.
        if candidates.is_empty() || candidates.len() > 12 {
            return false;
        }
        (1u32..(1 << candidates.len())).any(|mask| {
            let chosen: Vec<&Vec<Value>> = candidates
                .iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .map(|(_, c)| *c)
                .collect();
            inserted(&w.chart.actions, &theirs, &chosen)
        })
    }

    /// The interpreter refuses the step at its bound on eventless
    /// transitions that each are targetless or an atomic state's
    /// transition to itself, which XState takes once in a macrostep.
    fn eventless_loop(w: &Witness<'_>) -> bool {
        let Some(StepError::Livelock { transitions, .. }) = &w.detail.error else {
            return false;
        };
        !transitions.is_empty()
            && w.xstate.is_some_and(|x| !x.error)
            && transitions.iter().all(|&t| {
                w.ir.transition(t).is_some_and(|row| {
                    row.descriptors.is_empty()
                        && row.delay.is_none()
                        && (row.targets.is_empty()
                            || (row.targets == [row.source]
                                && w.ir
                                    .state(row.source)
                                    .is_some_and(|s| s.children.is_empty())))
                })
            })
    }

    /// The machine has a bare target that names no sibling of its source.
    fn bare_target(machine: &Value) -> bool {
        fn targets(value: &Value, out: &mut Vec<String>) {
            match value {
                Value::String(t) => out.push(t.clone()),
                Value::Array(items) => items.iter().for_each(|i| targets(i, out)),
                Value::Object(o) => {
                    if let Some(t) = o.get("target") {
                        targets(t, out);
                    }
                }
                _ => {}
            }
        }
        fn walk(node: &Value, siblings: &BTreeSet<String>) -> bool {
            let mut found = vec![];
            for key in ["on", "after"] {
                if let Some(map) = node.get(key).and_then(Value::as_object) {
                    map.values().for_each(|v| targets(v, &mut found));
                }
            }
            for key in ["always", "onDone"] {
                if let Some(v) = node.get(key) {
                    targets(v, &mut found);
                }
            }
            if found.iter().any(|t| {
                !t.is_empty() && !t.starts_with('#') && !t.starts_with('.') && {
                    let first = t.split('.').next().unwrap_or_default();
                    !siblings.contains(first)
                }
            }) {
                return true;
            }
            let Some(states) = node.get("states").and_then(Value::as_object) else {
                return false;
            };
            let keys: BTreeSet<String> = states.keys().cloned().collect();
            states.values().any(|child| walk(child, &keys))
        }
        walk(machine, &BTreeSet::new())
    }

    /// Whether a record is a reserved raise or a reserved send.
    fn raises(record: &Value) -> bool {
        matches!(
            record.get("type").and_then(Value::as_str),
            Some("scxml.raise" | "scxml.send")
        )
    }

    /// XState runs a reserved raise or send as a stand-in and raises nothing:
    /// its actions are those of the interpreter up to and past the first
    /// raise, and stop where the interpreter takes the raised event. Or the
    /// interpreter refuses the step for content only its caller can run,
    /// which XState runs as one action of that name.
    fn reserved_stand_in(w: &Witness<'_>) -> bool {
        if let Some(StepError::NeedsContent { .. }) = &w.detail.error {
            return true;
        }
        let Some(xstate) = w.xstate.filter(|x| !x.error) else {
            return false;
        };
        let Some(first) = w.chart.actions.iter().position(raises) else {
            return false;
        };
        xstate.actions.len() > first
            && xstate.actions.len() <= w.chart.actions.len()
            && xstate.actions[..] == w.chart.actions[..xstate.actions.len()]
    }

    /// XState's step has the interpreter's states and status, and its
    /// actions are the interpreter's with one or more reserved invocations
    /// among them.
    fn invocations(w: &Witness<'_>) -> bool {
        let Some(xstate) = w.xstate.filter(|x| !x.error) else {
            return false;
        };
        let invoke = |r: &&Value| r.get("type").and_then(Value::as_str) == Some("scxml.invoke");
        let theirs: Vec<&Value> = xstate.actions.iter().filter(|r| !invoke(r)).collect();
        xstate.actions.len() > theirs.len()
            && xstate.states == w.chart.states
            && xstate.status == w.chart.status
            && theirs.len() == w.chart.actions.len()
            && theirs.iter().zip(&w.chart.actions).all(|(a, b)| *a == b)
    }

    /// A microstep of the interpreter's step ran its transitions' content in
    /// document order, not in the order of selection, and XState's step is
    /// not an error and has the interpreter's states and status, and
    /// exactly the interpreter's actions with each microstep's transition
    /// content put back in selection order.
    fn content_reordered(w: &Witness<'_>) -> bool {
        let Some(xstate) = w.xstate.filter(|x| !x.error) else {
            return false;
        };
        w.detail.content_reordered
            && xstate.states == w.chart.states
            && xstate.status == w.chart.status
            && !w.detail.selection_unknown
            && w.detail.in_selection_order == xstate.actions
    }

    /// XState's step has the interpreter's states, and its actions are the
    /// interpreter's with the entry actions of the states between the
    /// domain and the parent run once more, as one block.
    fn history_from_inside(w: &Witness<'_>) -> bool {
        let blocks: Vec<&Vec<Value>> = w
            .detail
            .above_domain
            .iter()
            .filter(|b| !b.is_empty())
            .collect();
        let Some(xstate) = w.xstate.filter(|x| !x.error) else {
            return false;
        };
        if blocks.is_empty() || xstate.states != w.chart.states || xstate.status != w.chart.status {
            return false;
        }
        inserted(&xstate.actions, &w.chart.actions, &blocks)
    }

    /// Whether `theirs` is `ours` with each of `blocks`, in order, inserted
    /// whole at some place.
    fn inserted(theirs: &[Value], ours: &[Value], blocks: &[&Vec<Value>]) -> bool {
        let Some((block, rest)) = blocks.split_first() else {
            return theirs == ours;
        };
        (0..=ours.len()).any(|at| {
            theirs.len() >= at + block.len()
                && theirs[..at] == ours[..at]
                && theirs[at..at + block.len()] == block[..]
                && inserted(&theirs[at + block.len()..], &ours[at..], rest)
        })
    }

    /// How a sequence's runs compare.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub(super) enum Verdict {
        /// Every step agrees.
        Agree,
        /// Both runs end in an error at this step, and agree before it.
        BothFail(usize),
        /// The first difference is a stated one.
        Stated(&'static str, usize),
        /// The first difference is not stated.
        Differ(usize),
    }

    /// Compare XState's run with the interpreter's, step by step.
    pub(super) fn verdict(
        machine: &Value,
        sequence: &Sequence,
        ir: &ResolvedChart,
        xstate: &[Step],
        chart: &ChartRun,
        departure: Option<&'static str>,
    ) -> Verdict {
        let steps = chart.steps.len().max(xstate.len());
        for step in 0..steps {
            let ours = chart.steps.get(step);
            let theirs = xstate.get(step);
            if let (Some(a), Some(b)) = (ours, theirs) {
                if a == b {
                    continue;
                }
                if a.error && b.error {
                    return Verdict::BothFail(step);
                }
            }
            let Some(ours) = ours else {
                return Verdict::Differ(step);
            };
            let witness = Witness {
                machine,
                sequence,
                step,
                ir,
                xstate: theirs,
                chart: ours,
                detail: &chart.details[step],
                departure,
            };
            return match STATED.iter().find(|s| (s.shown)(&witness)) {
                Some(stated) => Verdict::Stated(stated.name, step),
                None => Verdict::Differ(step),
            };
        }
        Verdict::Agree
    }
}

#[test]
fn generator_is_seeded() {
    for width in [Width::Plain, Width::Wide, Width::Widest] {
        let a = generate(&mut Rng(7), width);
        let b = generate(&mut Rng(7), width);
        assert_eq!(a, b);
        let c = generate(&mut Rng(8), width);
        assert_ne!(a, c);
    }
}
