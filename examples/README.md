# Examples

SCXML charts and five Rust examples that use the crate: `annotations.rs`, `audit_evidence.rs`, `compile_to_dispatcher.rs`, `codegen.rs` and `resume.rs`.

## SCXML charts

Test fixtures and reference patterns. The library parses, validates, exports and resolves each file.

| File | Pattern | Key features |
|------|---------|--------------|
| `document_lifecycle.scxml` | Document approval flow | Linear states, review cycle, terminal archival |
| `new_product_approval.scxml` | Multi-stage NPA workflow | Guards, sequential approval chain |
| `onboarding_approval.scxml` | Client onboarding | Nested hierarchy, rejection paths, compliance checks |
| `parallel_checks.scxml` | Payment release screening | Parallel regions (sanctions + fraud), explicit join |
| `history_modes.scxml` | Case handling with interruptions | Shallow and deep history states, resumed from a paused state |
| `settlement.scxml` | Trade settlement | Deadline-triggered transitions (`delay="PT48H"`), auto-fail |

### XState files

`document_lifecycle.xstate.json` and `onboarding_approval.xstate.json` are XState v5 versions of the SCXML charts of the same name. The round-trip tests of the `xstate` feature read them.

## Rust examples

### `annotations.rs`

Reads a chart's `gnomes:*` annotations: checks their names against the host's register with `Statechart::extension_names`, then reads each row's annotations through a `resolve::SourceMap`, without parsing again.

```bash
cargo run --example annotations
```

### `audit_evidence.rs`

Records the guard and quorum verdicts each step relied on, from the host's `GuardEvaluator` and the transitions of each `Microstep`.

```bash
cargo run --example audit_evidence --features interpret
```

### `compile_to_dispatcher.rs`

Compiles a chart into a Rust event dispatcher by walking its `ResolvedChart`. It shows how a code generator for another target reads the IR. For a complete engine, use `scxml::codegen` (feature `codegen`).

```bash
cargo run --example compile_to_dispatcher                         # the chart written in the example
cargo run --example compile_to_dispatcher -- examples/settlement.scxml
```

Without an argument it compiles its inline chart; pass a path to compile another. It parses, validates and resolves the chart, then prints:

- `FINGERPRINT`: the fingerprint of the resolved chart.
- `State`: one variant per leaf (each atomic and final state).
- `START`: the leaves the chart starts in.
- `dispatch(config, event, guard)`: the configuration after one step, or `None` when no transition is enabled. Each active leaf takes its first enabled transition in `ResolvedChart::effective_transitions` order, so transitions inherited from ancestors apply. The standard's conflict rule drops a transition whose exit set meets an earlier one's. A guard is asked by its `GuardId`, with its text.

It handles compound, parallel and final states and eventless and multi-target transitions. It keeps no history record, so it refuses by name a chart that starts in or enters a history state. It runs no actions. It stops with a message on what it cannot compile.

### `codegen.rs`

The command line of the code generator; the crate has no binary. It parses, validates and resolves a chart and writes the generated module to a file or to standard output:

```bash
cargo run --example codegen --features codegen -- examples/settlement.scxml --out settlement_machine.rs
```

The generated module of every example is checked in under `tests/golden/codegen/`.

#### From a `build.rs`

The same calls work in a build script. Add `scxml` with the `codegen` feature as a build dependency:

```rust,no_run
// build.rs
fn main() {
    println!("cargo:rerun-if-changed=workflow.scxml");
    let xml = std::fs::read_to_string("workflow.scxml").expect("chart readable");
    let chart = scxml::parse_xml(&xml).expect("chart parses");
    scxml::validate(&chart).expect("chart is valid");
    let source = scxml::codegen::generate(
        &scxml::resolve(&chart).expect("chart resolves"),
        &scxml::codegen::CodegenOptions::default().with_source("workflow.scxml"),
    )
    .expect("chart can be generated");
    let out = std::path::Path::new(&std::env::var("OUT_DIR").expect("OUT_DIR")).join("workflow.rs");
    std::fs::write(out, source).expect("output writable");
}
```

Include it in the crate with `mod workflow { include!(concat!(env!("OUT_DIR"), "/workflow.rs")); }`. The generated file starts with plain comments and has no inner attributes, so `include!` accepts it. Implement `Guards` to answer the guards. Run the actions that `Config::step` returns, by index.

### `resume.rs`

Stores a run's snapshot and the events left, with the guard answers each was given, as JSON, then restores the snapshot on a fresh machine and finishes the run.

```bash
cargo run --example resume --features interpret
```

## Using the charts from Rust

```rust,no_run
use scxml::{parse_xml, validate, resolve, export};

let xml = std::fs::read_to_string("examples/settlement.scxml").unwrap();
let chart = parse_xml(&xml).unwrap();
validate(&chart).unwrap();

// Export to Graphviz DOT
let dot = export::dot::to_dot(&chart);

// Resolve for code generation / tooling consumption
let resolved = resolve(&chart).unwrap();
println!("Events: {:?}", resolved.events);
```
