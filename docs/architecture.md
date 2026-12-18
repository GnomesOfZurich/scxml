# Architecture

## Why SCXML

The point is the statechart semantics, not XML: hierarchical states, parallel regions, history, guards and event-driven transitions. Crates such as `statig`, `rust-fsm`, `finny` and `sm` define machines in code. This crate treats SCXML as an interchange format, handled outside the compiler.

The architecture has two speeds and a cache:

- **Cold path** (authoring and administration): parse, validate, simulate, export, review, diff.
- **Hot path** (your runtime): compile or generate native types from the validated chart or its `ResolvedChart`. Where a chart is itself configuration, the `interpret` feature runs it as it is.
- **Cache**: the `rkyv` feature stores a validated `Statechart` as a flat byte buffer, read back without parsing or allocation. The XML in version control stays the source of truth. See [performance.md](performance.md#rkyv-cache).

## Pipeline

```text
                    ┌──────────────┐
                    │  SCXML XML   │  ← interchange / editing
                    └──────┬───────┘
                           │ parse
                    ┌──────▼───────┐
                    │  Statechart  │  ← validated in-memory model
                    └──────┬───────┘
          ┌────────────┬───┴───┬────────────┐
          │            │       │            │
   ┌──────▼────────┐ ┌─▼──┐ ┌──▼──────┐ ┌───▼───────┐
   │  DOT / Mermaid│ │diff│ │simulate │ │  resolve  │
   │  JSON export  │ │    │ │         │ │           │
   └───────────────┘ └────┘ └─────────┘ └───┬───────┘
                                    ┌───────▼───────┐
                                    │ ResolvedChart │ ← executable IR
                                    └───────┬───────┘
                                    ┌───────▼───────┐
                                    │  Your native  │
                                    │  types        │
                                    └───────────────┘
```

Each stage is described in [capabilities.md](capabilities.md).

## Integration pattern

[SCXML](https://en.wikipedia.org/wiki/SCXML) is usually not the runtime. It is the document boundary between authoring tools and your native types.

```text
SCXML/XML -> parse -> Statechart -> compile -> your native runtime types
                                 -> resolve -> ResolvedChart (optional, for codegen/tooling)
your native runtime types -> decompile -> Statechart -> export XML -> SCXML/XML
```

- Admin tools and version control keep SCXML as the source of truth.
- Your application compiles validated `Statechart` values into its runtime types.
- Code generators and tools read the `ResolvedChart` that `resolve()` produces: one table of transitions with their exit and entry sets, and `effective_transitions` for the ones a state responds to.
- Existing runtime definitions decompile back into a `Statechart` for editing, diffing and export.

The crate owns the neutral middle: parse, validate, resolve, diff, simulate and export. Compile and decompile are domain-specific and belong to your application or an adapter crate.

```rust
use scxml::{State, Statechart, export, parse_xml, validate};

#[derive(Debug)]
struct WorkflowGraph {
    initial: Vec<String>,
    states: Vec<String>,
}

fn compile_to_workflow(chart: &Statechart) -> WorkflowGraph {
    WorkflowGraph {
        initial: chart.initial.iter().map(|id| id.to_string()).collect(),
        states: chart.iter_all_states().map(|state| state.id.to_string()).collect(),
    }
}

fn decompile_from_workflow(graph: &WorkflowGraph) -> Statechart {
    let states = graph
        .states
        .iter()
        .map(|id| State::atomic(id.as_str()))
        .collect();

    Statechart::new("", states).with_initial(graph.initial.iter().map(String::as_str))
}

let xml = r#"
    <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="draft">
        <state id="draft">
            <transition event="submit" target="done"/>
        </state>
        <final id="done"/>
    </scxml>
"#;

let chart = parse_xml(xml).unwrap();
validate(&chart).unwrap();

let compiled = compile_to_workflow(&chart);
let roundtripped = decompile_from_workflow(&compiled);
let xml_out = export::xml::to_xml(&roundtripped).unwrap();

assert!(xml_out.contains("<scxml"));
```

## Crate structure

```text
src/
  lib.rs              - public API, feature-gated re-exports, archive access
  depth.rs            - Depth, the depth limit every function takes
  error.rs            - ScxmlError and its typed fields
  builder.rs          - StatechartBuilder
  model/              - Statechart, State, Transition, actions, data model, invocations
  parse/              - XML (quick-xml) and JSON (serde) readers, and sanitize: the untrusted entries and checks
  validate/           - structural, liveness and semantic checks, warnings, ValidationReport
  resolve/            - ResolvedChart: the executable IR (transition table, exit and entry sets, canonical form, check, JSON, fingerprint)
  interpret/          - reference interpreter over ResolvedChart (feature `interpret`)
  codegen/            - Rust source generation from ResolvedChart (feature `codegen`)
  simulate.rs         - Simulator, a client of the interpreter (feature `interpret`)
  export/             - DOT, Mermaid, XML and JSON writers, and the state graph
  flatten.rs          - flat state/transition lists for frontends
  diff.rs             - semantic comparison (matches states by ID)
  index.rs            - StateIndex
  stats.rs            - StatechartStats metrics
  xstate/             - XState v5 JSON import/export
wasm/                 - the crate scxml-wasm: the Chart class of the npm package
schema/               - JSON schemas of the resolved chart, the state graph and the interpreter configuration
tests/                - roundtrip, W3C subset, properties, IR, interpreter, code generator, XState, edge cases, examples
examples/             - SCXML examples, compile_to_dispatcher.rs (a minimal dispatcher) and codegen.rs (the code generator on the command line)
benches/              - criterion benchmarks for parse, validate, export, rkyv, the IR and a step of each engine
fuzz/                 - fuzz targets (a workspace of its own)
lean/                 - a Lean 4 model of the interpretation algorithm, its proof and the oracle the tests compare with (not packaged)
docs/                 - reference pages: capabilities, architecture, performance, FAQ, where the crate differs from Appendix D
demo/                 - single-page HTML live editor + simulator
```

## Prior art

| Library | Language | What we took | What we avoided |
|---------|----------|-------------|-----------------|
| **Qt SCXML** | C++ | Compiled (AOT) mode is ~100x faster than interpreted | SCXML interpretation as the production execution path |
| **XState v5** | TypeScript | Guards as named string references | Coupling definitions to a specific language runtime |
| **Apache Commons SCXML** | Java | None | Embedding ECMAScript inside the statechart library |
| **statig** | Rust | Ergonomic builder API patterns | No serialization or interchange format |
