# Capabilities

What each part of the crate does, with examples. The API reference is on [docs.rs](https://docs.rs/scxml).

## Parse

Parse W3C SCXML XML and JSON (feature `json`) into a typed model: `<state>`, `<parallel>`, `<final>`, `<history>`, `<transition>`, `<onentry>`, `<onexit>`, `<datamodel>`, and all W3C executable content (`<if>`, `<foreach>`, `<script>`, `<invoke>`, `<cancel>`). Executable content is kept as action descriptors for round-trip fidelity and never evaluated.

The XML reader keeps source positions. `parse_xml_with` returns a `SpanTable` beside the chart: the range, start and end, of each state, transition and action, of each id and reference to it, and of what a validation error (`span_of`) or a warning (`span_of_warning`, `warning`) is about. `state_at` gives the innermost state around a place. `parse_xml_located` gives the range of a refusal. `parse_xml` records none of it. The JSON and XState readers keep no source positions; their syntax errors name a line and column, or a JSON Pointer, in their text.

## Validate

Validate structure (duplicate ids, orphan targets, the initial state, final-state rules, compound and parallel rules) and liveness (BFS reachability from the initial state, deadlock detection that accounts for inherited transitions).

`diagnose` reads and validates an XML document for a tool that shows an author what is wrong and where: every error and warning comes with its range in the source. Where `parse_xml` stops at the first refusal, `diagnose` records it and goes on, so a tag that is being written, an element left open or an end tag that does not match hides nothing after it. When a part of the document could not be read, the rules about what a chart lacks are silent. A limit ends the reading, and so does the 1,000th refusal.

## Resolve

Resolve a chart into a `ResolvedChart`, with every implicit rule made explicit:

- One table holds every transition once, with its source, event descriptors, targets, and exit and entry sets by the W3C algorithm. States, guards and actions are referred to by position.
- `effective_transitions(state)` lists the transitions a state responds to, in priority order: its own, then each ancestor's.
- Compound and parallel states carry their default entry, history states their typed default, and the chart its initial entry.
- The event catalog lists every event name, sorted.
- Guards, actions and invocations are interned into tables, in canonical order.

```rust
use scxml::{State, Statechart, Transition, resolve};

let mut draft = State::atomic("draft");
draft.transitions.push(Transition::new("submit", "done"));
let chart = Statechart::new("draft", vec![draft, State::final_state("done")]);
let ir = resolve(&chart).unwrap();
assert_eq!(ir.states.len(), 2);
assert_eq!(ir.transitions.len(), 1);
assert_eq!(ir.fingerprint(), resolve(&chart).unwrap().fingerprint());
```

With the `json` feature, `to_json` writes the IR (schema in `schema/resolved-chart.layout-1.schema.json`) and `ResolvedChart::from_json` reads it back with every check. `fingerprint()` is a SHA-256 over a canonical byte form, so a chart always lowers to the same bytes. Tools that read the IR need not re-derive W3C transition semantics. `examples/compile_to_dispatcher.rs` walks it to write a `match`-based event dispatcher; for a complete engine, see Generate below.

`SourceMap` maps each row back to its source state and the transition as written, with the `gnomes:*` attributes `resolve` drops; `Statechart::extension_names` lists their names. `moves()` returns a `MoveMap`: the rows between a source and a target, the rows matching an event name, and the rows each state offers for it in priority order. `examples/annotations.rs` reads annotations this way.

## Compose

`compose::compose` places charts as the regions of one new parallel state. Each state id becomes `<part>.<id>` in states, targets, initial lists and `done.state.<id>` descriptors; guards, actions and other event names stay as written. It refuses an empty list of parts, a repeated state, data, send or invoke id, a chart script, and parts whose binding or data model language differ. The composed chart halts only if the caller adds a transition on the parallel state's done event to a top-level final state. `compose` does not validate the result; validate it as any other chart.

## Cut and narrow

`cut::cut` takes one state and everything below it out as a chart of its own. A transition that leaves the part goes to a new top-level final state, and the returned `Part` lists what crossed: the lists that lead out and in, the transitions around the part, the events raised outside that the part takes, and the ids of the data declared outside. While nothing crosses, a run of the part is the whole chart's run seen there. `Part::carries_over` says whether a finding of the part is one of the whole chart.

`cut::narrow` takes a chart and one of its validation errors and returns the smallest part, of the state the error names or of one around it, that has the error in itself. An error no part has, such as a top-level state nothing enters, comes back as `OnlyInContext`. The module documentation has the rules and their limits.

## Export

Export to five formats: SCXML XML (round trip), DOT (Graphviz), Mermaid `stateDiagram-v2` (renders on GitHub), JSON (feature `json`), and flat state and transition lists for frontends. DOT annotates delays, quorums and entry and exit actions. Mermaid draws parallel regions with separators. Each diagram exporter has `to_*()`, which returns a `String`, and `write_*()`, which streams to any `impl fmt::Write`.

## Simulate

A test executor, not a production runtime: check that a chart reaches the expected states for a sequence of events. It needs the `interpret` feature and is a client of the reference interpreter, so hierarchy, parallel regions, history, eventless transitions, raised events and delayed transitions all work. The caller's guard evaluator decides guards and quorums.

```rust
use scxml::interpret::guards_by_text;
use scxml::parse_xml;
use scxml::simulate::Simulator;

let xml = r#"
    <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="draft">
        <state id="draft">
            <transition event="submit" target="review"/>
        </state>
        <state id="review">
            <transition event="approve" target="done" cond="manager_ok"/>
        </state>
        <final id="done"/>
    </scxml>
"#;
let chart = parse_xml(xml).unwrap();

// Every guard holds and every quorum is met; pass your own closures to decide them.
let mut sim = Simulator::new(&chart, guards_by_text(|_guard| true, |_quorum| true));
sim.send("submit").unwrap();
assert_eq!(sim.state(), "review");
sim.send("approve").unwrap();
assert!(sim.is_final());
```

The simulator records transition history and can reset; `configuration()` gives every active state of a parallel chart. To see each microstep, the available transitions and the timers a step starts, drive `scxml::interpret::Machine` directly.

`interpret::reachable` lists a superset of the states a run can enter. `interpret::configuration_graph` returns the configurations and moves of that search, bounded by `ReachLimits::max_pairs`; when `is_complete()` holds, every microstep is a path of the graph, its targetless transitions first.

## Generate

Generate Rust source with the `codegen` feature (off by default):

```rust,no_run
use scxml::codegen::{CodegenOptions, generate};
use scxml::{parse_xml, resolve};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let chart = parse_xml(&std::fs::read_to_string("examples/settlement.scxml")?)?;
    let module: String = generate(&resolve(&chart)?, &CodegenOptions::default())?;
    std::fs::write("settlement_machine.rs", module)?;
    Ok(())
}
```

The module holds:

- a `State` enum (one variant per atomic or final state) and an `Event` enum from the event catalogue and the chart's internal events;
- a `Guard` enum, whose variants carry the guard's text as their doc comment, and a `Guards` trait you implement;
- a `Transition` enum of the chart's rows, action descriptors and the IR's fingerprint;
- `Config::step`, a macrostep that follows the interpreter's procedure and gives the same configurations, ordered actions and outcomes, under the same bounds;
- for a chart in which every configuration has one leaf, `transition(state, event, &guards)`, the state after the first microstep.

Parallel regions are not flattened into a product: the configuration is the set of active states. The output is deterministic and `rustfmt`-clean as emitted.

`generate` checks the chart at the default depth of 64; `generate_with` takes the `ResolveLimits` a deeper chart was resolved with. Both refuse a chart of more than 18,002 states, events or guard texts (`MAX_CHART_SIZE`), or 9,002 with serde derives (`MAX_CHART_SIZE_WITH_SERDE`), as `CodegenError::TooLargeToCompile`: those are the sizes measured to compile. The interpreter has no such limit and runs a larger chart.

A differential test runs the interpreter and the generated code of every example chart on the same random event sequences and requires equal results.

From the command line: `cargo run --example codegen --features codegen -- chart.scxml --out machine.rs`. From a `build.rs`: see [examples/README.md](../examples/README.md).

## Build

Build charts in code:

```rust
use scxml::builder::StatechartBuilder;

let chart = StatechartBuilder::new("draft")
    .state("draft", |s| {
        s.on_event("submit", "review").set_guard("has_documents");
    })
    .state("review", |s| {
        s.on_event("approve", "done").set_guard("manager_ok");
        s.on_event("reject", "draft");
    })
    .final_state("done")
    .build();
```

## Diff, stats, serialize

**Diff** two charts field by field, matching states by id; each difference is reported at its deepest path. **Stats**: state counts by kind, transition counts, maximum nesting depth. **Serialize** with rkyv for zero-copy reads (see [performance.md](performance.md#rkyv-cache)).

## Sanitize untrusted input

`parse_untrusted()` enforces size limits while it reads, refuses DOCTYPE declarations, validates the chart, checks every identifier and text, and bounds the counts, the depth and what `resolve` would build. Use it instead of `parse_xml()` for SCXML from external sources. `sanitize::parse_json_untrusted`, `xstate::parse_xstate_untrusted` and `sanitize::check` apply the same checks to chart JSON, XState JSON and a chart from any source.

```rust
use scxml::sanitize::{InputLimits, parse_untrusted};

let xml_from_user = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a"><final id="a"/></scxml>"#;
let chart = parse_untrusted(xml_from_user, &InputLimits::default().with_max_states(100)).unwrap();
assert_eq!(chart.initial, ["a"]);
```

The threat model and the default limits are in [SECURITY.md](../SECURITY.md#threat-model).

## Edit with a language server

`lsp/` holds `scxml-lsp`, a language server for SCXML documents: diagnostics with ranges, an outline of the states with the findings in each, go to definition, find references and rename for state ids, hover, and completion. `editors/vscode/` holds the VS Code extension over it. [lsp/README.md](../lsp/README.md) says how to install it.

## Run in the browser

The crate compiles to `wasm32-unknown-unknown`, and the npm package `@gnomes/scxml` is built from the bindings crate in `wasm/`. The demo is one HTML page that runs client-side: live SCXML editing, a normalized JSON view, Graphviz and Mermaid output, a semantic diff against the loaded baseline, the resolved form, and event simulation. See [demo/README.md](../demo/README.md).
