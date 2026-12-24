<img src="editors/vscode/images/icon.png" alt="" width="80">

# scxml: W3C SCXML statechart library for Rust

[![CI](https://github.com/GnomesOfZurich/scxml/actions/workflows/ci.yml/badge.svg)](https://github.com/GnomesOfZurich/scxml/actions/workflows/ci.yml)
![Coverage](https://raw.githubusercontent.com/GnomesOfZurich/scxml/badges/coverage.svg)
![Version](.github/badges/version.svg)
![Status](.github/badges/status.svg)
![License](.github/badges/license.svg)
[![Maintenance](https://img.shields.io/badge/maintenance-passively--maintained-yellowgreen.svg)](https://doc.rust-lang.org/cargo/reference/manifest.html#the-badges-section)

[crates.io](https://crates.io/crates/scxml) · [docs.rs](https://docs.rs/scxml) · [GitHub](https://github.com/GnomesOfZurich/scxml) · [Live Demo](https://gnomesofzurich.github.io/scxml/)

`scxml` is for state machines that are documents: workflows, approvals, protocols and UI state, written as [W3C SCXML](https://www.w3.org/TR/scxml/) statecharts ([Harel, 1987](https://doi.org/10.1016/0167-6423(87)90035-9)) that people and tools read, review, diff and approve. It parses, validates, composes, resolves, exports and diffs a chart, then runs it or generates Rust from it.

- **Read and check a chart without running it.** The default build parses, validates, diffs and draws charts. It never evaluates a guard or runs an action: actions stay data, so loading a chart from an editor or an outside source runs none of its content. For outside input, `parse_untrusted()` also limits size, counts and depth, and refuses DOCTYPE.
- **Catch authoring errors.** `validate` refuses duplicate ids, targets that name no state, unreachable states and deadlocked states. The unreachable-state rule is proved sound in Lean 4 for a model of the core of the interpretation algorithm: on a well-formed chart (`Chart.WF`) it never reports a state that some run enters. Tests, not proofs, check that the charts `resolve` accepts are well-formed.
- **Name the exact behaviour you approved.** `resolve` lowers a chart to an executable IR, `ResolvedChart`, with a stable SHA-256 fingerprint; two charts that resolve to the same IR share it. A generated module carries it, and a stored snapshot is refused by a chart with another fingerprint.
- **Change a workflow without a rebuild.** The `interpret` feature (off by default) runs the IR, so a chart loaded at run time is the workflow. Your code answers each guard and gets back the actions to run, in order. The interpreter is also the reference semantics for the supported subset and the oracle that generated code is tested against.
- **Compile a fixed chart to native Rust.** The `codegen` feature (off by default) generates a Rust module: enums of the chart's states and events, a `Guards` trait you implement, and `Config::step`. A differential test requires it to give the interpreter's configurations and actions on every example chart.
- **Use it wherever your code runs.** There is no async runtime and no web framework: the same `Statechart` works in a CLI, a web server, a desktop GUI or WebAssembly, and the crate builds for `wasm32-unknown-unknown`. The npm package `@gnomes/scxml` gives TypeScript code the same validation, export, resolve, diff and simulation. `#![forbid(unsafe_code)]` holds in every feature set.

| | |
|---|---|
| Organization | Gnomes (GitHub: `GnomesOfZurich`) |
| License | MIT OR Apache-2.0 |
| Rust | Edition 2024, MSRV 1.88 (raised only in a semver-breaking release) |
| Specification | [W3C SCXML](https://www.w3.org/TR/scxml/) (September 2015) |

---

## Installation

```bash
cargo add scxml
```

The default features are `xml`, `validate` and `export`: they parse SCXML, validate it and export DOT, Mermaid and XML. JSON needs the `json` feature: `cargo add scxml --features json`. See [Feature flags](#feature-flags) for the rest.

For the browser, install `@gnomes/scxml`, an ESM build of `wasm/` with TypeScript declarations. Its one class, `Chart`, reads a chart once, under limits you may pass.

```bash
bun add @gnomes/scxml
yarn add @gnomes/scxml
npm install @gnomes/scxml
```

### Upgrading

0.5.0 breaks code written against 0.4.0: `Span` gains `end`, `SpanTable::span_of` gives the text at fault, and `Limit` and the `ConfigError` of a generated module each gain a variant. It also refuses some documents, charts and microsteps that 0.4.0 took. [MIGRATION.md](MIGRATION.md) gives each change with what to do, from 0.4.0, 0.3.0 and 0.2.3; [CHANGELOG.md](CHANGELOG.md) lists every change by kind.

---

## Quick start

```rust
use scxml::{parse_xml, validate, export};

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
validate(&chart).unwrap();

let dot = export::dot::to_dot(&chart);         // Graphviz
let mmd = export::mermaid::to_mermaid(&chart);  // GitHub-native
```

---

## Capabilities

[docs/capabilities.md](docs/capabilities.md) has the detail and examples. [docs/architecture.md](docs/architecture.md) has the pipeline and the integration pattern.

- **Parse** SCXML XML and JSON (feature `json`) into a typed model. Executable content is kept as descriptors, never evaluated. ([parse](https://docs.rs/scxml/latest/scxml/parse/index.html))
- **Validate** structure and liveness, an authoring lint on top of conformance: duplicate ids, orphan targets, reachability, deadlocks; see departure 3. ([validate](https://docs.rs/scxml/latest/scxml/validate/index.html))
- **Resolve** to `ResolvedChart`: each transition stored once with its domain and entry set, transitions in priority order, a JSON form with a schema (feature `json`) that `ResolvedChart::from_json` reads back with every check, a SHA-256 `fingerprint()`. `SourceMap` maps each row back to the transition as written, with its extension attributes; `moves()` gives a `MoveMap` of the rows by source, target and event. ([resolve](https://docs.rs/scxml/latest/scxml/resolve/index.html))
- **Interpret** (feature `interpret`): one W3C macrostep per call, as a pure step function. `reachable` lists a superset of the states a run can enter; `configuration_graph` exports the configurations and moves that search visits, bounded by `ReachLimits`. ([interpret](https://docs.rs/scxml/latest/scxml/interpret/index.html))
- **Compose** charts with `compose::compose`: each becomes a region of one parallel state, its state ids prefixed with the part's name. `compose` does not validate the result. ([compose](https://docs.rs/scxml/latest/scxml/compose/index.html))
- **Cut** one state with everything below it out as a chart of its own with `cut::cut`, which lists what crossed the cut; `cut::narrow` returns the smallest such part that has a given validation error in itself. ([cut](docs/capabilities.md#cut-and-narrow))
- **Prove** (Lean 4, [lean/README.md](lean/README.md)), on a model of the core of the algorithm: on a well-formed chart (`Chart.WF`) the validator never reports a state some run enters, and selection is free of conflict (Appendix D); on a chart that also meets the stricter `Chart.HistorySeparated`, every configuration a run reaches is legal. Tests, not proofs, check that the charts `resolve` accepts are well-formed and that the interpreter agrees with the model; lean/README.md lists what the proofs leave out.
- **Simulate** (feature `interpret`): a test executor that runs event sequences on the interpreter. ([simulate](https://docs.rs/scxml/latest/scxml/simulate/index.html))
- **Generate** (feature `codegen`): a deterministic, `rustfmt`-clean Rust module whose `Config::step` returns the same configuration and actions as the interpreter. It serves charts of up to 18,002 states, events and guard texts (9,002 with serde derives) and refuses larger ones as `CodegenError::TooLargeToCompile`; the interpreter, which has no such limit, runs them. ([codegen](https://docs.rs/scxml/latest/scxml/codegen/index.html))
- **Export** SCXML XML, DOT, Mermaid `stateDiagram-v2`, JSON (feature `json`), and flat state and transition lists. ([export](https://docs.rs/scxml/latest/scxml/export/index.html))
- **Build, diff, stats**: a fluent builder, a structural diff that matches states by id, counts and nesting depth. ([builder](https://docs.rs/scxml/latest/scxml/builder/index.html), [diff](https://docs.rs/scxml/latest/scxml/diff/index.html), [stats](https://docs.rs/scxml/latest/scxml/stats/index.html))
- **Sanitize** untrusted input with `parse_untrusted()`: size, count and depth limits, safe identifiers, no DOCTYPE. ([sanitize](https://docs.rs/scxml/latest/scxml/sanitize/index.html))
- **Cache** a validated chart as an `rkyv` buffer (feature `rkyv`), read back without parsing. ([docs/performance.md](docs/performance.md))
- **Edit** SCXML with diagnostics, an outline, navigation, rename, hover and completion: the language server `scxml-lsp`, with an extension for VS Code. ([lsp/README.md](lsp/README.md), [editors/vscode/README.md](editors/vscode/README.md))
- **Run in the browser** from the npm package. The [live demo](https://gnomesofzurich.github.io/scxml/) edits, exports, diffs and simulates client-side.

![Live demo: settlement workflow with event simulation](demo/SCXML_Demo_01.png)

---

## W3C SCXML coverage

| Feature | Support | Notes |
|---------|---------|-------|
| `<state>` (atomic + compound) | Yes | Nested hierarchies with initial child |
| `<parallel>` | Yes | Orthogonal regions, all children active together |
| `<final>` | Yes | Terminal state enforcement |
| `<history>` (shallow + deep) | Yes | Resume where left off |
| `<transition>` | Yes | Event, guard, multiple targets, internal/external type |
| `<onentry>` / `<onexit>` | Yes | Action descriptors stored, not executed |
| `<datamodel>` / `<data>` | Partial | Declarations only, no ECMAScript |
| `<donedata>` | Descriptors | Stored on its final state in the model and the IR; `done.state.<id>` carries no data, and a generated module holds no `<donedata>` |
| System variables (`_event`, `_sessionid`, `_name`, `_ioprocessors`) | No | An event of the engines is a name; the caller keeps its data and the variables |
| `<raise>` / `<send>` / `<assign>` / `<log>` | Descriptors | Stored as data; the caller executes them |
| `<cancel>` | Descriptors | Stored with its sendid reference |
| `<if>` / `<elseif>` / `<else>` | Descriptors | Branch structure kept, conditions stored as strings |
| `<foreach>` | Descriptors | Array, item and index stored, body actions kept |
| `<script>` | Descriptors | Source text stored verbatim, never evaluated |
| `<invoke>` | Descriptors | Every attribute, params, content and `<finalize>` stored; no child session is spawned |

Guards are named predicate references. The caller maps each name to a boolean, so a chart stays pure data with no language-specific evaluation.

`tests/w3c/conformance.tsv` gives a verdict for each of the 202 documents of the W3C SCXML 1.0 implementation report suite, run through the interpreter and through a generated module. 40 pass in both and 4 fail, each for a departure listed below: 376 and 378 (item 7), 311 and 312 (item 8). 158 are not applicable. 111 of these run and reach `pass` in both through a data model, a sender, an event queue and invoked sessions written in the test, so the crate gives a caller what the requirement needs, but the caller meets it: sends and cancels (33), invocations (28), system variables and the data of events (26), executable content (14) and the data model (10). The other 47 need what the test leaves out: ECMAScript or XPath data (22), the Basic HTTP processor (12), a person to judge (9), a `<send>` form the Recommendation forbids (2), data from another document (1) and a construct of the suite's stylesheet (1).

### Departures from the Recommendation

The crate departs from the [Recommendation](https://www.w3.org/TR/scxml/) by design in these places. The scope limits in the table above are not departures. [docs/conformance.md](docs/conformance.md) gives each normative statement of sections 3 to 6 with its status, its code and its tests.

1. **A step is bounded.** The interpreter and the generated engine refuse a call past `max_microsteps` (default 1,000) as `StepError::Livelock`, past `max_actions` (default 100,000) as `TooManyActions` and past `max_queued_events` (default 10,000) as `TooManyQueuedEvents`. The Recommendation sets no bound and allows a macrostep that never ends. Why: every call returns. A refusal from `step`, `initial` or `fire` leaves the caller's configuration as it was. Under `begin` and `resume` the microstep and queue bounds cover the macrostep and `max_actions` one call's microstep, and a refusal comes after the caller ran the earlier microsteps' actions. A refusal is an error to the caller, never an event the chart can catch. To lift a bound, set it to `usize::MAX` in `Limits`; a call may then never return.
2. **A guard error refuses the step by default.** An error from the caller's `holds` or `quorum_met` refuses the call as `StepError::Guard`. Section 5.9.1 treats the guard as false and queues `error.execution`. Why: a failing host predicate stops the run instead of taking another branch. `Limits::with_guard_errors_as_false(true)`, on the interpreter's and the generated engine's `Limits`, gives the standard behaviour: the error counts as false (`Blocked::Guard`, or `Blocked::Quorum` for a quorum), `error.execution` is queued at selection, and a guard that keeps failing ends at `max_microsteps`.
3. **`validate` is an authoring lint on top of conformance.** `validate`, `validate_all`, `validate_report`, `StatechartBuilder::try_build`, `sanitize::check` and the untrusted readers refuse four things the Recommendation gives a meaning: an unreachable state (`Unreachable`), a non-final atomic state no transition can leave (`Deadlock`), two guardless transitions of one state with the same descriptor and delay (`ConflictingTransitions`), and an internal transition whose target is not a descendant of its source (`InternalTargetNotDescendant`). `parse_xml`, `parse_json`, `resolve`, the interpreter and the code generator accept such charts with the standard's meaning. Both liveness rules are sound: a state some run enters is never reported unreachable, and a state some run leaves, through its own, an ancestor's or another region's transition, is never reported deadlocked. Why: each is an authoring error in a reviewed chart. The Unreachable rule is proved sound in Lean 4 on a model of the core of the algorithm, for a chart that satisfies `Chart.WF` (`Chart.not_mem_unreachable`, [lean/README.md](lean/README.md)). Tests, not proofs, check that the charts `resolve` accepts satisfy it, and an oracle test checks the interpreter and `validate_all` against the model. No proof covers the Deadlock rule.
4. **Depth is bounded from the first read.** `parse_xml`, `parse_json` and the XState readers refuse a state deeper than depth 64 (65 levels, a top-level state at depth 0) while they read, and so do `validate`, `resolve`, the checks of a resolved chart, the code generator, `to_xml` and `to_xstate`. Actions nest at most 32 levels below a top-level action. The untrusted entries default to depth 20 (`InputLimits::max_depth`). The one way deeper: pass the same `Depth`, at most `Depth::CEILING` (128, 129 levels), to the `_with` form of every step the chart takes: `parse_xml_with` (`XmlOptions::with_max_depth`) or `parse_json_with` (`InputLimits::with_max_depth`), `validate_with`, `resolve_with` (`ResolveLimits::with_max_depth`), `check_with`, `Machine::try_new_with`, `state_graph_with`, `generate_with` and the writers' `_with` forms. A default form at a later step refuses the deeper chart. `resolve` also bounds states, transitions and entry sets (`ResolveLimits`). The Recommendation sets no limit. Why: work, memory and stack stay bounded on any input.
5. **A history state may write no transition.** `parse_xml`, `validate`, `resolve`, the untrusted readers, the interpreter and the code generator accept a `<history>` with no `<transition>` child, and take the parent's default entry as its default: when nothing is recorded, the history state enters the states the parent enters by default. `validate_report` and `warnings` list it as `Warning::HistoryWithoutDefault`. Section 3.10.2 requires the child: the `<transition>` of `<history>` "Occurs once". A `<transition>` that names no target is refused (`HistoryTransitionWithoutTarget`). Why: leaving the default out is a common authoring form, and the parent's default entry is the natural default.
6. **The untrusted readers hold identifiers to ASCII.** `parse_untrusted`, `parse_json_untrusted`, `parse_xstate_untrusted` and `sanitize::check` refuse an id, an id reference, an event name or any other identifier field that holds a character outside `A-Z a-z 0-9 _ - . :` (`ScxmlError::UnsafeIdentifier`). So they refuse valid ids such as `état`: the Recommendation types ids as XML IDs, which take letters of any script. `parse_xml`, `validate`, `to_xml`, `parse_json`, `resolve` and the interpreter accept such ids; the code generator needs a name override for them. Why: an identifier from an outside source carries no mixed-script look-alike and no bidirectional mark. [SECURITY.md](SECURITY.md) gives the rule.
7. **The handlers of one state are one list.** A state's `<onentry>` elements are read into the one list `on_entry`, and its `<onexit>` elements into `on_exit`, in document order; the IR and the generated modules carry the same list. Sections 3.8 and 3.9 make each handler a block of its own, so an error in one does not stop the next. A caller that ends a block at an error (section 4.9) therefore skips the later handlers too. Why: the model, the chart JSON and the IR layout hold one list, and a chart read back keeps its actions and their order. For a chart that depends on the boundary, put the content of one handler in a child or parent state.
8. **An `event` of `.*` is refused.** `validate`, `resolve` and the untrusted readers refuse the descriptor `.*` as `EmptyEventDescriptor`. By section 3.12.1 `.*` matches zero or more tokens, so alone it matches every event. Why: a `.*` with no name before it is more often a name left out than a wildcard. Write `*`, which matches the same events.
9. **A send's delay may also be an ISO 8601 duration.** `validate`, the entries built on it and the untrusted readers accept a `<send>` whose `delay` is a CSS2 time such as `1s` or `500ms`, the form section 6.2.2 gives, and also one such as `PT1S`, which it does not give. Any other text is refused as `InvalidDelay`. `parse_xml`, `resolve`, the interpreter and the code generator keep the text as written: read it with `IsoDuration::parse_css_time`, then with `IsoDuration::parse`. Why: `PT1S` is the syntax of the `delay` of a transition, and charts written for earlier versions hold it. For a chart that other processors run too, write the CSS2 form.
10. **Two forms are refused at the read.** `parse_xml` refuses a `<script>` with `src` (section 5.8.1) as `UnexpectedAttribute`, and an `initial` attribute with no id in it (section 3.11 allows an empty one) as `InvalidAttribute`. Why: the crate reads no second document, and an empty `initial` is more often a mistake than the default it stands for. Write the script inline, and leave `initial` out.
11. **An empty `<finalize>` reads as none.** `Invoke::finalize` is a list of actions, so `<finalize/>` and no `<finalize>` give the same model, IR and written XML. Section 6.5.2 gives the empty one a meaning of its own: each event of the invocation updates the locations in `namelist` and in the `<param>` children from the values it returns. Why: to tell the two apart changes the model, the IR and its fingerprint. Write an `<assign>` in the `<finalize>` for each location.

### Where the crate differs from Appendix D's pseudocode

[Appendix D](https://www.w3.org/TR/2015/REC-scxml-20150901/#AlgorithmforSCXMLInterpretation) of the Recommendation, "Algorithm for SCXML Interpretation", gives the interpreter as pseudocode and is informative. Where its pseudocode and the normative text disagree, the crate follows the normative text. [docs/appendix-d.md](docs/appendix-d.md) gives the chart, the lines and the tests for each point.

- **History entry stays below the domain.** A transition into a history state from inside its parent enters only states below its domain (sections 3.10.2 and 3.13, and `computeEntrySet`'s prose). The pseudocode also enters the restored states' ancestors up to the parent, which runs their `onentry` without an `onexit` or gives a region a second active child.
- **Each history state's default content runs.** When two history states of one parent take their defaults in one microstep, the crate runs both contents, in document order of the history states (sections 3.10.2 and 3.13). The pseudocode keeps one per parent, the last written.
- **Completion walks up through parallel states.** After a final state's parent raises `done.state`, each parallel ancestor whose regions are all final raises `done.state.<id>`, innermost first, once (section 3.1.3). The pseudocode checks only the grandparent, so a parallel state whose last region to finish is itself parallel never completes.
- **The domain is taken before the exits.** A transition exits and enters below one domain, taken from the recorded values as they stand before its exits (section 3.13, and `getTransitionDomain`'s prose). The pseudocode takes it again after `exitStates` has recorded them, so a row from inside the one region of a parallel state into its deep history state, with nothing recorded yet, would exit the parallel state and not enter it again.
- **History states are replaced before the entry set is built.** A transition or initial list enters the states its history states restore or default to, all at once (sections 3.10.2 and 3.13). The pseudocode completes the parent's parallel states after each history state, so a region completed by default for one gets a second child from the next.
- **The content of a microstep's transitions runs in document order.** When a state's transition is taken in one microstep with one of a state below it, their content runs in the document order of the transitions: the transition written first runs first (section 3.13). The pseudocode runs it in the order the atomic states selected them.

### Extensions

| Attribute | Purpose |
|-----------|---------|
| `delay="PT30M"` on `<transition>` | ISO 8601 duration for deadline-triggered transitions |
| `gnomes:quorum="3"` on `<transition>` | Approval quorum for governance workflows |
| Any other `gnomes:*` attribute on `<scxml>`, a state or a transition | Kept as extension data (`extensions`) and written back, never interpreted; `Statechart::extension_names` lists them and `resolve::SourceMap` reads them per row (example `annotations`) |

---

## Feature flags

| Feature | Default | Purpose |
|---------|---------|---------|
| `xml` | Yes | SCXML XML parsing and export |
| `json` | No | JSON parsing and export, the IR's JSON form and its schema |
| `validate` | Yes | Structural + liveness validation |
| `export` | Yes | DOT, Mermaid and the state graph; XML and JSON with `xml` and `json` |
| `interpret` | No | Reference interpreter over `ResolvedChart` (`scxml::interpret`) and its client `scxml::simulate` |
| `codegen` | No | Rust source generation from `ResolvedChart` (`scxml::codegen`) |
| `rkyv` | No | Zero-copy serialization for all model types |
| `xstate` | No | XState v5 JSON import and export |

```bash
cargo add scxml --features rkyv,xstate         # zero-copy + XState v5 import and export
cargo add scxml --features interpret,codegen   # reference interpreter + Rust code generation
```

`xml`, `json` and `xstate` turn on `validate`. The crate builds and tests with each feature alone, with none and with all. The WebAssembly bindings are a separate crate in `wasm/` (`scxml-wasm`, not published to crates.io). `scripts/build-wasm-package.sh` builds the npm package from it.

`xstate` is a bridge for moving charts between formats. It adds `parse_xstate()` and `to_xstate()`, which read and write XState v5 machine JSON. A round trip does not return the text it read: an exact event key `a` comes back as `a.*`, which also matches `a.b`, and every target as `#id`. The rustdoc of `to_xstate` lists the rest.

---

## Security model

Use `parse_untrusted()` for SCXML and `parse_json_untrusted()` for JSON from outside sources.
[SECURITY.md](SECURITY.md) gives the threat model, the limits and their defaults, and how to report a vulnerability.

---

## FAQ

**Does it read XState machines?**
The `xstate` feature reads and writes XState v5 machine JSON, within the limits its rustdoc states.

More answers: [docs/faq.md](docs/faq.md).

---

## Links

- [API reference](https://docs.rs/scxml) on docs.rs
- [Live demo](https://gnomesofzurich.github.io/scxml/), deployed on every push to `main`; local development in [demo/README.md](demo/README.md)
- [examples/README.md](examples/README.md): the example charts, the five Rust examples, and code generation from a `build.rs`
- [docs/capabilities.md](docs/capabilities.md), [docs/architecture.md](docs/architecture.md), [docs/performance.md](docs/performance.md), [docs/faq.md](docs/faq.md), [docs/appendix-d.md](docs/appendix-d.md), [docs/conformance.md](docs/conformance.md)
- [CHANGELOG.md](CHANGELOG.md), [ROADMAP.md](ROADMAP.md), [CONTRIBUTING.md](CONTRIBUTING.md), [SECURITY.md](SECURITY.md)

---

## License

Licensed under either of

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE) or http://www.apache.org/licenses/LICENSE-2.0)
- MIT License ([LICENSE-MIT](LICENSE-MIT) or http://opensource.org/licenses/MIT)

at your option.

The W3C test documents under `tests/w3c/`, which the published crate ships, are
copies of the W3C SCXML 1.0 Implementation Report test suite and are
distributed under the W3C 3-clause BSD License
([tests/w3c/LICENSE](tests/w3c/LICENSE)).
