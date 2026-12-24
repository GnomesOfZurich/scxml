# scxml agent guide

Canonical instructions for AI coding agents and automation in this repository.

## Instruction files

- `AGENTS.md` (this file) is the source of truth. Change guidance here first.
- `.claude/CLAUDE.md` and `.github/copilot-instructions.md` are thin adapters. They point here and hold only tool-specific deltas.
- Keep all three tracked. Do not add them to `.gitignore`.
- Never keep a second full copy of these instructions.

## Overview

`scxml` is a W3C SCXML statechart library for Rust. It parses, validates, visualizes, diffs, exports and simulates Harel statecharts.

- The default build is an inert document model. It lowers a chart to an executable IR, `ResolvedChart`.
- The reference interpreter (`src/interpret/`, feature `interpret`, off by default) defines the semantics and is the oracle for compiled code. It may also run configurable workflows.
- The code generator (`src/codegen/`, feature `codegen`, off by default) turns the IR into Rust source for production hot paths.

Goals: SCXML round-trip fidelity; validation and review tooling for workflow documents; a browser/WASM build for client-side inspection; a publishable, platform-agnostic crate with no runtime-framework coupling.

## Boundaries

- Keep the default build an inert document model. Execution belongs behind an opt-in feature and in compiled code.
- The crate owns the cold path: parsing, validation, export, diffing, flattening, statistics, sanitization, review and simulation.
- The hot path is downstream: native types compiled or generated from validated charts and their `ResolvedChart`.
- Any interpreter is opt-in (a Cargo feature, off by default) and runs over the IR. It never evaluates guards or actions; the caller supplies them.
- Guards are named predicates, not embedded logic.
- Actions are inert descriptors, not executable code.
- Platform-specific integration belongs downstream.
- Add no speculative feature that blurs this boundary.

## Generated code

- Deterministic: a pure function of the IR and the options.
- `rustfmt`-clean as emitted.
- Held equal to the interpreter by `tests/codegen_differential.rs`.
- The golden files in `tests/golden/codegen/` are frozen. A deliberate change puts the marker of `tests/common/golden.rs` back beside each golden it moves, blesses (`SCXML_BLESS=1`) and removes the marker before a release.
- A change to the engine text in `src/codegen/engine.rs` is a semantics change. The differential test must stay green.

## Repository map

- `src/model/`: data model
- `src/parse/`: SCXML XML and JSON parsing
- `src/validate/`: structural and liveness validation
- `src/export/`: XML, DOT, Mermaid and JSON exporters
- `src/flatten.rs`: flat graph projection
- `src/resolve/`: `ResolvedChart`, the executable IR (entry and exit sets, canonical ordering, interned guards and actions, fingerprint, JSON form, `SourceMap`, `MoveMap`)
- `src/compose.rs`: `compose`, charts as the regions of one parallel state
- `src/cut.rs`: `cut`, one state of a chart as a chart of its own, and `narrow`, the smallest part that shows a finding
- `schema/`: JSON Schemas of the IR's JSON form, of the state graph and of the interpreter's configuration
- `src/diff.rs`: structural diff
- `src/interpret/`: reference interpreter (feature `interpret`): `Machine` and its step, selection, entry and history, snapshots, reachability and the configuration graph
- `src/codegen/`: Rust source generation (feature `codegen`): `generate`, the fixed engine text, naming
- `src/simulate.rs`: test simulator, a client of the interpreter (feature `interpret`)
- `wasm/`: `scxml-wasm`, the wasm-bindgen `Chart` class the npm package and the demo use
- `lsp/`: `scxml-lsp`, the language server: diagnostics, outline, navigation, rename, hover and completion over standard input and output
- `editors/vscode/`: the VS Code extension, a thin client that starts `scxml-lsp`; its checks are `bun install --frozen-lockfile`, `bun test` and `bun run pack` there
- `tests/`: round-trip, invariants, examples, XState, W3C subset
- `examples/`: SCXML examples, XState JSON counterparts and five Rust examples
- `benches/`: criterion benchmarks
- `lean/`: a Lean 4 model of the core of the interpretation algorithm, outside the crate package: proofs of the validator's reachability closure, conflict-free selection, legal configurations, `compose`, parts cut out of a chart, the graph of configurations, the lists of `flatten` and the comparison of two charts, and the oracle `tests/lean_oracle.rs` compares the interpreter and the validator with the model on generated charts
- `demo/`: browser demo over the generated WASM package and synced example files
- `docs/`: reference pages linked from the README (capabilities, architecture, performance, FAQ, where the crate differs from Appendix D, conformance by statement)
- `scripts/build-wasm-package.sh`: WASM build and demo sync

## Coding rules

- Edition 2024. MSRV 1.88.
- Library code uses `thiserror`, never `anyhow`.
- Use `compact_str::CompactString` for model identifiers. Error payload fields may use `String` where compatibility requires it.
- No embedded scripting engine. Never evaluate `<script>`, `<invoke>`, `<if>`, `<foreach>` or `<cancel>`.
- Keep public APIs semver-safe, additive where practical.
- No public type carries `#[non_exhaustive]`. A breaking change bumps the version (the minor version before 1.0) and is stated in CHANGELOG.md and MIGRATION.md. A struct that grows gets constructors or setters, so callers need not write a literal.
- The types of `compact_str`, `rkyv` and `serde_json` appear in the public API. A major release of any of them is a breaking change of this crate, made only in a release that says so.
- No lint suppressions: no `_unused` bindings, no `#[allow(...)]`.
- Make minimal, targeted changes. Do not reformat unrelated code. Check behaviour after a change.

## Semantics to preserve

- The IR's canonical ordering rule is stated once, in the `resolve` module docs.
- The fingerprint layout is versioned (`FINGERPRINT_VERSION`) and pinned by `tests/golden/fingerprints.v2.txt`, `tests/golden/canonical_bytes.hex` and `tests/golden/ir/layout-1.json`.
- These goldens are frozen. Changing the ordering or the layout is a contract change: put each golden's marker line back, bless deliberately (`SCXML_BLESS=1 cargo test --features json --test ir_fingerprint --test ir_json`), remove the marker before a release and say so in the changelog.
- Structural validation recurses from top-level states. Never validate a nested state as a root.
- Liveness analysis respects inherited transitions.
- `Transition` has fluent `with_*` and mutable `set_*` methods.
- `delay` values use ISO 8601 duration syntax; on a `<send>` a CSS2 time (`1s`, `500ms`) is valid too.
- `gnomes:quorum` is a Gnomes extension and stays additive to standard SCXML.
- `diff::diff()` matches states by id, not by array position.
- `xstate::types` stays `pub(crate)`. XState integration goes through the parse and export functions.

## Security

- For untrusted input, use `parse_untrusted()`, not raw XML parsing.
- Reject `<!DOCTYPE>` and `<!ENTITY>` in untrusted flows.
- Enforce identifier validation and the configured input limits.
- Treat a `Statechart` as inert data.
- Keep the escaping guarantees of the XML, DOT and Mermaid exporters.

## Benchmarks

Benchmarks run on checked-in fixtures.

- Small realistic chart: `examples/document_lifecycle.scxml`, 5 states.
- Synthetic chains of 10, 50 and 500 states: parse, validate, export and `rkyv` (`benches/statechart.rs`, `benches/rkyv_bench.rs`); the IR's `resolve`, `fingerprint`, `to_json_string` and `from_json` (`benches/ir.rs`).
- A step of each engine: `benches/interpret.rs` and `benches/codegen.rs` on the examples; `benches/step_scale.rs` and `benches/step_allocations.rs` from 5 to 5,000 states, counting each case's work and allocations.
- `rkyv` benches use the same sizes when shown side by side.

When benchmarks change materially, update together: the benches above, `docs/performance.md`, and any demo or marketing copy that quotes measured numbers.

## Examples and interop

- Not every SCXML example needs an XState counterpart. XState JSON files give representative interop coverage.
- Prefer realistic examples that show hierarchy, parallelism, approval flow or review semantics.

## Demo

The browser demo is part of the product.

- It loads synced copies from `demo/examples/`.
- Build: `./scripts/build-wasm-package.sh --scope gnomes --sync-demo`.
- It shows graph, JSON, DOT, Mermaid, semantic diff, the resolved form and simulation.
- The loaded example is the review baseline. `Restore Baseline` resets the editor to it. `Reset Simulation` resets only simulation state and history.
- When example files or WASM exports change, update the demo and `demo/README.md` with them.

## Testing

Run the narrowest relevant checks first, broader ones when warranted.

```bash
cargo test
cargo test --all-features
cargo test --test codegen --features codegen                         # goldens, formatting, compile and refusal tests of the generator
cargo test --test codegen_differential --features codegen,interpret   # generated code against the interpreter
cargo test --test examples
cargo test --test w3c_subset
cargo test -p scxml-lsp                                              # the language server, driven over stdio
cargo clippy --all-features --all-targets
cargo bench --bench statechart --features json
cargo bench --bench rkyv_bench --features rkyv
./scripts/build-wasm-package.sh --scope gnomes --sync-demo
```

The CI matrix runs every feature set. Run it, or one of its groups, before a pull request:

```bash
scripts/gates/matrix.sh --list                         # every step and group
scripts/gates/matrix.sh <results-file> @lint           # or @tests, @docs, @msrv; no group runs all four
bash scripts/ci/require-tests.sh --logs <matrix logs> --list scripts/ci/required-tests.txt
bash scripts/ci/check-docs.sh                          # the documents against the tree
```

The W3C conformance table and the property that generated modules agree with the interpreter need `rustc` on the path, or `RUSTC`:

```bash
cargo test --no-default-features --features interpret,codegen,xml --test w3c_conformance                   # tests/w3c/conformance.tsv is a frozen golden, as CONTRIBUTING.md states
cargo test --no-default-features --features codegen,interpret,validate,xml --test generated_properties     # PROPTEST_CASES sets the charts, 64 by default
```

After editing examples, demo behaviour, the figures in `docs/performance.md` or WASM bindings, check the affected surface directly.

## Documentation

- `docs/performance.md` matches the measured benchmarks.
- `demo/README.md` matches the demo's behaviour.
- The README's "Departures from the Recommendation" lists every place the crate departs from the W3C text by design, and `docs/appendix-d.md` every place it differs from Appendix D's informative pseudocode; `docs/conformance.md` gives the status of each normative statement. A change to the interpreter's or the resolver's reading of the text updates all three.
- Keep benchmarks, examples, demo and docs consistent with each other.
- No stale counts, example inventories or build steps in instruction files.
- One canonical explanation per topic; no drifting copies.

License: MIT OR Apache-2.0.
