# scxml: Roadmap

What is built: see [README.md](README.md).

## Known limitations

- A `<raise>`, or a `<send>` to `#_internal`, below an `<if>` or a `<foreach>` depends on a condition or value the crate does not evaluate. `Machine::begin` and `resume`, and the generated `Config::begin` and `resume`, run such a chart while the caller evaluates the content. `step`, `fire` and the simulator refuse it with `StepError::NeedsContent`.
- The generated `transition(state, event, &guards)` exists only for a chart in which every configuration has one leaf. Every chart has `Config::step`.
- Generated code needs Rust 1.85 or later (`GENERATED_CODE_MIN_RUST`).
- `codegen::generate` refuses a chart of more than 18,002 states, events or guard texts (`MAX_CHART_SIZE`), or 9,002 with serde derives (`MAX_CHART_SIZE_WITH_SERDE`), as `CodegenError::TooLargeToCompile`. The interpreter runs such a chart.
- The lenient XState readers drop a parallel state that a target list names after every target below it, with a warning. Every other list that is not a legal state specification is refused.

## Considered and rejected

- **Optional `serde` and `sha2`.** Rejected. Every build derives serde's traits on the model and the IR, and computes `ResolvedChart::fingerprint` with SHA-256. The JSON form is the `json` feature's.
- **SmallVec for transitions and children.** Rejected. `Transition` is ~200 bytes and `Action` ~100+ bytes, so inlining one element bloats the parent more than a 24-byte `Vec`. `CompactString` SSO already avoids identifier allocation.
- **String interning.** Rejected. Real identifiers (state ids, events, guards, targets) are under 24 bytes, so `CompactString` SSO stores them with no heap allocation. The largest real lifecycle charts reach ~150 states. Interning would save ~300 bytes on a 50-state chart. The IR refers to states, transitions, guards and actions by index into its tables, which is not interning for memory.
- **Parallel validation (rayon).** The parallel boundary is across charts, not within one. A caller validating thousands of charts uses `par_iter()`; the crate needs no change.

## Non-goals

- **Interpreter on a production hot path.** Compiled or generated native types serve it. The reference interpreter is in scope as semantics and oracle.
- **ECMAScript evaluation.** `<script>` content is stored verbatim, never evaluated. Guards are named predicates the caller resolves.
- **`<invoke>` and actor spawning.** Actor lifecycle belongs to the host, not the statechart.
- **Full W3C compliance.** The crate implements the subset that matters.
- **PlantUML export.** DOT and Mermaid cover visualization.
- **Python bindings.** The crate's differentiators do not translate well to Python.
