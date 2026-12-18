# Performance

Apple M4 Max (16 cores, 64 GB), rustc 1.100.1, `cargo bench --all-features --benches` (criterion, optimised build). Each figure is the median of criterion's 100 samples, per call. Other builds ran on the machine during the run, so the figures are upper bounds. The first column is the checked-in document lifecycle example, `examples/document_lifecycle.scxml` (5 states). The others are generated linear chains.

| Operation | Document example (5 states) | 10 states | 50 states | 500 states |
|-----------|-----------|-----------|-----------|------------|
| Parse XML | 18.0 µs | 32.2 µs | 131 µs | 1.60 ms |
| Validate | 4.08 µs | 7.09 µs | 32.6 µs | 437 µs |
| Resolve | 8.54 µs | 13.9 µs | 60.3 µs | 563 µs |
| Export DOT | 3.49 µs | 3.83 µs | 17.1 µs | 189 µs |
| Export XML | 2.80 µs | 2.12 µs | 14.8 µs | 242 µs |
| Export JSON | 5.92 µs | 19.3 µs | 104 µs | 776 µs |
| Flatten | 485 ns | 697 ns | 2.96 µs | 29.2 µs |
| IR fingerprint | 1.71 µs | 2.55 µs | 9.18 µs | 85.5 µs |
| IR to JSON | 11.3 µs | 18.1 µs | 88.2 µs | 878 µs |
| IR from JSON, checked | 66.4 µs | 121 µs | 523 µs | 4.47 ms |
| rkyv serialize | 1.22 µs | 1.93 µs | 8.24 µs | 71.8 µs |
| rkyv access (zero-copy) | 344 ns | 633 ns | 2.85 µs | 27.5 µs |
| rkyv deserialize | 1.41 µs | 2.55 µs | 10.6 µs | 101 µs |

The rows Parse XML, Validate and the three exports are from the comparison with 0.2.3 below, run under heavier load, and are the lower of its two rounds' medians. The other rows are from an earlier run of every benchmark. A 50-state chart parses, validates and exports to DOT in about 180 µs. All of these are cold-path operations.

## Compared with 0.2.3

0.2.3 and 0.3.0 ran on the same machine and toolchain, in two interleaved rounds of `cargo bench --bench statechart` (criterion, 1 s warm-up, 3 s measurement). Other builds kept the machine's load average near 45, so a ratio can move by about 0.7 from one run to the next. The XML export, whose code did not change between the two runs, measured 1.09 times 0.2.3 at 500 states in an earlier run of the same comparison, made before the savings in the reader, validation and the DOT export, and measures 1.81 here. Each figure is the lower of the two rounds' medians.

| Operation | 0.2.3, 500 states | 0.3.0, 500 states | 0.3.0 / 0.2.3 at 5, 10, 50 and 500 states |
|-----------|-----------|-----------|-----------|
| Parse XML | 672 µs | 1.60 ms | 1.26, 1.13, 0.92, 2.38 |
| Validate | 354 µs | 437 µs | 0.83, 1.07, 0.71, 1.23 |
| Export DOT | 74.1 µs | 189 µs | 1.43, 1.15, 1.37, 2.55 |
| Export XML | 134 µs | 242 µs | 0.83, 0.35, 0.78, 1.81 |
| Export JSON | 512 µs | 776 µs | 1.01, 1.76, 1.96, 1.52 |

On large charts 0.3.0 takes longer than 0.2.3 to parse (about 2.4 times at 500 states), to export DOT (about 2.5 times) and to export JSON (about 1.5 times). These three ratios at 500 states were 1.5 or more in both runs: 2.74, 2.40 and 1.72 in the earlier one. The XML export's was not (1.09 in the earlier run), and it takes about as long as in 0.2.3. So does validation: its ratio at 500 states fell from 2.71 in the earlier run to 1.23 with its savings, and it is 1.07 or less at the smaller sizes. The cost buys:

- **Parse.** Input limits, bounded stacks, the W3C rules on attributes and namespaces, typed errors with a position, and every field of the chart read.
- **Export DOT.** A styled node and a labelled edge for every state, every level of nesting and every initial target, with repeated ids drawn apart.
- **Export JSON.** Every field of the chart written.

The tests `tests/perf_parse.rs`, `tests/perf_validate.rs` and `tests/perf_export.rs` count allocations and hold them to bounds. On a 500-state chain:

| Operation | Allocations |
|-----------|-----------|
| `parse_xml` | 2,020 |
| `validate` | 2,522 |
| `validate::warnings` | 1,000 |
| Export DOT | 11, the same at any chain length |
| Export Mermaid | 20, growing only when its tables double |

At transition time a chart runs in the reference interpreter or in generated code:

| Step | Document example | 10 states | 50 states | 500 states |
|------|-----------|-----------|-----------|------------|
| Interpreter, a kept `Machine` | 1.34 µs | 1.29 µs | 1.38 µs | 1.30 µs |
| Interpreter, the free function `step` | 2.70 µs | 3.30 µs | 7.24 µs | 53.0 µs |
| Interpreter, `Machine::try_new` | 810 ns | 1.15 µs | 4.38 µs | 41.8 µs |

A step of a kept `Machine` does not grow with the chart; the free function builds a `Machine` in each call.

| Event sequence | `document_lifecycle` | `history_modes` | `parallel_checks` |
|----------------|-----------|-----------|-----------|
| Generated module | 6.15 µs | 9.07 µs | 7.58 µs |
| Interpreter | 9.97 µs | 18.8 µs | 15.0 µs |

`benches/step_scale.rs` and `benches/step_allocations.rs` measure a step from 5 to 5,000 states and count each case's work and allocations.

```bash
cargo bench --all-features --benches              # every figure above
cargo bench --bench statechart --features json
cargo bench --bench rkyv_bench --features rkyv
cargo bench --bench ir --features json
cargo bench --bench interpret --features interpret
cargo bench --bench codegen --features codegen,interpret
```

## rkyv cache

The `rkyv` feature stores a validated `Statechart` as a flat byte buffer, typically a few hundred bytes per workflow, in Valkey, Redis, a memory-mapped file or on disk.

- Access skips parsing: bytes to a usable archived model in 344 ns at 5 states and 27.5 µs at 500.
- Access makes no allocation.
- The XML in version control stays the source of truth. The buffer is a cache.
