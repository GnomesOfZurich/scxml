# FAQ

**Do I need an async runtime?**
No. The crate is synchronous, with no Tokio, async-std or smol in the dependency graph. Call it from sync or async code.

**Can I use this with axum / actix-web / rocket / poem?**
Yes. It has no web framework dependency. Parse and validate at startup, then pass the `Statechart` to your handlers as application state.

**Why not use enums and `match` blocks?**
Enums suit small, fixed machines. They fall short once you need hierarchy, parallel regions, history, loading from a database, diagrams for non-engineers, or formal validation. That point usually comes around 10 states, or when a non-engineer needs to read the definition.

**Is the Statechart model safe to deserialize from untrusted sources?**
Yes, through the untrusted entries (`parse_untrusted()` for XML): see the [threat model](../SECURITY.md#threat-model). Guards are names, not closures, so even a malicious but valid chart cannot run code.

**Does this work in WebAssembly?**
Yes. The crate compiles to `wasm32-unknown-unknown` unchanged. Use it from a Rust WASM application, or use the npm package built from the bindings in `wasm/`. The demo runs fully client-side.

**Why ship rkyv support?**
Multi-tenant systems load many workflow definitions on demand, and re-parsing XML on every read is waste. `rkyv` reads a validated `Statechart` back from a flat buffer without parsing or allocation. Sizes and figures: [performance.md](performance.md#rkyv-cache).

**Why not full W3C SCXML compliance?**
Full compliance means ECMAScript evaluation and `<invoke>` child sessions: embedding a JavaScript engine and acting as an execution environment. This crate does neither. The reference interpreter runs the W3C algorithm and leaves guards, actions and invocations to the caller. The README's [coverage table](../README.md#w3c-scxml-coverage) lists the scope, and [Departures from the Recommendation](../README.md#departures-from-the-recommendation) lists where the crate reads the text differently by design.

**Can I run this in production?**
Yes. Under `0.x` semver the public API may still change; a breaking change bumps the minor version (`0.2` → `0.3`).
