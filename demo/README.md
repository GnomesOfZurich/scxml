# scxml statechart editor demo

**[Live version](https://gnomesofzurich.github.io/scxml/)**, deployed on every push to `main`.

![Settlement workflow with event simulation](SCXML_Demo_01.png)

## Local setup

```bash
# One-time setup, from the repository root. wasm-pack is the version the
# workflows install. The build script refuses any wasm-bindgen CLI other
# than the version Cargo.lock locks; the second command installs that
# version.
cargo install --locked wasm-pack@0.15.1
cargo install --locked wasm-bindgen-cli@"$(awk '$0 == "name = \"wasm-bindgen\"" { getline; gsub(/^version = "|"$/, ""); print; exit }' Cargo.lock)"
rustup target add wasm32-unknown-unknown

# Build and serve
./scripts/build-wasm-package.sh --scope gnomes --sync-demo
cd demo && python3 -m http.server 8080
```

## Rebuild

After a Rust change, run this from the repository root and reload the page. The server keeps running.

```bash
./scripts/build-wasm-package.sh --scope gnomes --sync-demo
```

`--sync-demo` also copies the charts of [`../examples/`](../examples/) into `demo/examples/`, so the demo loads the checked-in examples.

## Features

- **Editor**: re-renders 300 ms after the last edit. A chart need not be valid to render.
- **Status bar**: state and transition counts, or the problem count and the first validation problem. When the simulation refuses the chart or a step, the refusal follows them.
- **Views**: Graph (DOT rendered to SVG by viz.js), JSON, DOT, Mermaid, Diff (semantic changes against the loaded baseline) and Resolved (the `ResolvedChart` envelope that code generators read).
- **Examples**: six, from the checked-in set: document lifecycle, NPA, settlement, parallel checks, onboarding approval, history modes.
- **Restore Baseline**: puts the loaded chart back in the editor.
- **Simulation**: send events, fire a delayed transition when its timer is listed, and see the active states highlighted in the graph. A blocked event shows its guard.
- **Guards**: toggle between "pass all" and "block all".
- **Transition history**: every transition taken.
- **Reset Simulation**: restarts the simulation; the source is unchanged.

Everything runs in the browser. The server only serves files.

## How it works

On each render, `Chart.fromXml` (WASM) reads the editor text. It applies the untrusted reader's limits and refuses a DOCTYPE, but does not require a valid chart. The page then calls:

| Call | Feeds |
|------|-------|
| `validate()` | status bar |
| `toDot()` | Graph and DOT |
| `toMermaid()` | Mermaid |
| `toJson()` | JSON |
| `resolve()` | Resolved |
| `diff()` from the baseline chart | Diff |
| `flatten()` | status-bar counts, graph highlighting |
| `start()`, `events()`, `step()`, `fire()` | simulation |

The simulation runs on the crate's interpreter in WASM. The page holds the configuration each call returns. After viz.js renders the SVG, the page sets the stroke of each active state's shape.
