# SCXML for Visual Studio Code

Shows what is wrong in a W3C SCXML statechart and where, and moves around
it: diagnostics, an outline of the states, go to definition, find
references, rename, hover and completion for `.scxml` files, from the
language server `scxml-lsp` of the [scxml](https://github.com/GnomesOfZurich/scxml)
library. The package for your platform carries the server: nothing else is
installed.

![A chart in the editor: a transition of the state review targets "aproved", which names no state. The target is underlined, and the Problems view lists it with the two states it leaves unreachable.](images/diagnostic.png)

- Every error and warning of the chart's reader and validation, at the text
  at fault: a `target` that names no state, a repeated id, an attribute the
  element does not take, a state no transition reaches.
- The outline lists the states, nested as in the chart, with the number of
  findings in each.
- Go to definition and find references follow state ids from `initial`,
  `target` and `done.state.<id>` events; rename changes an id and every
  reference to it, and refuses a rename that would break the chart.
- Hover shows a state's kind, its default entry and the events it takes.
- Completion offers the states that can stand in `initial` and `target`, the
  events the chart uses, and the elements and attributes SCXML 1.0 allows
  at the place.
- `.scxml` files open as the language `scxml`, with XML highlighting and an
  icon of their own in light and dark themes. Highlighting works without
  the server.

What the server does, and does not do, is described in
[its own README](https://github.com/GnomesOfZurich/scxml/blob/main/lsp/README.md).
A document is data to it: it evaluates no expression, resolves no entity,
opens no file and no connection.

## Install

For Visual Studio Code, take the file `scxml-<platform>-<version>.vsix` for
your platform from the [releases](https://github.com/GnomesOfZurich/scxml/releases)
and choose **Install from VSIX...** in the `...` menu of the Extensions
view, or run `code --install-extension <file>`. In an editor that takes its
extensions from [Open VSX](https://open-vsx.org), such as VSCodium, search
for `SCXML` by `gnomes` in that view.

`SHA256SUMS-vscode` on the release lists each file's SHA-256, and
`gh attestation verify <file> --repo GnomesOfZurich/scxml` shows that the
release built it.

| Package | Carries a server for |
|---------|----------------------|
| `linux-x64`, `linux-arm64` | Linux on x64 and arm64, whatever its C library and release |
| `alpine-x64` | Alpine Linux on x64 |
| `darwin-x64`, `darwin-arm64` | macOS on Intel and Apple silicon |
| `win32-x64`, `win32-arm64` | Windows on x64 and arm64 |
| `scxml-<version>.vsix` | No platform: highlighting, and a server you install |

On another platform, or to run a server of your own, install `scxml-lsp`
with Rust and it is found on the `PATH`:

```bash
cargo install --locked --git https://github.com/GnomesOfZurich/scxml scxml-lsp
```

For a server in another place, give its full path in the setting below.

## Settings and commands

| Setting | Meaning |
|---------|---------|
| `scxml.server.path` | The full path of the `scxml-lsp` binary. Empty, the default: the server bundled with the extension, or else the first `scxml-lsp` on the `PATH`. |

The server is taken from the setting first, then from the extension's own
folder, then from the `PATH`; the log says which. The setting belongs to the
machine: a value in a workspace's settings is never used, trusted or not,
and relative entries of the `PATH` are passed over. So a folder you open
cannot choose the program that runs.

| Command | Does |
|---------|------|
| SCXML: Restart Language Server | Looks for the server again and starts it, after a change of the setting or a new build. |
| SCXML: Show Language Server Log | Shows which server was started, where it was found and what it wrote. |

## Work on the extension

With [Bun](https://bun.sh) and Rust, in a checkout:

```bash
cargo build --locked -p scxml-lsp    # at the root of the repository: the server the tests start
rustup target add x86_64-unknown-linux-musl   # the Rust target of the Linux packages: the tests read the notices of its musl
cd editors/vscode
bun install --frozen-lockfile        # runs no install script
bun test                             # needs no display; packs and checks the package for this platform
bun run pack                         # dist/scxml-<version>.vsix, the package without a server
cargo build --release --locked -p scxml-lsp --target x86_64-unknown-linux-musl   # the server of a platform, for the Rust target scripts/lib/targets.mjs names
bun scripts/pack.mjs --target linux-x64 --server ../../target/x86_64-unknown-linux-musl/release/scxml-lsp
                                     # dist/scxml-linux-x64-<version>.vsix, with that server
bun run check-package dist/scxml-linux-x64-<version>.vsix --target linux-x64
                                     # what the release checks: the files, the target, and the server starts
VSCODE=/path/to/code bun run test:vscode   # in a real editor; needs a display, or xvfb-run
```

A new release of musl in the Rust toolchain needs its COPYRIGHT file in
`notices/`; packing a Linux package stops and names it.

The release builds the server on a runner of each platform, packs and
checks each package there and attaches them to the GitHub release
(`.github/workflows/vscode-extension.yml` and `release.yml`); publishing to
Open VSX is a separate workflow a maintainer starts (`vscode-publish.yml`).

## Licence

MIT or Apache-2.0, at your option. `THIRD-PARTY-NOTICES.txt` in the package
holds the notices of the npm packages in the bundle, of the Rust crates the
server is built from, of the Rust standard library and, in the Linux
packages, of the C library musl.
