# SCXML for Visual Studio Code

Shows what is wrong in a W3C SCXML statechart and where, and moves around it.

- `*.scxml` files open as the language `scxml`, with the XML highlighting of VS Code.
- The language server `scxml-lsp` gives diagnostics, an outline of the states,
  go to definition, find references, rename, hover and completion. The
  extension only starts it and passes messages on; what it does is described in
  [its own README](https://github.com/GnomesOfZurich/scxml/blob/main/lsp/README.md).

## Install the extension

The extension is one file, `scxml-<version>.vsix`. In the Extensions view,
choose **Install from VSIX...** in the `...` menu and pick the file. Or in a
terminal, in the file's folder:

```bash
code --install-extension scxml-*.vsix
```

To build the file from a checkout, with [Bun](https://bun.sh):

```bash
cd editors/vscode
bun install --frozen-lockfile
bun run pack          # writes dist/scxml-<version>.vsix
```

## Install the server

The extension starts a server you install. With Rust:

```bash
cargo install --locked --git https://github.com/GnomesOfZurich/scxml scxml-lsp
```

That puts `scxml-lsp` in cargo's `bin` folder, which is on the `PATH`. For a
server in another place, give its full path in the setting below.
Highlighting works without the server.

## Settings and commands

| Setting | Meaning |
|---------|---------|
| `scxml.server.path` | The full path of the `scxml-lsp` binary. Empty, the default: the first `scxml-lsp` on the `PATH`. |

The setting belongs to the machine: a value in a workspace's settings is never
used, trusted or not, and relative entries of the `PATH` are passed over. So a
folder you open cannot choose the program that runs.

| Command | Does |
|---------|------|
| SCXML: Restart Language Server | Looks for the server again and starts it, after a change of the setting or a new build. |
| SCXML: Show Language Server Log | Shows which server was started and what it wrote. |

## Work on the extension

```bash
cargo build --locked -p scxml-lsp    # at the root of the repository: the server the tests start
bun install --frozen-lockfile        # in editors/vscode; runs no install script
bun test                             # needs no display
bun run pack                         # writes dist/*.vsix and lists what it holds
VSCODE=/path/to/code bun run test:vscode   # in a real editor; needs a display, or xvfb-run
```
