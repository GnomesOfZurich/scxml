# scxml-lsp

A language server for W3C SCXML statecharts, over the `scxml` library: an
editor shows what is wrong in a chart and where, and moves around it.

It is a native binary that speaks the Language Server Protocol 3.17 on
standard input and output. To install it:

```bash
cargo install --locked --git https://github.com/GnomesOfZurich/scxml scxml-lsp
```

In a checkout, `cargo build --release --locked -p scxml-lsp` writes it to
`target/release/scxml-lsp`. An editor starts it, with `--stdio`
or without.

- **VS Code:** use the extension in [editors/vscode](../editors/vscode/README.md).
- **Neovim:** add this to its settings, which are written in Lua:

```lua
vim.filetype.add({ extension = { scxml = "scxml" } })
vim.lsp.config("scxml", { cmd = { "scxml-lsp" }, filetypes = { "scxml" } })
vim.lsp.enable("scxml")
```

## What it does

| Request | Answer |
|---------|--------|
| Diagnostics | Each error and warning of the library's reader, limits and validation, with its range, a code and the library's own message; `data.state` is the innermost state around it. The reader goes on after a refused construct, so one does not hide the others. |
| Outline | The states, nested as in the chart, each with its kind and the number of errors and warnings in it or below it. In a chart with more than 1,000 errors of validation, which the library does not list, it says `at least` or `errors not counted`. |
| Go to definition | From an id in `initial`, in `target` (those of `<initial>` and of a history's default among them) or in the event `done.state.<id>` to the state. A repeated id leads to each of its states. |
| Find references | From a state's id, or any reference to it, to the others. |
| Rename | Changes the id of a state and every reference to it. |
| Hover | The state's kind, its default entry, and the events it takes, those of its ancestors after its own. |
| Completion | In `initial` and `target`, the ids of the states that can stand there: for a default, those below its state. In the `event` of a transition, a `<raise>` or a `<send>`, the events the chart already uses. After `<`, the elements that can stand there; in a tag, the attributes it can still take. |

The server takes the whole text with each change (full synchronisation), and
positions count UTF-16 code units, the encoding every client supports. A burst
of changes is diagnosed once, for the newest text.

### Codes

A diagnostic's `source` is `scxml`, and its `code` is the name of the variant
of `ScxmlError` or `Warning` in kebab case: `unknown-target`,
`duplicate-state-id`, `unexpected-attribute`. A code does not change when a
message does. At most 1,000 diagnostics are listed for a document; one more,
`diagnostics-omitted`, says how many are not.

### When a rename is refused

The answer to a refused rename is an error with the reason, and nothing
changes. A rename is refused when

- the new name is not an NCName, or another state has it;
- the id names no state, or more than one;
- a part of the document cannot be read, since a reference may stand there;
- a transition on `done.state.<id>` would then fire for another state:
  `done.state.a` also matches the completion of a state `a.b`;
- a reference to a missing state already uses the new name;
- the rename would add an error.

The server does not change expressions. After a rename, a message lists the
lines where `In('id')`, or the event `done.state.<id>` in a `<raise>`, a
`<send>` or an expression, still uses the old name.

### Completion while the document is broken

Completion reads the text on its own, so it answers while a tag or a quote is
still open. It offers what SCXML 1.0 defines at the place and the library
reads, and `delay` on a transition. It offers no `gnomes:*` markup and
nothing in an expression, in inline content or in a foreign element. A list
of more than 1,000 entries is cut to those that start as the word does, and
is marked incomplete.

## Untrusted documents

A document is data. The server reads each one under the limits of
`InputLimits::default()` (see [SECURITY.md](../SECURITY.md#threat-model)), and
a document past one gets a diagnostic. It evaluates no expression, resolves
no entity a document declares, and refuses a DOCTYPE. It opens no file and no
connection: it knows the texts the editor sends and compares their URIs,
never following one. Hover texts are plain text, so a document cannot place a
link or a picture in them. A message over 128 MiB is skipped, and the editor
is told; at most 16 MiB of messages wait for the one being handled, or a
single longer one.
