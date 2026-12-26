# Changelog of the VS Code extension

The extension has the version of the `scxml` library it is released with.
The library's own changes are in the [repository's changelog](https://github.com/GnomesOfZurich/scxml/blob/main/CHANGELOG.md).

## 0.5.1

### Added

- The language server is built in on Linux, macOS and Windows; no Rust toolchain is needed. Elsewhere it is taken from `scxml.server.path` or the `PATH`.
- The log says where the server came from.
- Licence notices of the server's dependencies, in `THIRD-PARTY-NOTICES.txt`.

## 0.5.0

### Added

- The first release: `.scxml` files open as the language `scxml` with XML highlighting and an icon for light and dark themes, and `scxml-lsp` gives diagnostics, an outline of the states, go to definition, find references, rename, hover and completion.
