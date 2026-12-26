# Contributing to scxml

Bug reports, feature requests, documentation and code are welcome.

## Pull requests

1. Fork the repository and branch from `release/next`.
2. Follow the project's Rust conventions (AGENTS.md states them).
3. Add tests for new features and bug fixes.
4. Run before submitting:
   ```bash
   cargo test --all-features
   cargo clippy --all-features --all-targets -- -D warnings
   cargo fmt --check
   scripts/gates/matrix.sh /tmp/gates.results @lint   # or @tests, @docs, @msrv; no group runs all four
   bash scripts/ci/check-docs.sh
   ```
5. Write a line under `## [Unreleased]` at the top of CHANGELOG.md for a
   change a user sees; the first change after a release adds that heading
   above the release's own, and its link reference
   (`[Unreleased]: https://github.com/GnomesOfZurich/scxml/compare/vX.Y.Z...HEAD`,
   from the last tag) at the end of the file. Write a row in MIGRATION.md
   for a change that breaks code written against the last release.
6. Open a pull request against `release/next` that describes the change.

## Testing

The suite holds property tests (proptest) and a W3C conformance subset.

```bash
cargo test                                   # default features
cargo test --all-features                    # every feature
cargo test --test w3c_subset                 # W3C conformance subset
cargo clippy --all-features --all-targets    # lint
scripts/gates/matrix.sh --list               # the CI matrix's steps and groups
```

## Branches

Every change lands on `release/next` by pull request, one at a time. `main`
holds releases only: one squashed commit per release, from the release pull
request a maintainer opens from `release/next`. A fix to a released line
goes to `release/X.Y.x` when that branch exists, and is merged forward into
`release/next`.

## What runs on a pull request

Every job of `.github/workflows/ci.yml` runs on a pull request into
`release/next`, `release/X.Y.x` or `main`. Each calls a script you can run:

- `scripts/gates/matrix.sh <results-file>`: format; clippy for the default
  build, all features, each feature alone and wasm32; the tests and
  doc-tests of every feature set; rustdoc for every feature set; the docs.rs
  build on the nightly `scripts/gates/nightly-toolchain` names; and the
  minimum Rust (`rust-version` in Cargo.toml) for every feature set and
  target. `scripts/gates/matrix.sh --list` prints its steps and groups.
  CI runs `@tests` in parts, `@tests/<part>`, each on a runner of its own;
  the check "Tests (ubuntu-latest)", "Tests (macos-latest)" or "Tests
  (windows-latest)" passes only when every part of that system passed.
- `bash scripts/ci/require-tests.sh --logs <matrix logs> --list
  scripts/ci/required-tests.txt`: fails unless every listed test ran and
  passed, in the log of its step or in the logs of that step's parts.
- `scripts/gates/semver.sh` and `scripts/ci/check-breaks.sh`: each break
  against the last release needs its row in MIGRATION.md and its line in
  CHANGELOG.md. CI runs the check on the exact release
  `scripts/gates/semver-toolchain` names, one the pinned cargo-semver-checks
  reads, since a new stable may write rustdoc JSON it does not read yet.
- The checks under `scripts/ci/`: `check-workflows.sh`, `check-unsafe.sh`,
  `check-allows.sh`, `check-test-labels.sh`, `check-docs.sh`,
  `check-cooldown.sh`, `check-demo.sh` and `coverage.sh`, each with a
  `--self-test`, and `scripts/gates/check-features.sh`, which has none.
  `coverage.sh` judges the library's line coverage against 95.6% and prints
  the bindings' figure (`bindings (wasm/src), not counted`) after it, not
  judged; it does not measure the language server in lsp/. CI measures it in parts (`coverage.sh --parts` names them), each
  on a runner of its own; the check "Coverage" merges them and passes only
  when every part passed.
- `tombi lint --offline` over every tracked TOML file, with the rules of
  `tombi.toml`, on the tombi release `scripts/ci/install-tombi.sh` pins and
  installs. The script installs the Linux x86_64 binary only; locally,
  install the same release another way.
- `node scripts/ci/check-wasm-multivalue.mjs pkg/*.wasm` (with a
  `--self-test`), after the npm package is built: no function of its
  WebAssembly but an export returns more than one value, a return rustc can
  miscompile at -O on wasm32 (rust-lang/rust#127318). The release runs it
  on the optimised package before it attests the files.
- `scripts/gates/matrix.sh <results-file> lean-build lean-oracle` (the job
  "Lean model", with `SCXML_LEAN_ORACLE_SEED=0` and
  `SCXML_LEAN_ORACLE_CASES=500`), on the Lean release `lean/lean-toolchain`
  names: `lake build --wfail` checks the proofs of the model in `lean/` and
  builds its oracle, then the ignored tests of `tests/lean_oracle.rs`
  compare the interpreter, the validator, `compose` and
  `configuration_graph` with it. `bash scripts/ci/require-tests.sh --logs
  <matrix logs> --list scripts/ci/required-tests-lean.txt` fails unless
  those tests ran and passed. Without `lake` on the path, lean-build is skipped.
- `scripts/gates/matrix.sh <results-file> codegen-floor` (in `@msrv`)
  compiles the code generator's goldens with the Rust release
  `GENERATED_CODE_MIN_RUST` names (1.85.0), which must be installed beside
  the minimum Rust.

CI builds on three Rust releases: the minimum and stable (the channel
`rust-toolchain.toml` names) must pass; beta, an early warning of new lints,
may fail. No job restores a build cache. A pull request into `release/next`
also runs `mutants.yml` (cargo-mutants on the changed lines; a surviving
mutant fails it) and `hardening.yml` (the fuzz targets and the never-panic
properties with many cases). Run `scripts/gates/matrix.sh /tmp/gates.results`
and `scripts/ci/check-workflows.sh` before you open one.

## Golden files

Golden files under `tests/golden/` change only through `SCXML_BLESS=1` and
the test that writes them, in the commit that changes what they pin. The
commit message gives the reason.

Every golden is frozen: `fingerprints.v2.txt`, `canonical_bytes.hex`,
`ir/layout-1.json`, the generated modules under `codegen/` and
`codegen/shared/`, and the W3C conformance table `tests/w3c/conformance.tsv`.
A bless refuses to change a frozen golden ("is frozen: a bless does not
change it"). `SCXML_BLESS=1` still creates a missing golden, unfrozen. To
change a frozen golden on purpose, put its marker back in a commit of its
own with the reason: the first line of a text golden, or the file
`<golden>.unfrozen` beside a generated module (`tests/common/golden.rs`
gives both). Bless, then remove the marker before the release:
`check-release-agreement.sh` refuses an unfrozen golden.

## How a release is made

1. On `release/next`, set the version in Cargo.toml, wasm/Cargo.toml and
   editors/vscode/package.json
   (the npm package takes its version from the second, and the release
   refuses the two when they differ) and in Cargo.lock and fuzz/Cargo.lock.
   Under the `## [Unreleased]` heading at the top of CHANGELOG.md, which
   stays and is then empty, add the heading `## [X.Y.Z] - YYYY-MM-DD` over
   the entries, dated the day the pull request is merged, and turn its link
   reference at the end of the file into `[X.Y.Z]`, the comparison
   of the previous tag with `vX.Y.Z`. In editors/vscode/CHANGELOG.md, when
   it has an `## Unreleased` heading, that heading becomes `## X.Y.Z`.
2. Open the release pull request from `release/next` into `main` and merge
   it as one squashed commit.
3. `tag.yml` checks that Cargo.toml, wasm/Cargo.toml and CHANGELOG.md
   agree (`scripts/ci/check-release-agreement.sh`), creates the tag
   `vX.Y.Z` at that commit and starts `release.yml`.
4. `release.yml` checks that the tag is on `main` (or a `release/X.Y.x`
   branch) and agrees with Cargo.toml, wasm/Cargo.toml and CHANGELOG.md.
   It runs all of `ci.yml` and the semver check on the tagged commit,
   packages the crate and the npm package once with two SBOMs (library and
   bindings), builds the npm package a second time independently and
   requires the same bytes, and waits for a maintainer's approval. After it
   the crate, the npm package and the SBOMs are attested.
5. It then publishes the crate to crates.io. After a second
   approval, once crates.io holds the attested crate, it publishes the npm
   package. Both use trusted publishing (no stored token) and skip a registry
   that already has the version, so a re-run completes a release that
   stopped part-way. It attaches the files to the GitHub release and brings
   `release/next` level with `main`. To re-run a release:
   `gh workflow run release.yml --ref vX.Y.Z`.
6. Beside this, the same run builds the packages of the VS Code extension
   (`vscode-extension.yml`: one per platform with the language server,
   built and started on a runner of that platform, and one without a
   server), attests them after the approval and attaches them with their
   sums, `SHA256SUMS-vscode`, to the GitHub release. The crate and the npm
   package do not wait for them. When one of these jobs fails, re-run the
   failed jobs of the same run, `gh run rerun <run id> --failed`: another
   run builds packages of other bytes and does not mix them with the ones
   the release holds.
7. To publish the extension to [Open VSX](https://open-vsx.org) under the
   publisher `gnomes`, start `vscode-publish.yml` by hand with the tag,
   `gh workflow run vscode-publish.yml -f tag=vX.Y.Z`, and approve its
   deployment to the environment `open-vsx`. It checks the sums and the
   attestations of the release's packages, posts each one the registry does
   not hold, waits until the registry shows them and compares what it serves
   with the release's files. The owner sets the account, the namespace, the
   environment and its secret up once, as the head of that file lists.

A dry run is the release run with the approval rejected: the packages, the
SBOMs and the independent npm build run, nothing is attested or published,
and the same tag can run again.

## Dependency updates

No dependency version younger than seven days enters a lockfile.
`.cargo/config.toml` holds the resolver to that age.
`scripts/ci/check-cooldown.sh` checks every lockfile in CI.

The commit that brings a younger version ends with one of these trailers,
naming the crate:

| Trailer | When |
|---------|------|
| `Cooldown-Exempt: <advisory id> <crate>` | The version fixes a published advisory (RUSTSEC or GHSA id). |
| `Cooldown-Exempt: yanked <crate>` | Every release of the crate in the same semver-compatible series, from the one the lockfile held up to but not including the young one, is yanked. The check reads this from the local registry index and refuses the entry when it cannot. |

Resolve the update with `CARGO_RESOLVER_INCOMPATIBLE_PUBLISH_AGE=allow`, then
check that no other lockfile entry moved.

## License

Contributions are dual-licensed under [MIT](./LICENSE-MIT) and
[Apache-2.0](./LICENSE-APACHE). By contributing, you agree to this.

## Reporting issues

Use [GitHub Issues](https://github.com/GnomesOfZurich/scxml/issues) for bugs
and feature requests. Include steps to reproduce and the expected behaviour.

## Security

Email security@gnomes.ch. Do not open a public issue.
