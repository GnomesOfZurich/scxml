#!/usr/bin/env bash
#
# The fuzz crate's dependencies are under the same checks as the crate's own.
# fuzz/ has a workspace and a lockfile of its own, so the checks that read
# Cargo.lock do not read it unless asked. This script asks:
#
#   - fuzz/Cargo.lock covers fuzz/Cargo.toml exactly: `cargo metadata
#     --locked` succeeds and leaves the file as it is (a change to the
#     manifest that the lock does not carry fails here, not in a fuzz run);
#   - every package both lockfiles name is held at one version
#     (scripts/ci/check-fuzz-lock.sh);
#   - the lockfile passes cargo deny with this repository's deny.toml
#     (advisories, bans, licenses, sources).
#
# The age of the lockfile's entries is read by scripts/ci/check-cooldown.sh,
# which reads every tracked Cargo.lock.
#
# Usage: scripts/gates/check-fuzz-supply-chain.sh
# Needs cargo, cargo-deny and python3. Fails when any is missing.

set -u

root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root" || exit 2

for tool in cargo cargo-deny python3; do
  if ! command -v "$tool" > /dev/null 2>&1; then
    echo "refused: $tool is not installed"
    exit 1
  fi
done

before=$(cksum < fuzz/Cargo.lock)
echo "== cargo metadata --locked --manifest-path fuzz/Cargo.toml"
cargo metadata --locked --format-version 1 --manifest-path fuzz/Cargo.toml > /dev/null || exit 1
if [[ "$(cksum < fuzz/Cargo.lock)" != "$before" ]]; then
  echo "refused: cargo changed fuzz/Cargo.lock"
  exit 1
fi
echo "== scripts/ci/check-fuzz-lock.sh"
bash scripts/ci/check-fuzz-lock.sh || exit 1
echo "== cargo deny --locked --manifest-path fuzz/Cargo.toml check"
cargo deny --locked --manifest-path fuzz/Cargo.toml check
