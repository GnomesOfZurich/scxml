#!/usr/bin/env bash
#
# The toolchain that runs here is the one rust-toolchain.toml names, with the
# components and targets it lists. The file names a channel (stable, beta or
# nightly, which move to each new release, or a dated nightly) or an exact
# release (X.Y.Z). It is only exercised when nothing outranks it, so this
# fails when RUSTUP_TOOLCHAIN is set (the variable wins over the file, and a
# gate run under it never reads the file), and otherwise asks rustup, the way
# every build here asks it:
#
#   - the active toolchain is chosen by <root>/rust-toolchain.toml and is the
#     channel the file names;
#   - rustc prints that release, for an exact release; for a channel it
#     prints a release of that channel (no pre-release tag on stable, a beta
#     or nightly tag on beta or nightly), and the release it prints is
#     written out, so a log names the compiler it ran on;
#   - every component the file lists is installed (llvm-tools-preview shows
#     as llvm-tools), and so is every target.
#
# A toolchain the file names that is not installed is not installed here:
# rustup is run with RUSTUP_AUTO_INSTALL=0 unless the caller allows the
# install, so a missing toolchain fails the check instead of fetching one.
#
# Usage:
#   scripts/gates/check-toolchain-pin.sh [--root <dir>]
#   scripts/gates/check-toolchain-pin.sh --self-test

set -u

root=$(cd "$(dirname "$0")/../.." && pwd)

check() {
  local file="$root/rust-toolchain.toml" channel components targets active rustc_v release_pattern installed c want t
  if [[ -n "${RUSTUP_TOOLCHAIN:-}" ]]; then
    echo "refused: RUSTUP_TOOLCHAIN is set to '$RUSTUP_TOOLCHAIN'; it outranks rust-toolchain.toml, so the pin file is not what runs"
    return 1
  fi
  if [[ ! -f "$file" ]]; then
    echo "refused: no rust-toolchain.toml under $root"
    return 1
  fi
  if ! command -v rustup > /dev/null 2>&1; then
    echo "refused: rustup is not installed"
    return 1
  fi
  channel=$(sed -n 's/^channel *= *"\(.*\)".*/\1/p' "$file" | head -n 1)
  components=$(sed -n 's/^components *= *\[\(.*\)\].*/\1/p' "$file" | tr -d '" ' | tr ',' '\n')
  targets=$(sed -n 's/^targets *= *\[\(.*\)\].*/\1/p' "$file" | tr -d '" ' | tr ',' '\n')
  if [[ -z "$channel" ]]; then
    echo "refused: rust-toolchain.toml names no channel"
    return 1
  fi
  echo "rust-toolchain.toml names: $channel (components: $(echo $components); targets: $(echo $targets))"
  cd "$root" || return 2
  active=$(RUSTUP_AUTO_INSTALL="${RUSTUP_AUTO_INSTALL:-0}" rustup show active-toolchain 2>&1 | head -n 1)
  echo "the active toolchain: $active"
  if [[ "$active" != "$channel-"* ]]; then
    echo "refused: the active toolchain is not $channel"
    return 1
  fi
  if [[ "$active" != *"overridden by"*"rust-toolchain.toml"* ]]; then
    echo "refused: the active toolchain is not chosen by rust-toolchain.toml"
    return 1
  fi
  rustc_v=$(rustc -V 2>&1)
  echo "rustc -V prints: $rustc_v"
  case "$channel" in
    stable) release_pattern='^rustc [0-9]+[.][0-9]+[.][0-9]+ ' ;;
    beta | beta-*) release_pattern='^rustc [0-9]+[.][0-9]+[.][0-9]+-beta([.][0-9]+)? ' ;;
    nightly | nightly-*) release_pattern='^rustc [0-9]+[.][0-9]+[.][0-9]+-nightly ' ;;
    *) release_pattern="^rustc ${channel//./[.]} " ;;
  esac
  if ! [[ "$rustc_v" =~ $release_pattern ]]; then
    echo "refused: rustc is not $channel"
    return 1
  fi
  if [[ "$channel" =~ ^(stable|beta|nightly)(-|$) ]]; then
    echo "the channel $channel is ${rustc_v%% (*}"
  fi
  installed=$(rustup component list --installed 2>&1)
  for c in $components; do
    want=${c%-preview}
    if ! grep -q "^$want-" <<< "$installed"; then
      echo "refused: the component $c is listed in rust-toolchain.toml and not installed"
      return 1
    fi
  done
  installed=$(rustup target list --installed 2>&1)
  for t in $targets; do
    if ! grep -qx "$t" <<< "$installed"; then
      echo "refused: the target $t is listed in rust-toolchain.toml and not installed"
      return 1
    fi
  done
  echo "OK: rust-toolchain.toml resolves to an installed $channel (${rustc_v%% (*}) with its components and targets"
}

self_test() {
  local dir failures=0 n=0
  dir=$(mktemp -d "${TMPDIR:-/tmp}/check-toolchain-pin.XXXXXX") || return 2
  # expect <want> <name> <fragment> [env assignments for the run]: this script on <dir>/root.
  expect() {
    local want=$1 name=$2 fragment=$3 out rc
    shift 3
    n=$((n + 1))
    out=$(env "$@" bash "$0" --root "$dir/root" 2>&1)
    rc=$?
    if [[ "$want" == pass && $rc -ne 0 ]] || [[ "$want" == fail && $rc -eq 0 ]]; then
      echo "FAIL $name: expected $want, got exit $rc: $out"
      failures=$((failures + 1))
    elif ! grep -qF -- "$fragment" <<< "$out"; then
      echo "FAIL $name: $want as expected, but the output lacks '$fragment': $out"
      failures=$((failures + 1))
    else
      echo "ok   $name ($want)"
    fi
  }
  mkdir -p "$dir/root"
  cp "$root/rust-toolchain.toml" "$dir/root/"
  expect pass "the repository's pin file" "resolves to an installed" X=1
  expect fail "the toolchain variable set" "outranks rust-toolchain.toml" "RUSTUP_""TOOLCHAIN=stable"
  printf '[toolchain]\nchannel = "stable"\n' > "$dir/root/rust-toolchain.toml"
  expect pass "the stable channel, which names no release" "the channel stable is rustc 1." X=1
  printf '[toolchain]\nchannel = "1.2.3"\n' > "$dir/root/rust-toolchain.toml"
  expect fail "a release that is not installed" "the active toolchain is not 1.2.3" X=1
  printf '[toolchain]\ncomponents = ["rustfmt"]\n' > "$dir/root/rust-toolchain.toml"
  expect fail "a pin file naming no channel" "names no channel" X=1
  rm -f "$dir/root/rust-toolchain.toml"
  expect fail "no pin file" "no rust-toolchain.toml" X=1
  sed 's/"clippy"/"clippy", "no-such-component"/' "$root/rust-toolchain.toml" > "$dir/root/rust-toolchain.toml"
  expect fail "a component that is not installed" "no-such-component" X=1
  sed 's/"wasm32-unknown-unknown"/"wasm32-unknown-unknown", "no-such-target"/' "$root/rust-toolchain.toml" > "$dir/root/rust-toolchain.toml"
  expect fail "a target that is not installed" "no-such-target" X=1
  find "$dir" -mindepth 1 -delete
  rmdir "$dir"
  echo "$n cases, $failures failed"
  [[ $failures -eq 0 ]]
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --root) root=$(cd "$2" && pwd) || exit 2; shift 2 ;;
    --self-test) self_test; exit $? ;;
    *) echo "unknown argument: $1" >&2; exit 2 ;;
  esac
done
check
