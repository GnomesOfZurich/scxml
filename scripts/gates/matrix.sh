#!/usr/bin/env bash
#
# Local gate matrix: formatting, clippy, the tests of every feature set,
# rustdoc, the docs.rs build and the minimum supported Rust. CI runs the same
# steps by calling this script, one group per job.
#
# Usage:
#   scripts/gates/matrix.sh <results-file> [step | @group ...]
#   scripts/gates/matrix.sh --list
#   scripts/gates/matrix.sh --self-test
#
# The repository is a workspace of two crates: the library scxml at the root
# and the WebAssembly bindings scxml-wasm in wasm/. A cargo command without
# -p builds the library only; the steps of the bindings name -p scxml-wasm.
# The features of the sets below are the library's, read from the
# [features] table of the root Cargo.toml.
#
# With no step named, runs the groups @lint, @tests, @docs and @msrv. A name
# after the results file runs that step; @<group> runs every step of a group:
#
#   @lint   toolchain, version-badge, fmt (both crates), clippy-default,
#           clippy-all-features, clippy-<feature> for each feature alone (so
#           code of one feature is linted without the others: codegen
#           without interpret), clippy-wasm-crate and
#           clippy-wasm-crate-xstate (the bindings, natively, all targets),
#           clippy-wasm32 and clippy-wasm32-xstate (the bindings for
#           wasm32-unknown-unknown, library target only: their tests need
#           the wasm test runner) and clippy-wasm32-lib (the library with
#           all features for wasm32-unknown-unknown)
#   @tests  test-<set> and doctest-<set> for default, all-features,
#           no-default and each feature alone; test-wasm-crate,
#           doctest-wasm-crate and test-wasm-crate-xstate (the bindings);
#           test-xstate-arbitrary-precision (the default features, json
#           and xstate, with serde_json's arbitrary_precision on)
#   @docs   rustdoc-<set> for default, all-features, no-default and each
#           feature alone, and rustdoc-wasm-crate (the bindings with
#           xstate), with warnings denied, and docsrs (the docs.rs build on
#           nightly)
#   @msrv   msrv-toolchain (fails unless `cargo +<rust-version> -V` prints
#           that release), msrv-metadata (`cargo metadata --locked` on that
#           release: it reads both manifests and resolves the whole graph
#           against Cargo.lock, compiling nothing), then msrv-<set>: cargo
#           check --lib of the library for default, all-features,
#           no-default and each feature alone, and msrv-all-targets: cargo
#           check --all-targets --all-features, the tests, benches and
#           examples too, whose dev-dependencies declare a rust-version no
#           higher than the crate's. The bindings have no msrv step: they are
#           built by wasm-pack with the toolchain rust-toolchain.toml
#           names only. Last, codegen-floor: the code generator's goldens
#           compiled by the rustc of the oldest Rust a generated module
#           supports (GENERATED_CODE_MIN_RUST in src/codegen/mod.rs), with
#           warnings denied, in the editions 2021 and 2024: each golden of
#           a module with its own engine as a crate of its own, and the
#           shared-mode goldens as one crate, the engine module beside the
#           chart modules that name it. The goldens that derive serde's
#           traits need the serde crate, which a lone rustc does not have,
#           and are left out.
#
# CI runs @tests in parts, each on a runner of its own, so that no runner
# runs every feature set in series. @tests/<part> runs the steps of a part:
#
#   @tests/proptest            test-all-features.proptest: the all-features
#                              tests of tests/proptest_invariants.rs
#   @tests/generated           test-all-features.generated: those of
#                              tests/generated_properties.rs,
#                              tests/codegen_differential.rs and
#                              tests/codegen.rs
#   @tests/rest                test-all-features.rest: every other target of
#                              test-all-features (the library, the examples,
#                              the benchmarks and every other [[test]] of
#                              Cargo.toml), and doctest-all-features
#   @tests/arbitrary-precision test-xstate-arbitrary-precision
#   @tests/feature-sets        every other step of @tests
#
# The three test-all-features.<part> steps run only by their part or their
# name: together they build and run each target of test-all-features once,
# the step @tests runs whole. The rest takes its test targets from the
# [[test]] entries of Cargo.toml, less those of the other two parts, so a new
# test file runs there (scripts/gates/check-features.sh fails a test file
# without an entry). scripts/ci/require-tests.sh reads the logs of the parts
# of a step as the log of that step.
#
# --list prints every step with its group ("@lint fmt", "named
# bench-smoke"), one per line, and a step of a part once more with its part
# ("@tests/rest doctest-all-features"); it runs nothing.
#
# Five steps run only when named: bench-smoke (every benchmark once, as a
# test), bench-wall-clock (the benchmarks measured), fuzz-build (the fuzz
# targets, on the nightly named below), lean-build and lean-oracle. The last
# two take the Lean model in lean/: lean-build runs `lake build --wfail`
# there, which checks the proofs and the examples, fails on any warning (a
# sorry anywhere among them) and on a constant of the model or the oracle
# that depends on an axiom past the three standard ones, and builds the model
# as the executable scxml-oracle (with the lake on
# the path: elan picks the release lean/lean-toolchain names; a missing lake
# is a skip); lean-oracle runs the ignored test of tests/lean_oracle.rs with
# the interpret and json features against that executable, or the one
# SCXML_LEAN_ORACLE names, so every case stored under
# tests/lean_oracle/regressions/ is replayed before the generated ones
# (SCXML_LEAN_ORACLE_SEED and SCXML_LEAN_ORACLE_CASES pass through).
#
# A name that is no step and no group fails the run (a rename that left a
# caller behind would otherwise run nothing and pass), and so does a run whose
# results file holds no step. A named step whose toolchain is missing is
# recorded as skipped, for the msrv steps as for the others.
#
# The nightly steps (docsrs, fuzz-build) name a dated nightly, the one in
# scripts/gates/nightly-toolchain, and print its version line into their logs;
# MATRIX_NIGHTLY=<toolchain> replaces it on a machine that holds the nightly
# under another name. The toolchain rust-toolchain.toml names is proved to be
# what runs by scripts/gates/check-toolchain-pin.sh (step toolchain).
#
# Writes the rustc and the cargo rust-toolchain.toml resolves to at the head
# of the results file ("# rustc X.Y.Z (...)", "# cargo X.Y.Z (...)"), and
# before the first step on another toolchain (the minimum Rust, the nightly)
# that toolchain's ("# +1.88.0: rustc 1.88.0 (...)"); then one line per step
# ("<step> <exit code>", or "<step> skipped (<reason>)" when the toolchain it
# needs is not installed), keeps the output of each step in <results-file
# without extension>-logs/<step>.log, and exits non-zero when any step failed or was skipped: a skip
# passes only for a step named in MATRIX_ALLOW_SKIP (space separated).
#
# The toolchain comes from rust-toolchain.toml. This script never sets
# RUSTUP_TOOLCHAIN, and the toolchain step fails when the caller has set it:
# the variable outranks the file, so the file would not be what runs. The
# minimum-Rust steps
# build in a target folder of their own (<target>/msrv), so two releases of
# Cargo never write one folder.

set -u

if [[ $# -lt 1 ]]; then
  echo "Usage: $0 <results-file> [step | @group ...] | --self-test" >&2
  exit 2
fi

root=$(cd "$(dirname "$0")/../.." && pwd)

# The table of the script's own argument handling. A shim stands in for cargo
# (every toolchain it is asked for is "not installed"), so no step that builds
# runs; the steps asked for here read files and ask rustup.
self_test() {
  local dir failures=0 n=0 self="$root/scripts/gates/matrix.sh"
  dir=$(mktemp -d "${TMPDIR:-/tmp}/matrix.XXXXXX") || return 2
  mkdir -p "$dir/bin"
  # With SHIM_TOOLCHAINS set, every +toolchain is installed and names
  # itself as its release. rustc only prints its version, with the
  # RUSTUP_AUTO_INSTALL it was given.
  printf '#!/bin/sh\nprintf "%%s%%s\\n" "$*" "${SCXML_LEAN_ORACLE:+ oracle=$SCXML_LEAN_ORACLE}" >> "%s/cargo.args"\ncase "$1" in\n  --version) echo "cargo 0.0.0-shim auto=${RUSTUP_AUTO_INSTALL-unset}" ;;\n  +*) if [ -n "${SHIM_TOOLCHAINS:-}" ]; then echo "cargo ${1#+} (shim)"; exit 0; fi; echo "error: toolchain $1 is not installed" >&2; exit 1 ;;\nesac\nexit 0\n' "$dir" > "$dir/bin/cargo"
  printf '#!/bin/sh\necho "$*" >> "%s/rustc.args"\ncase "$1" in\n  +*) if [ -n "${SHIM_TOOLCHAINS:-}" ]; then echo "rustc ${1#+} (shim)"; exit 0; fi; echo "error: toolchain $1 is not installed" >&2; exit 1 ;;\n  *) echo "rustc 0.0.0-shim auto=${RUSTUP_AUTO_INSTALL-unset}" ;;\nesac\nexit 0\n' "$dir" > "$dir/bin/rustc"
  # lake records the folder it runs in and its arguments.
  printf '#!/bin/sh\necho "$PWD $*" >> "%s/lake.args"\nexit 0\n' "$dir" > "$dir/bin/lake"
  chmod +x "$dir/bin/cargo" "$dir/bin/rustc" "$dir/bin/lake"
  # The header must not let rustup fetch a missing toolchain unless the
  # caller asks for it, so the cases below start from no setting.
  unset RUSTUP_AUTO_INSTALL
  # The minimum Rust and the nightly, read as the steps read them, so a move
  # of either changes no case below.
  local min night
  min=$(grep -m1 '^rust-version *=' "$root/Cargo.toml" | cut -d'"' -f2)
  [[ "$min" == *.*.* ]] || min="$min.0"
  night=$(tr -d '[:space:]' < "$root/scripts/gates/nightly-toolchain")
  # run <want> <name> <fragment> <env assignments> -- <arguments>: output and results together.
  run() {
    local want=$1 name=$2 fragment=$3 out rc envs=()
    shift 3
    while [[ "$1" != "--" ]]; do envs+=("$1"); shift; done
    shift
    n=$((n + 1))
    out=$(env PATH="$dir/bin:$PATH" "${envs[@]}" bash "$self" "$dir/r.txt" "$@" 2>&1)
    rc=$?
    out="$out"$'\n'"$(cat "$dir/r.txt" 2> /dev/null)"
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
  run fail "a step name that is no step" "unknown step no-such-step" X=1 -- no-such-step
  run fail "a typo of a step name" "unknown step test-all-feature" X=1 -- test-all-feature
  run fail "a group that does not exist" "unknown group @nogroup" X=1 -- @nogroup
  run fail "a step name next to a real one" "unknown step lint" X=1 -- version-badge lint
  run pass "a real step by name" "version-badge 0" X=1 -- version-badge
  run pass "the results file names the cargo it ran on at its head" "# cargo 0.0.0-shim" X=1 -- version-badge
  n=$((n + 1))
  if [[ "$(head -n 1 "$dir/r.txt")" == "# rustc "* ]] && [[ "$(sed -n 2p "$dir/r.txt")" == "# cargo "* ]] \
    && [[ "$(sed -n 3p "$dir/r.txt")" == "version-badge 0" ]]; then
    echo "ok   the results file names rustc, then cargo, then the steps (pass)"
  else
    echo "FAIL the results file does not start with rustc, then cargo, then the steps: $(cat "$dir/r.txt")"
    failures=$((failures + 1))
  fi
  run pass "the header asks rustup not to install a missing toolchain" "# rustc 0.0.0-shim auto=0" X=1 -- version-badge
  run pass "the header keeps the caller's RUSTUP_AUTO_INSTALL" "# cargo 0.0.0-shim auto=1" RUSTUP_AUTO_INSTALL=1 -- version-badge
  run pass "a step on the minimum Rust is preceded by that toolchain's rustc" "# +$min: rustc $min (shim)" SHIM_TOOLCHAINS=1 -- msrv-toolchain
  n=$((n + 1))
  if grep -qxF -- "# +$min: cargo $min (shim)" "$dir/r.txt" && [[ "$(tail -n 1 "$dir/r.txt")" == "msrv-toolchain 0" ]] \
    && [[ "$(grep -c -- "^# +${min//./[.]}: " "$dir/r.txt")" == 2 ]]; then
    echo "ok   the minimum Rust's rustc and cargo come once, before its step (pass)"
  else
    echo "FAIL the minimum Rust's rustc and cargo are not written once before its step: $(cat "$dir/r.txt")"
    failures=$((failures + 1))
  fi
  run pass "a step on the nightly is preceded by the nightly's rustc" "# +$night: rustc $night (shim)" SHIM_TOOLCHAINS=1 -- docsrs
  run fail "a named msrv step on a machine without the toolchain is recorded and fails" "msrv-default skipped" X=1 -- msrv-default
  run pass "the same step, the skip named by the caller" "allowed by MATRIX_ALLOW_SKIP" MATRIX_ALLOW_SKIP=msrv-default -- msrv-default
  run fail "the msrv group without the toolchain records every step" "msrv-all-features skipped" X=1 -- @msrv
  run fail "the msrv group without the toolchain records the step over every target" "msrv-all-targets skipped" X=1 -- @msrv
  run fail "a skip of one step does not allow another" "msrv-no-default skipped" MATRIX_ALLOW_SKIP=msrv-default -- msrv-default msrv-no-default
  run fail "the docs.rs build without its nightly" "docsrs skipped (toolchain $night not installed)" X=1 -- docsrs
  run fail "the fuzz build without its nightly" "fuzz-build skipped" X=1 -- fuzz-build
  run fail "the toolchain step with the variable set" "outranks rust-toolchain.toml" "RUSTUP_""TOOLCHAIN=stable" -- toolchain
  # The floor of the generated code, read from src/codegen/mod.rs.
  local floor
  floor=$(sed -n 's/^pub const GENERATED_CODE_MIN_RUST: &str = "\(.*\)";$/\1/p' "$root/src/codegen/mod.rs")
  run fail "the generated-code floor without its toolchain is recorded and fails" \
    "codegen-floor skipped (toolchain $floor not installed)" X=1 -- codegen-floor
  : > "$dir/rustc.args"
  run pass "the generated-code floor compiles the goldens with that release's rustc" "codegen-floor 0" \
    SHIM_TOOLCHAINS=1 CARGO_TARGET_DIR="$dir/target" -- codegen-floor
  n=$((n + 1))
  if grep -qF -- "+$floor --edition=2021 --crate-type=lib --emit=metadata -D warnings" "$dir/rustc.args" \
    && grep -qF -- "+$floor --edition=2024 --crate-type=lib --emit=metadata -D warnings" "$dir/rustc.args" \
    && grep -qE -- "tests/golden/codegen/[a-z_]+\.rs$" "$dir/rustc.args" \
    && grep -qF -- "$dir/target/codegen-floor/shared/lib.rs" "$dir/rustc.args" \
    && ! grep -qF -- "serde_" "$dir/rustc.args" && grep -qF 'mod engine;' "$dir/target/codegen-floor/shared/lib.rs"; then
    echo "ok   the floor step asks rustc +$floor for each golden and the shared crate in both editions, serde left out (pass)"
  else
    echo "FAIL the floor step asks rustc for something else: $(cat "$dir/rustc.args")"
    failures=$((failures + 1))
  fi
  # The list of steps, which runs nothing.
  local listed
  n=$((n + 1))
  listed=$(env PATH="$dir/bin:$PATH" bash "$self" --list 2>&1)
  if [[ $? -ne 0 ]]; then
    echo "FAIL --list: exit non-zero: $listed"
    failures=$((failures + 1))
  elif ! grep -qx "@tests test-wasm-crate" <<< "$listed" || ! grep -qx "@lint clippy-wasm32" <<< "$listed" \
    || ! grep -qx "@lint clippy-wasm32-lib" <<< "$listed"; then
    echo "FAIL --list: test-wasm-crate, clippy-wasm32 or clippy-wasm32-lib is not listed in its group: $listed"
    failures=$((failures + 1))
  elif ! grep -qx "@lint clippy-codegen" <<< "$listed" || ! grep -qx "@lint clippy-interpret" <<< "$listed" \
    || ! grep -qx "@msrv msrv-all-targets" <<< "$listed" || ! grep -qx "@msrv codegen-floor" <<< "$listed"; then
    echo "FAIL --list: clippy-codegen, clippy-interpret, msrv-all-targets or codegen-floor is not listed in its group: $listed"
    failures=$((failures + 1))
  elif ! grep -qx "@tests test-lsp-crate" <<< "$listed" || ! grep -qx "@lint clippy-lsp-crate" <<< "$listed" \
    || ! grep -qx "@docs rustdoc-lsp-crate" <<< "$listed" || ! grep -qx "@msrv msrv-lsp-crate" <<< "$listed"; then
    echo "FAIL --list: a step of the language server is not listed in its group: $listed"
    failures=$((failures + 1))
  elif ! grep -qx "named lean-build" <<< "$listed" || ! grep -qx "named lean-oracle" <<< "$listed"; then
    echo "FAIL --list: lean-build or lean-oracle is not listed as a named step: $listed"
    failures=$((failures + 1))
  elif grep -qE -- "-(dot|flatten|wasm)$" <<< "$listed"; then
    echo "FAIL --list: a step of a removed feature is listed: $(grep -E -- "-(dot|flatten|wasm)$" <<< "$listed")"
    failures=$((failures + 1))
  else
    echo "ok   --list names the steps of the three crates, clippy for each feature alone, msrv over every target, the generated-code floor, the Lean steps, and none of a removed feature (pass)"
  fi
  # The parts CI runs @tests in: every step of @tests but test-all-features in
  # one part, and test-all-features as its three parts, each in one part.
  local whole parted
  n=$((n + 1))
  whole=$(awk '$1 == "@tests" && $2 != "test-all-features" { print $2 }' <<< "$listed" | sort)
  whole=$(printf '%s\ntest-all-features.proptest\ntest-all-features.generated\ntest-all-features.rest\n' "$whole" | sort)
  parted=$(awk '$1 ~ /^@tests\// { print $2 }' <<< "$listed" | sort)
  if [[ -z "$parted" || "$whole" != "$parted" ]]; then
    echo "FAIL --list: the parts of @tests do not hold each of its steps once, test-all-features as its three parts: $(diff <(echo "$whole") <(echo "$parted"))"
    failures=$((failures + 1))
  elif ! grep -qx "named test-all-features.rest" <<< "$listed" || ! grep -qx "@tests/rest doctest-all-features" <<< "$listed"; then
    echo "FAIL --list: test-all-features.rest is not a named step, or doctest-all-features is not in @tests/rest: $listed"
    failures=$((failures + 1))
  else
    echo "ok   --list puts each step of @tests in one part, test-all-features as its three parts (pass)"
  fi
  run pass "a part runs its steps alone" "test-all-features.rest 0" X=1 -- @tests/rest
  n=$((n + 1))
  if [[ "$(grep -v '^#' "$dir/r.txt" | sort | tr '\n' ' ')" == "doctest-all-features 0 test-all-features.rest 0 " ]]; then
    echo "ok   @tests/rest runs test-all-features.rest and doctest-all-features, nothing else (pass)"
  else
    echo "FAIL @tests/rest runs other steps: $(cat "$dir/r.txt")"
    failures=$((failures + 1))
  fi
  run fail "a part that does not exist" "unknown part @tests/no-such-part" X=1 -- @tests/no-such-part
  : > "$dir/cargo.args"
  run pass "the three parts of test-all-features" "test-all-features.generated 0" X=1 -- @tests/proptest @tests/generated @tests/rest
  local targets named
  targets=$(awk '/^\[\[test\]\]/ { t = 1; next } /^\[/ { t = 0 } t && /^name *=/ { sub(/^name *= *"/, ""); sub(/".*$/, ""); print }' "$root/Cargo.toml" | sort)
  named=$(grep -- '--all-features' "$dir/cargo.args" | grep -v -- '--doc' | grep -oE -- '--test [A-Za-z0-9_]+' | cut -d' ' -f2 | sort)
  n=$((n + 1))
  if [[ -n "$targets" && "$targets" == "$named" ]] \
    && grep -qF -- "test --locked --all-features --lib --bins --examples --benches --test " "$dir/cargo.args" \
    && grep -qxF -- "test --locked --all-features --test proptest_invariants" "$dir/cargo.args"; then
    echo "ok   the parts of test-all-features name each [[test]] of Cargo.toml once, the rest the library, examples and benchmarks too (pass)"
  else
    echo "FAIL the parts of test-all-features do not name each [[test]] once: $(diff <(echo "$targets") <(echo "$named")) $(cat "$dir/cargo.args")"
    failures=$((failures + 1))
  fi
  # clippy-wasm32 asks cargo for the bindings crate on wasm32, whatever
  # targets this machine holds: a rustup stub says the target is installed.
  printf '#!/bin/sh\nif [ "$*" = "target list --installed" ]; then echo wasm32-unknown-unknown; exit 0; fi\nexit 1\n' > "$dir/bin/rustup"
  chmod +x "$dir/bin/rustup"
  : > "$dir/cargo.args"
  run pass "clippy-wasm32 with the target installed" "clippy-wasm32 0" X=1 -- clippy-wasm32
  n=$((n + 1))
  if grep -qF -- "clippy --locked -p scxml-wasm --target wasm32-unknown-unknown -- -D warnings" "$dir/cargo.args"; then
    echo "ok   clippy-wasm32 asks cargo for -p scxml-wasm --target wasm32-unknown-unknown (pass)"
  else
    echo "FAIL clippy-wasm32 asks cargo for something else: $(cat "$dir/cargo.args")"
    failures=$((failures + 1))
  fi
  # The Lean steps: lake build in lean/, then the oracle test against the
  # executable lake builds, or the one the caller names.
  : > "$dir/lake.args"
  run pass "lean-build with lake on the path" "lean-build 0" X=1 -- lean-build
  n=$((n + 1))
  if grep -qxF -- "$root/lean build --wfail" "$dir/lake.args"; then
    echo "ok   lean-build runs lake build --wfail in lean/ (pass)"
  else
    echo "FAIL lean-build asks lake for something else: $(cat "$dir/lake.args")"
    failures=$((failures + 1))
  fi
  : > "$dir/cargo.args"
  run pass "lean-oracle" "lean-oracle 0" X=1 -- lean-oracle
  run pass "lean-oracle with the executable named" "lean-oracle 0" SCXML_LEAN_ORACLE=/elsewhere/scxml-oracle -- lean-oracle
  n=$((n + 1))
  if grep -qxF -- "test --locked --features interpret,json --test lean_oracle -- --ignored oracle=$root/lean/.lake/build/bin/scxml-oracle" "$dir/cargo.args" \
    && grep -qxF -- "test --locked --features interpret,json --test lean_oracle -- --ignored oracle=/elsewhere/scxml-oracle" "$dir/cargo.args"; then
    echo "ok   lean-oracle runs the ignored oracle test against the executable lake builds, or the one named (pass)"
  else
    echo "FAIL lean-oracle asks cargo for something else: $(cat "$dir/cargo.args")"
    failures=$((failures + 1))
  fi
  find "$dir" -mindepth 1 -delete
  rmdir "$dir"
  echo "$n cases, $failures failed"
  [[ $failures -eq 0 ]]
}
[[ "$1" == "--self-test" ]] && { self_test; exit $?; }
listing=0
if [[ "$1" == "--list" ]]; then
  listing=1
  only="  "
else
  results=$1
  shift
  case "$results" in
    /*) ;;
    *) results="$PWD/$results" ;;
  esac
  logs="${results%.*}-logs"
  only=" $* "
  mkdir -p "$(dirname "$results")" "$logs"
  : > "$results"
fi
cd "$root" || exit 2

# The head of the results file: the rustc and the cargo rust-toolchain.toml
# resolves to here, so a red step that a new compiler explains reads as one.
# rustup is not let fetch a toolchain that is missing (unless the caller sets
# RUSTUP_AUTO_INSTALL): the toolchain step then refuses it, offline.
if [[ $listing -eq 0 ]]; then
  for tool in rustc cargo; do
    version=$(RUSTUP_AUTO_INSTALL="${RUSTUP_AUTO_INSTALL:-0}" "$tool" --version 2>&1 | head -n 1)
    echo "# ${version:-$tool --version printed nothing}" >> "$results"
  done
fi

# A step on another toolchain (the minimum Rust, the nightly) is preceded, the
# first time one runs, by that toolchain's rustc and cargo:
# "# +<toolchain>: rustc X.Y.Z (...)". on_toolchain names it around such steps.
on_toolchain=""
noted=" "
note_toolchain() {
  local tool version
  [[ -z "$on_toolchain" || "$noted" == *" $on_toolchain "* ]] && return 0
  noted+="$on_toolchain "
  for tool in rustc cargo; do
    version=$(RUSTUP_AUTO_INSTALL="${RUSTUP_AUTO_INSTALL:-0}" "$tool" "+$on_toolchain" --version 2>&1 | head -n 1)
    echo "# +$on_toolchain: ${version:-$tool +$on_toolchain --version printed nothing}" >> "$results"
  done
}

failed=0
group=""
part=""
known=" "
known_parts=" "
nightly=${MATRIX_NIGHTLY:-$(tr -d '[:space:]' < "$root/scripts/gates/nightly-toolchain" 2> /dev/null)}
if [[ -z "$nightly" ]]; then
  echo "refused: scripts/gates/nightly-toolchain names no nightly" >&2
  exit 2
fi

# selected <name>: the step is asked for by name, by its group, by its part,
# or by default (no argument) when its group is one of the default groups.
selected() {
  if [[ "$only" == "  " ]]; then
    [[ -n "$group" ]]
  else
    [[ "$only" == *" $1 "* || ( -n "$group" && "$only" == *" @$group "* ) || ( -n "$part" && "$only" == *" @$part "* ) ]]
  fi
}

# listed <name>: with --list, print the step with its group, and with its
# part when it has one, and say so.
listed() {
  [[ $listing -eq 1 ]] || return 1
  echo "${group:+@}${group:-named} $1"
  [[ -z "$part" ]] || echo "@$part $1"
}

# step <name> <command...>: run one step and record its exit code.
step() {
  local name=$1
  shift
  known+="$name "
  [[ -z "$part" || "$known_parts" == *" $part "* ]] || known_parts+="$part "
  listed "$name" && return 0
  selected "$name" || return 0
  note_toolchain
  echo "== $name: $*"
  "$@" > "$logs/$name.log" 2>&1
  local rc=$?
  echo "$name $rc" >> "$results"
  if [[ $rc -ne 0 ]]; then
    failed=1
    echo "-- $name failed with exit code $rc; last lines of $logs/$name.log:" >&2
    tail -n 40 "$logs/$name.log" >&2
  fi
}

# skip <name> <reason>: record a step whose toolchain is not installed. A
# skip is a failure unless the step is listed in MATRIX_ALLOW_SKIP (names
# separated by spaces) by the caller who knows the machine lacks its tool.
skip() {
  known+="$1 "
  listed "$1" && return 0
  selected "$1" || return 0
  echo "$1 skipped ($2)" >> "$results"
  if [[ " ${MATRIX_ALLOW_SKIP:-} " == *" $1 "* ]]; then
    echo "-- $1 skipped ($2), allowed by MATRIX_ALLOW_SKIP" >&2
  else
    echo "-- $1 skipped ($2); a skipped step fails unless MATRIX_ALLOW_SKIP names it" >&2
    failed=1
  fi
}

check_toolchain() {
  bash "$root/scripts/gates/check-toolchain-pin.sh"
}

# The nightly's own version line first, so a log names the nightly it ran on.
nightly_step() {
  rustc "+$nightly" -V
  "$@"
}

check_badge() {
  local version
  version=$(grep -m1 '^version *=' Cargo.toml | cut -d'"' -f2)
  echo "Cargo.toml version: $version"
  grep -q ">$version<" .github/badges/version.svg
}

with_rustdocflags() {
  local flags=$1
  shift
  RUSTDOCFLAGS="$flags" "$@"
}

has_target() {
  rustup target list --installed 2> /dev/null | grep -qx "$1"
}

# Features of the crate, read from the [features] table, without default.
features=$(awk '
  /^\[features\]/ { in_table = 1; next }
  /^\[/ { in_table = 0 }
  in_table && /^[A-Za-z0-9_-]+ *=/ { print $1 }
' Cargo.toml | grep -v '^default$')

# ── @lint ──────────────────────────────────────────────────────────────────
group=lint
step toolchain check_toolchain
step version-badge check_badge
step fmt cargo fmt --all -- --check
step clippy-default cargo clippy --locked --all-targets -- -D warnings
step clippy-all-features cargo clippy --locked --all-targets --all-features -- -D warnings
for feature in $features; do
  step "clippy-$feature" cargo clippy --locked --all-targets --no-default-features --features "$feature" -- -D warnings
done
step clippy-wasm-crate cargo clippy --locked -p scxml-wasm --all-targets -- -D warnings
step clippy-wasm-crate-xstate cargo clippy --locked -p scxml-wasm --all-targets --features xstate -- -D warnings
step clippy-lsp-crate cargo clippy --locked -p scxml-lsp --all-targets -- -D warnings
# The bindings for wasm32 take their library target only: --all-targets would
# build wasm/tests, which needs the wasm test runner's crate.
if has_target wasm32-unknown-unknown; then
  step clippy-wasm32 cargo clippy --locked -p scxml-wasm --target wasm32-unknown-unknown -- -D warnings
  step clippy-wasm32-xstate cargo clippy --locked -p scxml-wasm --target wasm32-unknown-unknown --features xstate -- -D warnings
  step clippy-wasm32-lib cargo clippy --locked -p scxml --target wasm32-unknown-unknown --all-features -- -D warnings
else
  for name in clippy-wasm32 clippy-wasm32-xstate clippy-wasm32-lib; do
    skip "$name" "target wasm32-unknown-unknown not installed"
  done
fi

# ── @tests ─────────────────────────────────────────────────────────────────
# Unit, integration, bench and example targets, then the doc-tests. Cargo
# skips a target whose required features are off.
group=tests
part=tests/feature-sets
step test-default cargo test --locked --all-targets
step doctest-default cargo test --locked --doc
# Whole here; CI runs it as the three test-all-features.<part> steps below.
part=""
step test-all-features cargo test --locked --all-targets --all-features
part=tests/rest
step doctest-all-features cargo test --locked --doc --all-features
part=tests/feature-sets
step test-no-default cargo test --locked --all-targets --no-default-features
step doctest-no-default cargo test --locked --doc --no-default-features
for feature in $features; do
  step "test-$feature" cargo test --locked --all-targets --no-default-features --features "$feature"
  step "doctest-$feature" cargo test --locked --doc --no-default-features --features "$feature"
done
step test-wasm-crate cargo test --locked -p scxml-wasm --all-targets
step doctest-wasm-crate cargo test --locked -p scxml-wasm --doc
step test-wasm-crate-xstate cargo test --locked -p scxml-wasm --all-targets --features xstate
step test-lsp-crate cargo test --locked -p scxml-lsp --all-targets
# The XState bridge reads a number that serde_json hands over as a map under
# arbitrary_precision; the default features keep tests/xstate.rs in the run,
# and json the tests of the chart's JSON reader and writer.
part=tests/arbitrary-precision
step test-xstate-arbitrary-precision cargo test --locked --all-targets --features json,xstate,serde_json/arbitrary_precision

# test-all-features in three parts, run only by their part or their name. The
# first two name their test targets; the rest is the library, the examples,
# the benchmarks and every [[test]] of Cargo.toml that neither names, so the
# three build and run each target of --all-targets once. A name below that is
# no [[test]] of Cargo.toml, or a target named by both, fails the step.
group=""
all_features_proptest=(proptest_invariants)
all_features_generated=(generated_properties codegen_differential codegen)
test_targets=$(awk '
  /^\[\[test\]\]/ { in_test = 1; next }
  /^\[/ { in_test = 0 }
  in_test && /^name *=/ { sub(/^name *= *"/, ""); sub(/".*$/, ""); print }
' Cargo.toml)
# all_features_part <test target...>: cargo test --all-features of those targets.
all_features_part() {
  local name args=()
  for name in "$@"; do
    if ! grep -qxF -- "$name" <<< "$test_targets"; then
      echo "refused: $name is no [[test]] of Cargo.toml"
      return 1
    fi
    args+=(--test "$name")
  done
  cargo test --locked --all-features "${args[@]}"
}
all_features_rest() {
  local name args=()
  local named=("${all_features_proptest[@]}" "${all_features_generated[@]}")
  for name in "${named[@]}"; do
    if ! grep -qxF -- "$name" <<< "$test_targets"; then
      echo "refused: $name is no [[test]] of Cargo.toml"
      return 1
    fi
  done
  if [[ -n "$(printf '%s\n' "${named[@]}" | sort | uniq -d)" ]]; then
    echo "refused: a test target is named by two parts of test-all-features"
    return 1
  fi
  for name in $test_targets; do
    [[ " ${named[*]} " == *" $name "* ]] || args+=(--test "$name")
  done
  cargo test --locked --all-features --lib --bins --examples --benches "${args[@]}"
}
part=tests/proptest
step test-all-features.proptest all_features_part "${all_features_proptest[@]}"
part=tests/generated
step test-all-features.generated all_features_part "${all_features_generated[@]}"
part=tests/rest
step test-all-features.rest all_features_rest
part=""

# ── @docs ──────────────────────────────────────────────────────────────────
group=docs
step rustdoc-default with_rustdocflags "-D warnings" cargo doc --locked --no-deps
step rustdoc-all-features with_rustdocflags "-D warnings" cargo doc --locked --no-deps --all-features
step rustdoc-no-default with_rustdocflags "-D warnings" cargo doc --locked --no-deps --no-default-features
for feature in $features; do
  step "rustdoc-$feature" with_rustdocflags "-D warnings" cargo doc --locked --no-deps --no-default-features --features "$feature"
done
step rustdoc-wasm-crate with_rustdocflags "-D warnings" cargo doc --locked -p scxml-wasm --no-deps --features xstate
step rustdoc-lsp-crate with_rustdocflags "-D warnings" cargo doc --locked -p scxml-lsp --no-deps --document-private-items
# The build docs.rs makes (see [package.metadata.docs.rs]).
if cargo "+$nightly" -V > /dev/null 2>&1; then
  on_toolchain=$nightly
  step docsrs nightly_step with_rustdocflags "--cfg docsrs -D warnings" cargo "+$nightly" doc --locked --no-deps --all-features
else
  skip docsrs "toolchain $nightly not installed"
fi
on_toolchain=""

# ── @msrv ──────────────────────────────────────────────────────────────────
# Minimum supported Rust, from rust-version in Cargo.toml.
group=msrv
msrv=$(grep -m1 '^rust-version *=' Cargo.toml | cut -d'"' -f2)
msrv_toolchain=$msrv
[[ "$msrv" == *.*.* ]] || msrv_toolchain="$msrv.0"
msrv_target="${CARGO_TARGET_DIR:-$root/target}/msrv"
if cargo "+$msrv_toolchain" -V > /dev/null 2>&1; then
  check_msrv_toolchain() {
    local got
    got=$(cargo "+$msrv_toolchain" -V)
    echo "cargo +$msrv_toolchain -V prints: $got"
    [[ "$got" == "cargo $msrv."* ]]
  }
  msrv_check() {
    cargo "+$msrv_toolchain" check --locked --lib --target-dir "$msrv_target" "$@"
  }
  msrv_check_lsp() {
    cargo "+$msrv_toolchain" check --locked -p scxml-lsp --all-targets --target-dir "$msrv_target"
  }
  msrv_check_all_targets() {
    cargo "+$msrv_toolchain" check --locked --all-targets --all-features --target-dir "$msrv_target"
  }
  # The whole graph against Cargo.lock, offline when CARGO_NET_OFFLINE is
  # set; the JSON is dropped, cargo's warnings stay in the log.
  msrv_metadata() {
    cargo "+$msrv_toolchain" metadata --locked --format-version 1 > /dev/null
  }
  on_toolchain=$msrv_toolchain
  step msrv-toolchain check_msrv_toolchain
  step msrv-metadata msrv_metadata
  step msrv-default msrv_check
  step msrv-all-features msrv_check --all-features
  step msrv-no-default msrv_check --no-default-features
  for feature in $features; do
    step "msrv-$feature" msrv_check --no-default-features --features "$feature"
  done
  step msrv-all-targets msrv_check_all_targets
  step msrv-lsp-crate msrv_check_lsp
  on_toolchain=""
else
  for name in msrv-toolchain msrv-metadata msrv-default msrv-all-features msrv-no-default $(for feature in $features; do echo "msrv-$feature"; done) msrv-all-targets msrv-lsp-crate; do
    skip "$name" "toolchain $msrv_toolchain not installed"
  done
fi

# The oldest Rust a generated module compiles on, from src/codegen/mod.rs.
floor=$(sed -n 's/^pub const GENERATED_CODE_MIN_RUST: &str = "\(.*\)";$/\1/p' src/codegen/mod.rs)
floor_target="${CARGO_TARGET_DIR:-$root/target}/codegen-floor"
if [[ -z "$floor" ]]; then
  echo "refused: src/codegen/mod.rs names no GENERATED_CODE_MIN_RUST" >&2
  exit 2
elif rustc "+$floor" -V > /dev/null 2>&1; then
  codegen_floor() {
    local golden edition name shared="$floor_target/shared" goldens=0
    mkdir -p "$shared"
    for golden in tests/golden/codegen/*.rs; do
      [[ "$(basename "$golden")" == serde_* ]] && continue
      for edition in 2021 2024; do
        rustc "+$floor" --edition="$edition" --crate-type=lib --emit=metadata -D warnings \
          --out-dir "$floor_target" "$golden" || { echo "$golden does not compile at $floor, edition $edition"; return 1; }
      done
      goldens=$((goldens + 1))
    done
    : > "$shared/lib.rs"
    for golden in tests/golden/codegen/shared/*.rs; do
      name=$(basename "$golden" .rs)
      [[ "$name" == serde_* ]] && continue
      printf '#[path = "%s"]\nmod %s;\n' "$root/$golden" "$name" >> "$shared/lib.rs"
    done
    for edition in 2021 2024; do
      rustc "+$floor" --edition="$edition" --crate-type=lib --emit=metadata -D warnings \
        --out-dir "$shared" "$shared/lib.rs" || { echo "the shared goldens do not compile at $floor, edition $edition"; return 1; }
    done
    echo "$goldens goldens and the shared goldens compile at $floor in the editions 2021 and 2024"
    [[ $goldens -gt 0 ]]
  }
  on_toolchain=$floor
  step codegen-floor codegen_floor
  on_toolchain=""
else
  skip codegen-floor "toolchain $floor not installed"
fi

# ── Named only ─────────────────────────────────────────────────────────────
group=""
step bench-smoke cargo bench --locked --all-features --benches -- --test
step bench-wall-clock cargo bench --locked --all-features --benches
if cargo "+$nightly" -V > /dev/null 2>&1; then
  on_toolchain=$nightly
  step fuzz-build nightly_step cargo "+$nightly" build --locked --manifest-path fuzz/Cargo.toml --bins
  on_toolchain=""
else
  skip fuzz-build "toolchain $nightly not installed"
fi
if command -v lake > /dev/null 2>&1; then
  lean_build() {
    (cd "$root/lean" && lake --version && lake build --wfail)
  }
  step lean-build lean_build
else
  skip lean-build "lake not installed"
fi
lean_oracle() {
  SCXML_LEAN_ORACLE="${SCXML_LEAN_ORACLE:-$root/lean/.lake/build/bin/scxml-oracle}" \
    cargo test --locked --features interpret,json --test lean_oracle -- --ignored
}
step lean-oracle lean_oracle

[[ $listing -eq 1 ]] && exit 0

# Every name asked for is a step or a group, and something ran.
for arg in "$@"; do
  case "$arg" in
    @lint | @tests | @docs | @msrv) ;;
    @*/*)
      if [[ "$known_parts" != *" ${arg#@} "* ]]; then
        echo "-- unknown part $arg (parts: $known_parts)" >&2
        failed=1
      fi
      ;;
    @*)
      echo "-- unknown group $arg" >&2
      failed=1
      ;;
    *)
      if [[ "$known" != *" $arg "* ]]; then
        echo "-- unknown step $arg (steps: $known)" >&2
        failed=1
      fi
      ;;
  esac
done
if ! grep -qv '^#' "$results"; then
  echo "-- no step ran: $results holds no step" >&2
  failed=1
fi

echo "results: $results"
cat "$results"
exit $failed
