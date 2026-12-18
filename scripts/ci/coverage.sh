#!/usr/bin/env bash
#
# Line coverage of the library, gated. The test suite runs twice with
# coverage instrumentation (`-C instrument-coverage`), once for the default
# features and once for all features, in a target folder of its own; the
# test executables are taken from cargo's JSON messages; llvm-profdata merges
# the profiles and llvm-cov exports them as lcov and writes the HTML pages.
# The figure counts the library lines of src/ only: scripts/lib/lcov_library.py
# drops every item behind `#[cfg(test)]` (the unit-test modules written inside
# the files of src/), so the figure is the coverage of the code a release
# ships, and writes the summary as JSON, read with jq, with a figure for
# each directory directly under src/ beside the total (src/resolve,
# src/interpret, src/codegen, ...), printed and, in a GitHub run, written to
# the job summary; only the total is judged. The HTML pages show
# every instrumented line, test modules included. Fails when it is under
# MIN_LINE_PERCENT, and fails when a feature set does not build, when cargo
# names no test executable, when no profile data is written, or when no
# library line is found. The threshold is the figure measured when it was
# last set, less one point, rounded down to one decimal (96.70% of the library
# lines when it was set to 95.6). It is re-derived when the set of counted
# lines changes, as it did when the WebAssembly bindings left src/ for a
# crate of their own, and otherwise raised by a reviewed commit, never
# lowered to let a change through. The figure is the coverage of the scxml
# package by its own tests, which a user of the crate can run again: the
# native body tests of the workspace's other crate (the bindings in wasm/)
# do not count toward it. Those tests are measured apart, in a third run,
# and the figure of the lines of wasm/src they cover is printed after the
# library's (`bindings (wasm/src), not counted: ...`) and written as
# <out-dir>/bindings.json; it is reported, not judged.
#
# Cargo 1.100 keeps test executables under <profile>/build/<crate>/<hash>/
# out/, a layout that cargo-llvm-cov 0.8.5 does not read ("failed to collect
# object files"); cargo's JSON messages name each executable wherever it
# lies, so this script asks cargo instead of searching the folder.
#
# Usage:
#   scripts/ci/coverage.sh <out-dir>
#       measure; writes <out-dir>/summary.json, <out-dir>/percent.txt,
#       <out-dir>/tests.txt and <out-dir>/html/
#   scripts/ci/coverage.sh --judge <summary.json> [<threshold>]
#       judge a summary only (threshold default: MIN_LINE_PERCENT)
#   scripts/ci/coverage.sh --self-test
#
# Needs the llvm-tools component (rust-toolchain.toml lists it), jq and
# python3. A failing test does not stop the measurement: the test jobs judge
# the tests, this script the figure. It writes the tests' outcome to
# <out-dir>/tests.txt, `passed` or `failed` (any of the three runs), so that
# a caller that publishes the figure can refuse one measured on failing
# tests. This script never sets RUSTUP_TOOLCHAIN.

set -u

MIN_LINE_PERCENT=95.6

root=$(cd "$(dirname "$0")/../.." && pwd)

# judge <summary.json> <threshold>: print the figure; fail when it is
# missing or under the threshold.
judge() {
  local json=$1 threshold=$2 pct
  if ! pct=$(jq -er '.data[0].totals.lines.percent | numbers' "$json" 2> /dev/null); then
    echo "refused: $json holds no line total (.data[0].totals.lines.percent)"
    return 1
  fi
  if awk -v p="$pct" -v t="$threshold" 'BEGIN { exit !(p + 0 >= t + 0) }'; then
    printf 'OK: line coverage %.2f%%, threshold %s%%\n' "$pct" "$threshold"
  else
    printf 'refused: line coverage %.2f%% is under the threshold %s%%\n' "$pct" "$threshold"
    return 1
  fi
}

measure() {
  local out=$1 target sysroot host bin exes=() objects=() set flags exe
  mkdir -p "$out" || return 2
  out=$(cd "$out" && pwd)
  cd "$root" || return 2
  target="${CARGO_TARGET_DIR:-$root/target}/coverage"
  sysroot=$(rustc --print sysroot) || return 1
  host=$(rustc -vV | sed -n 's/^host: //p')
  bin="$sysroot/lib/rustlib/$host/bin"
  if [[ ! -x "$bin/llvm-profdata" || ! -x "$bin/llvm-cov" ]]; then
    echo "refused: llvm-profdata and llvm-cov are not in $bin (rustup component add llvm-tools)"
    return 1
  fi
  rm -rf -- "${out:?}/profraw" "${out:?}/html"
  mkdir -p "$out/profraw"
  echo passed > "$out/tests.txt"
  export RUSTFLAGS="-C instrument-coverage"
  export LLVM_PROFILE_FILE="$out/profraw/%p-%m.profraw"
  for set in default all; do
    flags=(--locked --target-dir "$target")
    [[ $set == all ]] && flags+=(--all-features)
    # The executables, from cargo's own account of what it built. A build
    # that fails stops the measurement: a figure from the other set would
    # read as the whole.
    if ! cargo test "${flags[@]}" --no-run --message-format=json > "$out/build-$set.json"; then
      echo "refused: the $set feature set does not build under coverage instrumentation"
      return 1
    fi
    local before=${#exes[@]}
    while IFS= read -r exe; do
      [[ -n "$exe" ]] && exes+=("$exe")
    done < <(jq -r 'select(.reason == "compiler-artifact" and .profile.test == true and .executable != null) | .executable' "$out/build-$set.json")
    if [[ ${#exes[@]} -eq $before ]]; then
      echo "refused: cargo named no test executable for the $set feature set"
      return 1
    fi
    if ! cargo test "${flags[@]}" --no-fail-fast; then
      echo failed > "$out/tests.txt"
      echo "note: tests failed under $set features; the figure is measured anyway"
    fi
  done
  unset RUSTFLAGS LLVM_PROFILE_FILE
  if ! compgen -G "$out/profraw/*.profraw" > /dev/null; then
    echo "refused: no profile data was written under $out/profraw"
    return 1
  fi
  "$bin/llvm-profdata" merge -sparse "$out"/profraw/*.profraw -o "$out/coverage.profdata" || return 1
  objects=("${exes[0]}")
  for exe in "${exes[@]:1}"; do
    objects+=(-object "$exe")
  done
  # Files of src/ only: dependencies, the standard library, tests, benches
  # and examples are left out; the test modules inside src/ are left out by
  # the reader of the lcov export.
  local ignore='^(/rustc/|.*/\.cargo/|.*/\.rustup/|'"$root"'/(tests|benches|examples|fuzz|target)/)'
  "$bin/llvm-cov" export -format=lcov -instr-profile="$out/coverage.profdata" \
    -ignore-filename-regex="$ignore" "${objects[@]}" > "$out/coverage.lcov" || return 1
  python3 -I -B "$root/scripts/lib/lcov_library.py" "$out/coverage.lcov" "$root" "$out/summary.json" | tee "$out/summary.txt"
  [[ ${PIPESTATUS[0]} -eq 0 ]] || return 1
  if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
    { echo "### Line coverage of the library"; echo; sed 's/^  /- /; /^library lines/s/^/- /' "$out/summary.txt"; } >> "$GITHUB_STEP_SUMMARY"
  fi
  "$bin/llvm-cov" show -format=html -output-dir="$out/html" -instr-profile="$out/coverage.profdata" \
    -ignore-filename-regex="$ignore" "${objects[@]}" > /dev/null || return 1
  bindings "$out" "$target" "$bin" "$ignore" || return 1
  rm -rf -- "${out:?}/profraw"
  rm -f -- "$out"/build-*.json
  jq -r '.data[0].totals.lines.percent' "$out/summary.json" > "$out/percent.txt"
  judge "$out/summary.json" "$MIN_LINE_PERCENT"
}

# bindings <out-dir> <target> <llvm bin> <ignore>: the native body tests of the
# bindings under instrumentation, and the figure of the lines of wasm/src
# they cover, printed and written to <out-dir>/bindings.json, not judged.
# The library's lines in the same profiles lie outside wasm/src and are not
# counted there. A build that fails, or no executable, refuses as above.
bindings() {
  local out=$1 target=$2 bin=$3 ignore=$4 exes=() objects=() exe
  rm -rf -- "${out:?}/profraw-wasm"
  mkdir -p "$out/profraw-wasm"
  export RUSTFLAGS="-C instrument-coverage"
  export LLVM_PROFILE_FILE="$out/profraw-wasm/%p-%m.profraw"
  if ! cargo test --locked -p scxml-wasm --target-dir "$target" --no-run --message-format=json > "$out/build-wasm.json"; then
    echo "refused: the bindings do not build under coverage instrumentation"
    return 1
  fi
  while IFS= read -r exe; do
    [[ -n "$exe" ]] && exes+=("$exe")
  done < <(jq -r 'select(.reason == "compiler-artifact" and .profile.test == true and .executable != null) | .executable' "$out/build-wasm.json")
  if [[ ${#exes[@]} -eq 0 ]]; then
    echo "refused: cargo named no test executable for the bindings"
    return 1
  fi
  if ! cargo test --locked -p scxml-wasm --target-dir "$target" --no-fail-fast; then
    echo failed > "$out/tests.txt"
    echo "note: the bindings' tests failed; their figure is measured anyway"
  fi
  unset RUSTFLAGS LLVM_PROFILE_FILE
  if ! compgen -G "$out/profraw-wasm/*.profraw" > /dev/null; then
    echo "refused: the bindings' tests wrote no profile data under $out/profraw-wasm"
    return 1
  fi
  "$bin/llvm-profdata" merge -sparse "$out"/profraw-wasm/*.profraw -o "$out/bindings.profdata" || return 1
  objects=("${exes[0]}")
  for exe in "${exes[@]:1}"; do
    objects+=(-object "$exe")
  done
  "$bin/llvm-cov" export -format=lcov -instr-profile="$out/bindings.profdata" \
    -ignore-filename-regex="${ignore%)}|$root/wasm/(tests|target)/)" "${objects[@]}" > "$out/bindings.lcov" || return 1
  python3 -I -B "$root/scripts/lib/lcov_library.py" "$out/bindings.lcov" "$root/wasm" "$out/bindings.json" \
    | sed 's|^|bindings (wasm/src), not counted: |' | tee "$out/bindings.txt"
  [[ ${PIPESTATUS[0]} -eq 0 ]] || return 1
  if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
    { echo; echo "### Line coverage of the bindings (not counted above)"; echo; sed 's/^/- /' "$out/bindings.txt"; } >> "$GITHUB_STEP_SUMMARY"
  fi
  rm -rf -- "${out:?}/profraw-wasm"
  rm -f -- "$out/build-wasm.json"
}

self_test() {
  local dir failures=0
  dir=$(mktemp -d "${TMPDIR:-/tmp}/coverage.XXXXXX") || return 2
  expect() {
    local want=$1 name=$2 body=$3 threshold=$4 out rc
    printf '%s\n' "$body" > "$dir/summary.json"
    out=$(bash "$0" --judge "$dir/summary.json" "$threshold" 2>&1)
    rc=$?
    if [[ "$want" == pass && $rc -ne 0 ]] || [[ "$want" == fail && $rc -eq 0 ]]; then
      echo "FAIL $name: expected $want, got exit $rc: $out"
      failures=$((failures + 1))
    else
      echo "ok   $name ($want): $out"
    fi
  }
  # lcov_case <want> <name> <fragment> <lib.rs text> <DA lines for lib.rs> [extra lcov text]: the reader of the lcov export.
  mkdir -p "$dir/repo/src"
  lcov_case() {
    local want=$1 name=$2 fragment=$3 out rc
    printf '%s\n' "$4" > "$dir/repo/src/lib.rs"
    printf 'SF:%s/repo/src/lib.rs\n%s\nend_of_record\n%s' "$dir" "$5" "${6:-}" > "$dir/in.lcov"
    out=$(python3 -I -B "$root/scripts/lib/lcov_library.py" "$dir/in.lcov" "$dir/repo" "$dir/out.json" 2>&1)
    rc=$?
    if [[ "$want" == pass && $rc -ne 0 ]] || [[ "$want" == fail && $rc -eq 0 ]]; then
      echo "FAIL $name: expected $want, got exit $rc: $out"
      failures=$((failures + 1))
    elif ! grep -qF -- "$fragment" <<< "$out"; then
      echo "FAIL $name: $want as expected, but the output lacks '$fragment': $out"
      failures=$((failures + 1))
    else
      echo "ok   $name ($want): $out"
    fi
  }
  # The figure of each directory directly under src/, beside the total.
  mkdir -p "$dir/dirs/src/resolve" "$dir/dirs/src/interpret" "$dir/dirs/src/codegen"
  printf 'pub fn a() {}\npub fn b() {}\n' > "$dir/dirs/src/resolve/mod.rs"
  printf 'pub fn a() {}\n' > "$dir/dirs/src/interpret/machine.rs"
  printf 'pub fn a() {}\n' > "$dir/dirs/src/codegen/mod.rs"
  printf 'pub fn a() {}\n' > "$dir/dirs/src/lib.rs"
  printf 'SF:%s\nDA:1,1\nDA:2,0\nend_of_record\nSF:%s\nDA:1,3\nend_of_record\nSF:%s\nDA:1,0\nend_of_record\nSF:%s\nDA:1,1\nend_of_record\n' \
    "$dir/dirs/src/resolve/mod.rs" "$dir/dirs/src/interpret/machine.rs" "$dir/dirs/src/codegen/mod.rs" "$dir/dirs/src/lib.rs" > "$dir/dirs.lcov"
  out=$(python3 -I -B "$root/scripts/lib/lcov_library.py" "$dir/dirs.lcov" "$dir/dirs" "$dir/dirs.json" 2>&1)
  if [[ $? -eq 0 ]] && grep -qF "src/resolve: 1 of 2 covered (50.00%)" <<< "$out" \
    && grep -qF "src/interpret: 1 of 1 covered (100.00%)" <<< "$out" && grep -qF "src/codegen: 0 of 1 covered (0.00%)" <<< "$out" \
    && grep -qF "src: 1 of 1 covered (100.00%)" <<< "$out" && grep -qF "3 of 5 covered (60.00%)" <<< "$out" \
    && [[ "$(jq -r '.data[0].directories["src/resolve"].count' "$dir/dirs.json")" == 2 ]]; then
    echo "ok   the summary names each directory's figure (pass): $(tr '\n' ' ' <<< "$out")"
  else
    echo "FAIL the summary names each directory's figure: $out"
    failures=$((failures + 1))
  fi
  # The bindings' figure: read with the bindings' crate as the root, the
  # lines of the library's src/ in the same profiles are not counted.
  mkdir -p "$dir/both/src" "$dir/both/wasm/src"
  printf 'pub fn a() {}\npub fn b() {}\n' > "$dir/both/src/lib.rs"
  printf 'pub fn a() {}\npub fn b() {}\n' > "$dir/both/wasm/src/lib.rs"
  printf 'SF:%s\nDA:1,1\nDA:2,1\nend_of_record\nSF:%s\nDA:1,1\nDA:2,0\nend_of_record\n' \
    "$dir/both/src/lib.rs" "$dir/both/wasm/src/lib.rs" > "$dir/both.lcov"
  out=$(python3 -I -B "$root/scripts/lib/lcov_library.py" "$dir/both.lcov" "$dir/both/wasm" "$dir/both.json" 2>&1)
  if [[ $? -eq 0 ]] && grep -qF "1 of 2 covered (50.00%)" <<< "$out" && ! grep -qF "2 of 2" <<< "$out" \
    && grep -qxF '  bindings "$out" "$target" "$bin" "$ignore" || return 1' "$0"; then
    echo "ok   the bindings' figure counts the lines of wasm/src alone, and the measurement prints it (pass): $(tr '\n' ' ' <<< "$out")"
  else
    echo "FAIL the bindings' figure: $out"
    failures=$((failures + 1))
  fi
  lcov_case pass "a unit-test module is left out of the figure" "1 of 1 covered (100.00%); 1 lines of test code" \
    $'pub fn f() {}\n#[cfg(test)]\nmod tests {\n    fn t() {}\n}' $'DA:1,1\nDA:4,7'
  lcov_case pass "an uncovered library line is not offset by covered test lines" "0 of 1 covered (0.00%)" \
    $'pub fn f() {}\n#[cfg(test)]\nmod tests {\n    fn t() {}\n}' $'DA:1,0\nDA:4,7'
  lcov_case pass "not(test) is library code" "2 of 2 covered" \
    $'#[cfg(not(test))]\npub fn g() {}\npub fn h() {}' $'DA:2,1\nDA:3,1'
  lcov_case pass "all(test, feature) is test code" "1 of 1 covered (100.00%); 1 lines of test code" \
    $'pub fn f() {}\n#[cfg(all(test, feature = "x"))]\nmod tests {\n    fn t() {}\n}' $'DA:1,1\nDA:4,0'
  lcov_case pass "any(test, feature) is library code in some build" "2 of 2 covered" \
    $'#[cfg(any(test, feature = "x"))]\nfn f() {}\nfn g() {}' $'DA:2,1\nDA:3,1'
  lcov_case pass "a test function and a test use are left out" "1 of 1 covered (100.00%); 2 lines of test code" \
    $'pub fn f() {}\n#[cfg(test)]\nuse std::fmt;\n#[cfg(test)]\nfn t() { let s = "}"; }' $'DA:1,1\nDA:3,1\nDA:5,1'
  lcov_case pass "a brace in a comment or a string does not end a test module" "1 of 1 covered (100.00%); 2 lines of test code" \
    $'pub fn f() {}\n#[cfg(test)]\nmod tests { // }\n    const S: &str = "}";\n}' $'DA:1,1\nDA:3,1\nDA:4,1'
  lcov_case pass "the attribute in a comment is not an attribute" "2 of 2 covered" \
    $'// #[cfg(test)]\npub fn f() {}\npub fn g() {}' $'DA:2,1\nDA:3,1'
  lcov_case fail "a file that is all test code leaves no library line" "no library line" \
    $'#![cfg(test)]\nfn t() {}' $'DA:2,1'
  lcov_case fail "a cfg predicate that does not close" "unclosed" \
    $'#[cfg(test\nfn t() {}' $'DA:2,1'
  lcov_case fail "a file outside src/ is no library line" "no library line" \
    $'pub fn f() {}' '' $'SF:/elsewhere/x.rs\nDA:1,1\nend_of_record\n'
  lcov_case fail "a record for a source file that is not on disk" "not on disk" \
    $'pub fn f() {}' $'DA:1,1' $'SF:'"$dir"$'/repo/src/gone.rs\nDA:1,1\nend_of_record\n'
  lcov_case fail "an lcov with no record at all" "no library line" $'pub fn f() {}' ''
  # The measurement with a shim for cargo: what it refuses before llvm is asked for anything.
  mkdir -p "$dir/shim"
  cat > "$dir/shim/cargo" << 'SHIM'
#!/bin/sh
case "$*" in
  *--no-run*)
    if [ "$SHIM_MODE" = build-all-fails ]; then
      case "$*" in *--all-features*) exit 101 ;; esac
    fi
    if [ "$SHIM_MODE" = no-executable ]; then
      echo '{"reason":"build-finished","success":true}'
    else
      echo '{"reason":"compiler-artifact","profile":{"test":true},"executable":"/bin/true"}'
    fi
    exit 0
    ;;
esac
if [ "$SHIM_MODE" = tests-fail ]; then exit 101; fi
exit 0
SHIM
  chmod +x "$dir/shim/cargo"
  measure_case() {
    local name=$1 mode=$2 fragment=$3 out rc
    out=$(PATH="$dir/shim:$PATH" SHIM_MODE="$mode" bash "$0" "$dir/measure" 2>&1)
    rc=$?
    if [[ $rc -eq 0 ]] || ! grep -qF -- "$fragment" <<< "$out"; then
      echo "FAIL $name: expected a refusal with '$fragment', got exit $rc: $out"
      failures=$((failures + 1))
    else
      echo "ok   $name (fail)"
    fi
  }
  measure_case "an all-features build that fails" build-all-fails "the all feature set does not build"
  measure_case "cargo naming no test executable" no-executable "named no test executable for the default"
  measure_case "tests that wrote no profile data" no-profile "no profile data was written"
  # tests_case <name> <shim mode> <want>: the outcome of the tests the
  # measurement writes to <out-dir>/tests.txt, whatever it refuses after.
  tests_case() {
    local name=$1 mode=$2 want=$3 got
    rm -f -- "$dir/measure/tests.txt"
    PATH="$dir/shim:$PATH" SHIM_MODE="$mode" bash "$0" "$dir/measure" > /dev/null 2>&1
    got=$(cat "$dir/measure/tests.txt" 2> /dev/null)
    if [[ "$got" == "$want" ]]; then
      echo "ok   $name ($want)"
    else
      echo "FAIL $name: tests.txt holds '$got', not '$want'"
      failures=$((failures + 1))
    fi
  }
  tests_case "tests that pass are written as passed" no-profile passed
  tests_case "a test that fails is written as failed" tests-fail failed
  local good='{"data":[{"totals":{"lines":{"count":200,"covered":150,"percent":75.0}}}]}'
  expect pass "the figure above the threshold" "$good" 74.0
  expect pass "the figure at the threshold" "$good" 75.0
  expect fail "the threshold above the figure" "$good" 75.01
  expect fail "no line total" '{"data":[{"totals":{"functions":{"percent":90.0}}}]}' 1
  expect fail "a line total that is not a number" '{"data":[{"totals":{"lines":{"percent":"75"}}}]}' 1
  expect fail "no data" '{"data":[]}' 1
  expect fail "not JSON" 'TOTAL 200 50 75.00%' 1
  rm -rf -- "$dir"
  echo "$failures failed"
  [[ $failures -eq 0 ]]
}

case "${1:-}" in
  --self-test) self_test; exit $? ;;
  --judge)
    [[ $# -ge 2 ]] || { echo "usage: $0 --judge <summary.json> [<threshold>]" >&2; exit 2; }
    judge "$2" "${3:-$MIN_LINE_PERCENT}"
    exit $?
    ;;
  "" | -*) echo "usage: $0 <out-dir> | --judge <summary.json> [<threshold>] | --self-test" >&2; exit 2 ;;
  *) measure "$1"; exit $? ;;
esac
