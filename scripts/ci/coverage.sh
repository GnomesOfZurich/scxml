#!/usr/bin/env bash
#
# Line coverage of the library, gated. The measurement has three parts:
# the library's tests with the default features, with all features, and the
# native body tests of the bindings in wasm/, each built with coverage
# instrumentation (`-C instrument-coverage`) in a target folder of its own
# and run. The builds also set `--cfg coverage`, under which each test that
# compiles generated code with rustc is ignored (`#[cfg_attr(coverage,
# ignore = ...)]`): the code it compiles is not instrumented, and the test
# jobs run it. The one exception is tests/w3c_conformance.rs, which stays
# in the measurement: it compiles every document in one rustc run, and the
# interpreter coverage it gives no other test does. Each part keeps its profile and its test executables, taken
# from cargo's JSON messages; the merge reads every part, llvm-profdata
# merges their profiles into one, and llvm-cov exports it as lcov and writes
# the HTML pages. The parts run one after the other in one call, or on
# runners of their own (--part) with one merge (--merge) after them, as CI
# runs them.
# The figure counts the library lines of src/ only: scripts/lib/lcov_library.py
# drops every item behind `#[cfg(test)]` (the unit-test modules written inside
# the files of src/), so the figure is the coverage of the code a release
# ships, and writes the summary as JSON, read with jq, with a figure for
# each directory directly under src/ beside the total (src/resolve,
# src/interpret, src/codegen, ...), printed and, in a GitHub run, written to
# the job summary; only the total is judged. The HTML pages show
# every instrumented line, test modules included. Fails when it is under
# MIN_LINE_PERCENT, and fails when a part does not build, when cargo names
# no test executable, when no profile data is written, when a part is
# missing, given twice or measured with another toolchain, on another tree or
# in another folder, or when no library line is found. The threshold is the
# figure measured when it was
# last set, less one point, rounded down to one decimal (96.70% of the library
# lines when it was set to 95.6). It is re-derived when the set of counted
# lines changes, as it did when the WebAssembly bindings left src/ for a
# crate of their own, and otherwise raised by a reviewed commit, never
# lowered to let a change through. The figure is the coverage of the scxml
# package by its own tests, which a user of the crate can run again: the
# native body tests of the workspace's other crate (the bindings in wasm/)
# do not count toward it. Those tests are the bindings part, and the figure
# of the lines of wasm/src they cover is printed after the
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
#       measure every part, merge and judge; writes <out-dir>/summary.json,
#       <out-dir>/percent.txt, <out-dir>/tests.txt and <out-dir>/html/
#   scripts/ci/coverage.sh --part <default|all|bindings> <part-dir>
#       measure one part into <part-dir>
#   scripts/ci/coverage.sh --merge <out-dir> <part-dir>...
#       merge the parts, each given once, and judge; writes as above
#   scripts/ci/coverage.sh --parts
#       print the names of the parts, one a line
#   scripts/ci/coverage.sh --judge <summary.json> [<threshold>]
#       judge a summary only (threshold default: MIN_LINE_PERCENT)
#   scripts/ci/coverage.sh --self-test
#
# Needs the llvm-tools component (rust-toolchain.toml lists it), jq and
# python3. A failing test does not stop the measurement: the test jobs judge
# the tests, this script the figure. It writes the tests' outcome to
# <out-dir>/tests.txt, `passed` or `failed` (in any of the parts), so that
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

# The parts of the measurement, in the order a whole run measures them.
PARTS=(default all bindings)

# llvm_bin: print the folder that holds the active toolchain's llvm-profdata
# and llvm-cov, or a refusal; fails without them.
llvm_bin() {
  local sysroot host bin
  sysroot=$(rustc --print sysroot) || return 1
  host=$(rustc -vV | sed -n 's/^host: //p')
  bin="$sysroot/lib/rustlib/$host/bin"
  if [[ ! -x "$bin/llvm-profdata" || ! -x "$bin/llvm-cov" ]]; then
    echo "refused: llvm-profdata and llvm-cov are not in $bin (rustup component add llvm-tools)"
    return 1
  fi
  printf '%s\n' "$bin"
}

# tree_id: the git tree of HEAD, or `none` outside a git checkout.
tree_id() {
  git -C "$root" rev-parse 'HEAD^{tree}' 2> /dev/null || echo none
}

# part <name> <part-dir>: one part of the measurement. The default and all
# parts run the library's tests with the default and with all features; the
# bindings part runs the native body tests of the bindings in wasm/. The
# tests are built with the instrumentation and the coverage cfg in a target
# folder of their own (${CARGO_TARGET_DIR:-target}/coverage) and run, and
# <part-dir> keeps what the merge reads: part.txt (the name), toolchain.txt
# (rustc -vV), tree.txt (tree_id), root.txt (the folder the sources were built in,
# which the profiles name), tests.txt, <name>.profdata (the part's profiles,
# merged by llvm-profdata), and objects/ with objects.txt: the test
# executables, which hold the coverage mapping llvm-cov reads, copied with
# their debug sections removed where llvm-objcopy can, and their names in the
# order cargo named them. A build that fails, no executable or no profile
# data refuses: a figure without the part would read as the whole.
part() {
  local name=$1 dir=$2 what bin target exe base exes=() flags=()
  case $name in
    default) what="default feature set" ;;
    all) what="all feature set"; flags=(--all-features) ;;
    bindings) what="bindings"; flags=(-p scxml-wasm) ;;
    *) echo "refused: '$name' is not a part of the measurement (${PARTS[*]})"; return 2 ;;
  esac
  mkdir -p "$dir" || return 2
  dir=$(cd "$dir" && pwd)
  cd "$root" || return 2
  bin=$(llvm_bin) || { echo "$bin"; return 1; }
  target="${CARGO_TARGET_DIR:-$root/target}/coverage"
  rm -rf -- "${dir:?}/profraw" "${dir:?}/objects"
  mkdir -p "$dir/profraw" "$dir/objects"
  printf '%s\n' "$name" > "$dir/part.txt"
  rustc -vV > "$dir/toolchain.txt" || return 1
  tree_id > "$dir/tree.txt"
  printf '%s\n' "$root" > "$dir/root.txt"
  echo passed > "$dir/tests.txt"
  export RUSTFLAGS="-C instrument-coverage --cfg coverage"
  export LLVM_PROFILE_FILE="$dir/profraw/%p-%m.profraw"
  # The executables, from cargo's own account of what it built.
  if ! cargo test --locked --target-dir "$target" ${flags[@]+"${flags[@]}"} --no-run --message-format=json > "$dir/build.json"; then
    if [[ $name == bindings ]]; then
      echo "refused: the bindings do not build under coverage instrumentation"
    else
      echo "refused: the $what does not build under coverage instrumentation"
    fi
    return 1
  fi
  while IFS= read -r exe; do
    [[ -n "$exe" ]] && exes+=("$exe")
  done < <(jq -r 'select(.reason == "compiler-artifact" and .profile.test == true and .executable != null) | .executable' "$dir/build.json")
  if [[ ${#exes[@]} -eq 0 ]]; then
    echo "refused: cargo named no test executable for the $what"
    return 1
  fi
  if ! cargo test --locked --target-dir "$target" ${flags[@]+"${flags[@]}"} --no-fail-fast; then
    echo failed > "$dir/tests.txt"
    echo "note: tests of the $what failed; the figure is measured anyway"
  fi
  unset RUSTFLAGS LLVM_PROFILE_FILE
  if ! compgen -G "$dir/profraw/*.profraw" > /dev/null; then
    echo "refused: the tests of the $what wrote no profile data under $dir/profraw"
    return 1
  fi
  "$bin/llvm-profdata" merge -sparse "$dir"/profraw/*.profraw -o "$dir/$name.profdata" || return 1
  : > "$dir/objects.txt"
  for exe in "${exes[@]}"; do
    base=$(basename "$exe")
    if ! "$bin/llvm-objcopy" --strip-debug "$exe" "$dir/objects/$base" 2> /dev/null; then
      cp -- "$exe" "$dir/objects/$base" || return 1
    fi
    printf '%s\n' "$base" >> "$dir/objects.txt"
  done
  rm -rf -- "${dir:?}/profraw"
  rm -f -- "$dir/build.json"
  echo "OK: the $name part of the coverage: ${#exes[@]} test executables, tests $(cat "$dir/tests.txt")"
}

# merge <out-dir> <part-dir>...: the report of the parts. Each of the three
# parts must be given once, measured with this merge's toolchain on this
# tree in this folder, and hold its profile and every executable it names;
# anything else refuses before llvm reads a profile. llvm-profdata merges the
# profiles of the default and all parts and llvm-cov exports them, with the
# executables of both, as the library's figure (lcov, the summary and the
# HTML pages), judged against MIN_LINE_PERCENT; the bindings part gives the
# bindings' figure, reported, not judged. Writes <out-dir>/tests.txt
# (failed when any part's tests failed) before llvm runs.
merge() {
  local out=$1 bin p name first toolchain tree failed=passed ignore
  local d_default="" d_all="" d_bindings="" objects=() profiles=() object
  shift
  mkdir -p "$out" || return 2
  out=$(cd "$out" && pwd)
  cd "$root" || return 2
  bin=$(llvm_bin) || { echo "$bin"; return 1; }
  toolchain=$(rustc -vV) || return 1
  tree=$(tree_id)
  for p in "$@"; do
    if [[ ! -f "$p/part.txt" ]]; then
      echo "refused: $p holds no part.txt, so it is not a part of the measurement"
      return 1
    fi
    p=$(cd "$p" && pwd)
    name=$(cat "$p/part.txt")
    case $name in
      default) first=$d_default; d_default=$p ;;
      all) first=$d_all; d_all=$p ;;
      bindings) first=$d_bindings; d_bindings=$p ;;
      *) echo "refused: $p holds the part '$name', which is not a part of the measurement (${PARTS[*]})"; return 1 ;;
    esac
    if [[ -n "$first" ]]; then
      echo "refused: the part '$name' is given twice ($first and $p)"
      return 1
    fi
    if [[ "$(cat "$p/toolchain.txt" 2> /dev/null)" != "$toolchain" ]]; then
      echo "refused: the part '$name' was measured with $(head -n 1 "$p/toolchain.txt" 2> /dev/null), and this merge runs $(head -n 1 <<< "$toolchain"): llvm reads the profiles of its own release"
      return 1
    fi
    if [[ "$(cat "$p/tree.txt" 2> /dev/null)" != "$tree" ]]; then
      echo "refused: the part '$name' was measured on the tree $(cat "$p/tree.txt" 2> /dev/null), and this checkout is $tree"
      return 1
    fi
    if [[ "$(cat "$p/root.txt" 2> /dev/null)" != "$root" ]]; then
      echo "refused: the part '$name' was built in $(cat "$p/root.txt" 2> /dev/null), and this checkout is $root: the profiles name the sources by their path"
      return 1
    fi
    if [[ ! -f "$p/$name.profdata" ]]; then
      echo "refused: the part '$name' holds no $name.profdata"
      return 1
    fi
    if [[ ! -s "$p/objects.txt" ]]; then
      echo "refused: the part '$name' names no test executable (objects.txt)"
      return 1
    fi
    while IFS= read -r object; do
      if [[ ! -f "$p/objects/$object" ]]; then
        echo "refused: the part '$name' names $object, which is not in $p/objects"
        return 1
      fi
    done < "$p/objects.txt"
    [[ "$(cat "$p/tests.txt" 2> /dev/null)" == passed ]] || failed=failed
  done
  for name in "${PARTS[@]}"; do
    p="d_$name"
    if [[ -z "${!p}" ]]; then
      echo "refused: the part '$name' is missing; a figure without it would read as the whole"
      return 1
    fi
  done
  echo "$failed" > "$out/tests.txt"
  rm -rf -- "${out:?}/html"
  for p in "$d_default" "$d_all"; do
    profiles+=("$p/$(cat "$p/part.txt").profdata")
    while IFS= read -r object; do
      if [[ ${#objects[@]} -eq 0 ]]; then objects=("$p/objects/$object"); else objects+=(-object "$p/objects/$object"); fi
    done < "$p/objects.txt"
  done
  "$bin/llvm-profdata" merge -sparse "${profiles[@]}" -o "$out/coverage.profdata" || return 1
  # Files of src/ only: dependencies, the standard library, tests, benches
  # and examples are left out; the test modules inside src/ are left out by
  # the reader of the lcov export.
  ignore='^(/rustc/|.*/\.cargo/|.*/\.rustup/|'"$root"'/(tests|benches|examples|fuzz|target)/)'
  "$bin/llvm-cov" export -format=lcov -instr-profile="$out/coverage.profdata" \
    -ignore-filename-regex="$ignore" "${objects[@]}" > "$out/coverage.lcov" || return 1
  python3 -I -B "$root/scripts/lib/lcov_library.py" "$out/coverage.lcov" "$root" "$out/summary.json" | tee "$out/summary.txt"
  [[ ${PIPESTATUS[0]} -eq 0 ]] || return 1
  if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
    { echo "### Line coverage of the library"; echo; sed 's/^  /- /; /^library lines/s/^/- /' "$out/summary.txt"; } >> "$GITHUB_STEP_SUMMARY"
  fi
  "$bin/llvm-cov" show -format=html -output-dir="$out/html" -instr-profile="$out/coverage.profdata" \
    -ignore-filename-regex="$ignore" "${objects[@]}" > /dev/null || return 1
  report_bindings "$out" "$d_bindings" "$bin" "$ignore" || return 1
  jq -r '.data[0].totals.lines.percent' "$out/summary.json" > "$out/percent.txt"
  judge "$out/summary.json" "$MIN_LINE_PERCENT"
}

# report_bindings <out-dir> <part-dir> <llvm bin> <ignore>: the figure of the
# lines of wasm/src the bindings part covers, printed and written to
# <out-dir>/bindings.json, not judged. The library's lines in the same
# profiles lie outside wasm/src and are not counted there.
report_bindings() {
  local out=$1 p=$2 bin=$3 ignore=$4 objects=() object
  while IFS= read -r object; do
    if [[ ${#objects[@]} -eq 0 ]]; then objects=("$p/objects/$object"); else objects+=(-object "$p/objects/$object"); fi
  done < "$p/objects.txt"
  "$bin/llvm-profdata" merge -sparse "$p/bindings.profdata" -o "$out/bindings.profdata" || return 1
  "$bin/llvm-cov" export -format=lcov -instr-profile="$out/bindings.profdata" \
    -ignore-filename-regex="${ignore%)}|$root/wasm/(tests|target)/)" "${objects[@]}" > "$out/bindings.lcov" || return 1
  python3 -I -B "$root/scripts/lib/lcov_library.py" "$out/bindings.lcov" "$root/wasm" "$out/bindings.json" \
    | sed 's|^|bindings (wasm/src), not counted: |' | tee "$out/bindings.txt"
  [[ ${PIPESTATUS[0]} -eq 0 ]] || return 1
  if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
    { echo; echo "### Line coverage of the bindings (not counted above)"; echo; sed 's/^/- /' "$out/bindings.txt"; } >> "$GITHUB_STEP_SUMMARY"
  fi
}

# measure <out-dir>: the three parts one after the other, under
# <out-dir>/parts, then their merge into <out-dir>; the parts are removed
# once merged.
measure() {
  local out=$1 name rc
  mkdir -p "$out" || return 2
  out=$(cd "$out" && pwd)
  rm -rf -- "${out:?}/parts"
  for name in "${PARTS[@]}"; do
    part "$name" "$out/parts/$name" || return 1
  done
  merge "$out" "$out/parts/default" "$out/parts/all" "$out/parts/bindings"
  rc=$?
  rm -rf -- "${out:?}/parts"
  return $rc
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
    && grep -qxF '  report_bindings "$out" "$d_bindings" "$bin" "$ignore" || return 1' "$0"; then
    echo "ok   the bindings' figure counts the lines of wasm/src alone, and the merge prints it (pass): $(tr '\n' ' ' <<< "$out")"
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
  # The parts with a shim for cargo: what each refuses before llvm is asked for anything.
  mkdir -p "$dir/shim"
  cat > "$dir/shim/cargo" << 'SHIM'
#!/bin/sh
if [ -n "${SHIM_FLAGS:-}" ]; then printf '%s\n' "${RUSTFLAGS:-}" >> "$SHIM_FLAGS"; fi
case "$*" in
  *--no-run*)
    if [ "$SHIM_MODE" = build-fails ]; then exit 101; fi
    if [ "$SHIM_MODE" = no-executable ]; then
      echo '{"reason":"build-finished","success":true}'
    else
      echo '{"reason":"compiler-artifact","profile":{"test":true},"executable":"/bin/true"}'
    fi
    exit 0
    ;;
esac
if [ -n "${SHIM_ARGS:-}" ]; then printf '%s\n' "$*" >> "$SHIM_ARGS"; fi
if [ "$SHIM_MODE" = tests-fail ]; then exit 101; fi
exit 0
SHIM
  chmod +x "$dir/shim/cargo"
  # refusal <name> <fragment> <command...>: the command refuses, naming the fragment.
  refusal() {
    local name=$1 fragment=$2 out rc
    shift 2
    out=$("$@" 2>&1)
    rc=$?
    if [[ $rc -eq 0 ]] || ! grep -qF -- "$fragment" <<< "$out"; then
      echo "FAIL $name: expected a refusal with '$fragment', got exit $rc: $out"
      failures=$((failures + 1))
    else
      echo "ok   $name (fail)"
    fi
  }
  shimmed() { PATH="$dir/shim:$PATH" SHIM_MODE="$1" bash "$0" "${@:2}"; }
  refusal "an all-features build that fails" "the all feature set does not build" shimmed build-fails --part all "$dir/part"
  refusal "a bindings build that fails" "the bindings do not build" shimmed build-fails --part bindings "$dir/part"
  refusal "cargo naming no test executable" "named no test executable for the default feature set" shimmed no-executable --part default "$dir/part"
  refusal "tests that wrote no profile data" "the tests of the default feature set wrote no profile data" shimmed no-profile --part default "$dir/part"
  refusal "a part the measurement does not know" "not a part of the measurement" shimmed no-profile --part docs "$dir/part"
  refusal "the whole measurement stops at the first part that refuses" "the tests of the default feature set wrote no profile data" shimmed no-profile "$dir/measure"
  # Each part runs the tests of its own feature set, with the instrumentation
  # and with the coverage cfg, which leaves out the tests that compile code.
  local part args
  for part in default all bindings; do
    rm -f -- "$dir/flags.txt" "$dir/args.txt"
    PATH="$dir/shim:$PATH" SHIM_MODE=no-profile SHIM_FLAGS="$dir/flags.txt" SHIM_ARGS="$dir/args.txt" bash "$0" --part "$part" "$dir/part" > /dev/null 2>&1
    case $part in
      default) args="test --locked --target-dir ${CARGO_TARGET_DIR:-$root/target}/coverage --no-fail-fast" ;;
      all) args="test --locked --target-dir ${CARGO_TARGET_DIR:-$root/target}/coverage --all-features --no-fail-fast" ;;
      bindings) args="test --locked --target-dir ${CARGO_TARGET_DIR:-$root/target}/coverage -p scxml-wasm --no-fail-fast" ;;
    esac
    if [[ -s "$dir/flags.txt" ]] && ! grep -qvxF -- "-C instrument-coverage --cfg coverage" "$dir/flags.txt" \
      && [[ "$(cat "$dir/args.txt" 2> /dev/null)" == "$args" ]]; then
      echo "ok   the $part part runs cargo $args, built with -C instrument-coverage --cfg coverage (pass)"
    else
      echo "FAIL the $part part: flags $(tr '\n' '|' < "$dir/flags.txt" 2> /dev/null), tests run as '$(cat "$dir/args.txt" 2> /dev/null)', not '$args'"
      failures=$((failures + 1))
    fi
  done
  # tests_case <name> <shim mode> <want>: the outcome of the tests a part
  # writes to <part-dir>/tests.txt, whatever it refuses after.
  tests_case() {
    local name=$1 mode=$2 want=$3 got
    rm -f -- "$dir/part/tests.txt"
    shimmed "$mode" --part default "$dir/part" > /dev/null 2>&1
    got=$(cat "$dir/part/tests.txt" 2> /dev/null)
    if [[ "$got" == "$want" ]]; then
      echo "ok   $name ($want)"
    else
      echo "FAIL $name: tests.txt holds '$got', not '$want'"
      failures=$((failures + 1))
    fi
  }
  tests_case "tests that pass are written as passed" no-profile passed
  tests_case "a test that fails is written as failed" tests-fail failed
  # The merge, on parts written by hand: what it refuses before llvm is asked
  # for anything. fake_part <dir> <name> writes a part as --part leaves it.
  fake_part() {
    mkdir -p "$1/objects"
    printf '%s\n' "$2" > "$1/part.txt"
    rustc -vV > "$1/toolchain.txt"
    tree_id > "$1/tree.txt"
    printf '%s\n' "$root" > "$1/root.txt"
    echo passed > "$1/tests.txt"
    printf 'not a profile\n' > "$1/$2.profdata"
    printf 'not an executable\n' > "$1/objects/$2-0123"
    printf '%s\n' "$2-0123" > "$1/objects.txt"
  }
  fakes() {
    local p
    [[ -d "$dir/parts" ]] && rm -rf -- "${dir:?}/parts"
    for p in default all bindings; do fake_part "$dir/parts/$p" "$p"; done
  }
  merged() { bash "$0" --merge "$dir/merged" "$@"; }
  fakes; refusal "a part left out" "the part 'bindings' is missing" merged "$dir/parts/default" "$dir/parts/all"
  fakes; refusal "a part given twice" "the part 'all' is given twice" merged "$dir/parts/default" "$dir/parts/all" "$dir/parts/all" "$dir/parts/bindings"
  fakes; refusal "a folder that holds no part" "holds no part.txt" merged "$dir/parts/default" "$dir/parts/all" "$dir/parts/bindings" "$dir/shim"
  fakes; printf 'docs\n' > "$dir/parts/all/part.txt"
  refusal "a part the merge does not know" "the part 'docs', which is not a part of the measurement" merged "$dir/parts/default" "$dir/parts/all" "$dir/parts/bindings"
  fakes; printf 'rustc 0.0.1 (elsewhere)\n' > "$dir/parts/all/toolchain.txt"
  refusal "a part measured on another toolchain" "the part 'all' was measured with rustc 0.0.1 (elsewhere)" merged "$dir/parts/default" "$dir/parts/all" "$dir/parts/bindings"
  fakes; printf 'another tree\n' > "$dir/parts/default/tree.txt"
  refusal "a part measured on another tree" "the part 'default' was measured on the tree another tree" merged "$dir/parts/default" "$dir/parts/all" "$dir/parts/bindings"
  fakes; printf '/elsewhere\n' > "$dir/parts/bindings/root.txt"
  refusal "a part built in another folder" "the part 'bindings' was built in /elsewhere" merged "$dir/parts/default" "$dir/parts/all" "$dir/parts/bindings"
  fakes; rm -f -- "$dir/parts/all/all.profdata"
  refusal "a part without its profile" "the part 'all' holds no all.profdata" merged "$dir/parts/default" "$dir/parts/all" "$dir/parts/bindings"
  fakes; : > "$dir/parts/default/objects.txt"
  refusal "a part that names no executable" "the part 'default' names no test executable" merged "$dir/parts/default" "$dir/parts/all" "$dir/parts/bindings"
  fakes; rm -f -- "$dir/parts/default/objects/default-0123"
  refusal "a part whose executable is gone" "the part 'default' names default-0123, which is not in" merged "$dir/parts/default" "$dir/parts/all" "$dir/parts/bindings"
  # The merged outcome of the tests is failed when any part's is, written
  # before llvm reads the profiles (which the fake ones are not).
  local got
  for part in default all bindings; do
    fakes; echo failed > "$dir/parts/$part/tests.txt"
    rm -f -- "$dir/merged/tests.txt"
    merged "$dir/parts/default" "$dir/parts/all" "$dir/parts/bindings" > /dev/null 2>&1
    got=$(cat "$dir/merged/tests.txt" 2> /dev/null)
    if [[ "$got" == failed ]]; then
      echo "ok   a test that failed in the $part part is written as failed by the merge (failed)"
    else
      echo "FAIL a test that failed in the $part part: the merge's tests.txt holds '$got', not 'failed'"
      failures=$((failures + 1))
    fi
  done
  fakes
  if [[ "$(bash "$0" --parts | tr '\n' ' ')" == "default all bindings " ]]; then
    echo "ok   --parts names the three parts (pass)"
  else
    echo "FAIL --parts: $(bash "$0" --parts 2>&1 | tr '\n' ' ')"
    failures=$((failures + 1))
  fi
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

usage="usage: $0 <out-dir> | --part <name> <part-dir> | --merge <out-dir> <part-dir>... | --parts | --judge <summary.json> [<threshold>] | --self-test"
case "${1:-}" in
  --self-test) self_test; exit $? ;;
  --parts) printf '%s\n' "${PARTS[@]}"; exit 0 ;;
  --part)
    [[ $# -eq 3 ]] || { echo "$usage" >&2; exit 2; }
    part "$2" "$3"
    exit $?
    ;;
  --merge)
    [[ $# -ge 3 ]] || { echo "$usage" >&2; exit 2; }
    merge "${@:2}"
    exit $?
    ;;
  --judge)
    [[ $# -ge 2 ]] || { echo "usage: $0 --judge <summary.json> [<threshold>]" >&2; exit 2; }
    judge "$2" "${3:-$MIN_LINE_PERCENT}"
    exit $?
    ;;
  "" | -*) echo "$usage" >&2; exit 2 ;;
  *) measure "$1"; exit $? ;;
esac
