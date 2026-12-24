#!/usr/bin/env bash
#
# No test claims a W3C conformance test it does not check. The tests under
# tests/ test the supported subset of the standard and say what they check
# in their own words; a W3C test number on one would claim the assertion of
# that conformance test. Fails on a number claim in any text file under tests/
# or src/, under wasm/src/ or wasm/tests/ (the bindings), or under lsp/src/
# or lsp/tests/ (the language server), not only .rs
# files, in any letter case:
#   - "Test <n>:" (any number of digits), and "test" followed by a three-digit
#     number after spaces, underscores, hyphens or `#` ("test 144", "test_144",
#     "TEST#144", "w3c test 144");
#   - w3c followed at once by a number, in an identifier or in prose
#     (w3c_144, W3C144).
# A number inside a longer one (test 1000), a section number (3.13) and a
# count of cases ("test 12 cases") pass.
#
# Two paths are admitted, because they run the W3C tests by number: the
# conformance test file tests/w3c_conformance.rs and the folder tests/w3c/
# (the vendored documents and the table of verdicts). Nothing else is: not a
# file beside them, not another folder named w3c, not a test name.
#
# Usage:
#   scripts/ci/check-test-labels.sh [--root <dir>]
#   scripts/ci/check-test-labels.sh --self-test

set -u

root=$(cd "$(dirname "$0")/../.." && pwd)
PATTERN='test[ _#-]*[0-9]{3}([^0-9A-Za-z]|$)|test[ ]+[0-9]+:|w3c_?[0-9]+'

check() {
  local hits count
  if [[ ! -d "$root/tests" ]]; then
    echo "no tests/ folder under $root"
    return 1
  fi
  hits=$(grep -rniIE "$PATTERN" "$root/tests" "$root/src" "$root/wasm/src" "$root/wasm/tests" \
    "$root/lsp/src" "$root/lsp/tests" 2> /dev/null \
    | awk -v table="$root/tests/w3c/" -v file="$root/tests/w3c_conformance.rs:" \
      'index($0, table) != 1 && index($0, file) != 1' || true)
  if [[ -n "$hits" ]]; then
    count=$(printf '%s\n' "$hits" | wc -l | tr -d ' ')
    echo "W3C test numbers under tests/, src/, wasm/ or lsp/ ($count labels):"
    printf '%s\n' "$hits" | sed "s|^$root/||"
    return 1
  fi
  echo "OK: no W3C test number under tests/, src/, wasm/src/, wasm/tests/, lsp/src/ or lsp/tests/"
}

self_test() {
  local dir failures=0
  dir=$(mktemp -d "${TMPDIR:-/tmp}/check-test-labels.XXXXXX") || return 2
  # expect <want> <name> <file under the root> <body>
  expect() {
    local want=$1 name=$2 file=$3 body=$4 out rc
    find "$dir" -mindepth 1 -delete
    mkdir -p "$dir/tests/sub" "$dir/src"
    mkdir -p "$(dirname "$dir/$file")"
    printf '%s\n' "$body" > "$dir/$file"
    out=$(bash "$0" --root "$dir" 2>&1)
    rc=$?
    if [[ "$want" == pass && $rc -ne 0 ]] || [[ "$want" == fail && $rc -eq 0 ]]; then
      echo "FAIL $name: expected $want, got exit $rc: $out"
      failures=$((failures + 1))
    elif [[ "$want" == fail ]] && ! grep -qF -- "$file" <<< "$out"; then
      echo "FAIL $name: refused, but the output does not name $file: $out"
      failures=$((failures + 1))
    else
      echo "ok   $name ($want)"
    fi
  }
  expect fail "a label in a doc comment" tests/sub/t.rs '/// Test 144: A state with no children is treated as atomic.'
  expect fail "a test named after a number" tests/sub/t.rs $'#[test]\nfn w3c_144_atomic_state() {}'
  expect fail "a test named w3c with a number after a plain word" tests/sub/t.rs 'fn check_w3c_144() {}'
  expect fail "the label in lower case" tests/sub/t.rs '// test 144 says the state is atomic'
  expect fail "the label with an underscore" tests/sub/t.rs 'fn test_144_atomic() {}'
  expect fail "the label with a hash" tests/sub/t.rs '// TEST#144'
  expect fail "the label with W3C before it" tests/sub/t.rs '// W3C test 576'
  expect fail "a one-digit label with a colon" tests/sub/t.rs '/// Test 5: the initial state is entered.'
  expect fail "the label in a markdown file under tests/" tests/sub/notes.md 'Test 144: atomic state'
  expect fail "the label in a json file under tests/" tests/sub/case.json '{"name": "w3c_144"}'
  expect fail "the label in a scxml file under tests/" tests/sub/case.scxml '<!-- test 144 -->'
  expect fail "the label in a source file under src/" src/lib.rs '//! Covers test 144 of the conformance suite.'
  expect fail "the label in a test of the bindings" wasm/tests/exports.rs '// W3C test 576 through the exports'
  expect fail "the label in the source of the bindings" wasm/src/lib.rs '/// Checks test_144 in the browser.'
  expect fail "the label in a test of the language server" lsp/tests/stdio.rs '// W3C test 576 in the editor'
  expect pass "a test named after what it checks" tests/sub/t.rs $'/// A state with no children is atomic.\n#[test]\nfn state_without_children_is_atomic() {}'
  expect pass "a number without the label form" tests/sub/t.rs '// see section 3.13 of the standard'
  expect pass "a count of cases" tests/sub/t.rs '// test 12 cases per run'
  expect pass "a longer number" tests/sub/t.rs '// test 1000 charts'
  expect pass "the name of the suite" tests/sub/t.rs '// the W3C conformance suite'
  expect pass "a number in the conformance table passes" tests/w3c/table.txt 'test144 pass the state with no children is atomic'
  expect pass "a number in a vendored document passes" tests/w3c/test144.txml '<!-- test 144 -->'
  expect pass "a number in the conformance test file passes" tests/w3c_conformance.rs '// W3C test 144 runs through both engines'
  expect fail "a number in another test file fails" tests/codegen.rs '// W3C test 144'
  expect fail "a file beside the conformance test file fails" tests/w3c_conformance.rs.orig '// W3C test 144'
  expect fail "a folder named w3c below tests fails" tests/sub/w3c/table.txt 'test 144 pass'
  expect fail "a folder whose name starts with w3c fails" tests/w3cx/table.txt 'test 144 pass'
  expect fail "a w3c folder under src fails" src/w3c/table.txt 'test 144 pass'
  find "$dir" -mindepth 1 -delete
  mkdir -p "$dir/src"
  if bash "$0" --root "$dir" > /dev/null 2>&1; then
    echo "FAIL a root without tests/ passed"
    failures=$((failures + 1))
  else
    echo "ok   a root without tests/ (fail)"
  fi
  find "$dir" -mindepth 1 -delete
  rmdir "$dir"
  echo "$failures failed"
  [[ $failures -eq 0 ]]
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --root) root=$2; shift 2 ;;
    --self-test) self_test; exit $? ;;
    *) echo "unknown argument: $1" >&2; exit 2 ;;
  esac
done

check
