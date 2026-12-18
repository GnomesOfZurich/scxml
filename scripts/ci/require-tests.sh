#!/usr/bin/env bash
#
# Every test the list names ran and passed. A test that is renamed, filtered
# out, ignored or no longer built does not fail cargo: it is simply not run.
# This check reads the logs that scripts/gates/matrix.sh keeps, one per step
# (<results-file without extension>-logs/<step>.log), and fails unless each
# test of the list appears in its step's log as "test <name> ... ok", with
# the name exactly as libtest prints it (a unit test with its module path),
# and nowhere in that log as "test <name> ... FAILED". A step whose log is
# missing fails each of its tests.
#
# A step that the matrix runs in parts (test-all-features as
# test-all-features.proptest, .generated and .rest, as CI does) has as its
# log the logs of all its parts together, <step>.<part>.log: CI gathers the
# logs of every part of the ubuntu tests into one folder. A folder that holds
# the log of the whole step and the log of a part of it fails each of the
# step's tests, since the step then ran twice.
#
# The list (scripts/ci/required-tests.txt) holds one test per line: the
# matrix step, a space, the test's name. Blank lines and lines that start
# with # are skipped. A list that names no test fails, and so does a line
# with no name or a name that is not a test name.
#
# Usage:
#   scripts/ci/require-tests.sh --logs <dir> --list <file>
#   scripts/ci/require-tests.sh --self-test

set -u

logs=""
list=""

check() {
  local step name rest missing=0 count=0 lineno=0 log part parts
  if [[ -z "$logs" || -z "$list" ]]; then
    echo "usage: $0 --logs <dir> --list <file>" >&2
    return 2
  fi
  if [[ ! -f "$list" ]]; then
    echo "refused: the list $list does not exist"
    return 1
  fi
  while IFS= read -r line || [[ -n "$line" ]]; do
    lineno=$((lineno + 1))
    [[ -z "${line//[[:space:]]/}" || "$line" == \#* ]] && continue
    read -r step name rest <<< "$line"
    if [[ -z "${name:-}" || -n "${rest:-}" || ! "$name" =~ ^[A-Za-z_][A-Za-z0-9_]*(::[A-Za-z_][A-Za-z0-9_]*)*$ || ! "$step" =~ ^[a-z0-9-]+$ ]]; then
      echo "refused: line $lineno of $list is not '<step> <test name>': $line"
      missing=$((missing + 1))
      continue
    fi
    count=$((count + 1))
    log="$logs/$step.log"
    parts=()
    for part in "$logs/$step".*.log; do
      [[ -f "$part" ]] && parts+=("$part")
    done
    if [[ -f "$log" && ${#parts[@]} -gt 0 ]]; then
      echo "refused: $name: the step $step has a log of its own and of its parts (${parts[*]}): it ran twice"
      missing=$((missing + 1))
      continue
    fi
    [[ -f "$log" ]] && parts=("$log")
    if [[ ${#parts[@]} -eq 0 ]]; then
      echo "missing: $name: the step $step has no log ($log, or $logs/$step.<part>.log)"
      missing=$((missing + 1))
    elif grep -qxF -- "test $name ... FAILED" "${parts[@]}"; then
      echo "failed: $name failed in $step"
      missing=$((missing + 1))
    elif ! grep -qxF -- "test $name ... ok" "${parts[@]}"; then
      echo "missing: $name did not run and pass in $step"
      missing=$((missing + 1))
    fi
  done < "$list"
  if [[ $count -eq 0 ]]; then
    echo "refused: $list names no test"
    return 1
  fi
  if [[ $missing -gt 0 ]]; then
    echo "refused: $missing of the $count required tests did not run and pass"
    return 1
  fi
  echo "OK: every one of the $count required tests ran and passed"
}

self_test() {
  local dir failures=0 n=0
  dir=$(mktemp -d "${TMPDIR:-/tmp}/require-tests.XXXXXX") || return 2
  # case_ <pass|fail> <name> <fragment> <list text> <log of the step
  # test-all-features, or - for none> [<log file name> <its text>]...
  case_() {
    local want=$1 name=$2 fragment=$3 out rc
    n=$((n + 1))
    find "$dir" -mindepth 1 -delete
    mkdir -p "$dir/logs"
    printf '%s\n' "$4" > "$dir/list.txt"
    [[ "$5" == - ]] || printf '%s\n' "$5" > "$dir/logs/test-all-features.log"
    shift 5
    while [[ $# -ge 2 ]]; do
      printf '%s\n' "$2" > "$dir/logs/$1"
      shift 2
    done
    out=$(bash "$0" --logs "$dir/logs" --list "$dir/list.txt" 2>&1)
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
  local ran=$'running 3 tests\ntest a_chart_reads_back ... ok\ntest resolve::check::tests::the_full_tier_is_linear ... ok\ntest a_chart_is_refused ... ok\n\ntest result: ok. 3 passed; 0 failed'
  case_ pass "every named test ran and passed" "OK: every one of the 3 required tests" \
    $'# required\n\ntest-all-features a_chart_reads_back\ntest-all-features resolve::check::tests::the_full_tier_is_linear\ntest-all-features a_chart_is_refused' "$ran"
  case_ fail "a test that did not run fails" "missing: a_chart_is_written did not run and pass in test-all-features" \
    $'test-all-features a_chart_reads_back\ntest-all-features a_chart_is_written' "$ran"
  case_ fail "a test that failed fails" "failed: a_chart_is_refused failed in test-all-features" \
    $'test-all-features a_chart_is_refused' $'test a_chart_is_refused ... FAILED\ntest a_chart_is_refused ... ok'
  case_ fail "a name that matches nothing fails" "missing: a_chart did not run and pass" \
    $'test-all-features a_chart' "$ran"
  case_ fail "a unit test named without its module path fails" "missing: the_full_tier_is_linear did not run and pass" \
    $'test-all-features the_full_tier_is_linear' "$ran"
  case_ fail "an ignored test fails" "missing: a_slow_case did not run and pass" \
    $'test-all-features a_slow_case' $'test a_slow_case ... ignored'
  case_ fail "a step with no log fails" "the step test-xml has no log" \
    $'test-xml a_chart_reads_back' "$ran"
  case_ fail "a list that names no test fails" "names no test" $'# nothing\n' "$ran"
  case_ fail "a line with no test name fails" "is not '<step> <test name>'" $'test-all-features' "$ran"
  case_ fail "a line with a pattern for a name fails" "is not '<step> <test name>'" $'test-all-features a_chart.*' "$ran"
  local one=$'test a_chart_reads_back ... ok' two=$'test a_chart_is_refused ... ok'
  case_ pass "the tests of a step run in parts are found in the logs of its parts" "OK: every one of the 2 required tests" \
    $'test-all-features a_chart_reads_back\ntest-all-features a_chart_is_refused' - \
    test-all-features.proptest.log "$one" test-all-features.rest.log "$two"
  case_ fail "a test that failed in one part fails" "failed: a_chart_is_refused failed in test-all-features" \
    $'test-all-features a_chart_is_refused' - \
    test-all-features.proptest.log $'test a_chart_is_refused ... FAILED' test-all-features.rest.log "$two"
  case_ fail "a test in no part fails" "missing: a_chart_is_written did not run and pass in test-all-features" \
    $'test-all-features a_chart_is_written' - \
    test-all-features.proptest.log "$one" test-all-features.rest.log "$two"
  case_ fail "a step with a log of its own and of a part fails" "has a log of its own and of its parts" \
    $'test-all-features a_chart_reads_back' "$ran" test-all-features.rest.log "$one"
  case_ fail "the log of another step whose name it starts with is not a part" "the step test-all-features has no log" \
    $'test-all-features a_chart_reads_back' - test-all-features-rest.log "$one" test-all-featuresx.rest.log "$one"
  find "$dir" -mindepth 1 -delete
  rmdir "$dir"
  echo "$n cases, $failures failed"
  [[ $failures -eq 0 ]]
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --logs) logs=$2; shift 2 ;;
    --list) list=$2; shift 2 ;;
    --self-test) self_test; exit $? ;;
    *) echo "unknown argument: $1" >&2; exit 2 ;;
  esac
done

check
