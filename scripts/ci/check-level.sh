#!/usr/bin/env bash
#
# release/next must hold every commit of main. A release is a squashed
# commit on main made from release/next; after it, the release workflow's
# level job moves release/next to main (when nothing landed meanwhile) or
# merges main into it. Until that happens the next release pull request
# would undo or conflict with the last one, so a pull request into
# release/next fails this check while main holds a commit release/next lacks.
#
# Usage:
#   scripts/ci/check-level.sh [--main <ref>] [--next <ref>]
#       (defaults: origin/main and origin/release/next)
#   scripts/ci/check-level.sh --self-test <empty or new folder>
#
# Fails naming every commit of main that release/next lacks.

set -u

main_ref=origin/main
next_ref=origin/release/next
self="$(cd "$(dirname "$0")" && pwd)/$(basename "$0")"

check() {
  local missing
  if ! git rev-parse --verify --quiet "$main_ref^{commit}" > /dev/null; then
    echo "refused: $main_ref names no commit"
    return 1
  fi
  if ! git rev-parse --verify --quiet "$next_ref^{commit}" > /dev/null; then
    echo "refused: $next_ref names no commit"
    return 1
  fi
  missing=$(git rev-list --oneline "$next_ref..$main_ref")
  if [[ -n "$missing" ]]; then
    echo "refused: $next_ref lacks these commits of $main_ref; level it (see the release workflow's level job):"
    printf '%s\n' "$missing"
    return 1
  fi
  echo "OK: $next_ref holds every commit of $main_ref"
}

self_test() {
  local dir=$1 failures=0 out rc
  if [[ -e "$dir" && -n "$(ls -A "$dir" 2> /dev/null)" ]]; then
    echo "refused: $dir is not empty"
    return 2
  fi
  mkdir -p "$dir" || return 2
  g() { git -C "$1" -c user.name=test -c user.email=test@example.invalid -c commit.gpgsign=false "${@:2}"; }
  commit() { echo "$2" >> "$1/file"; g "$1" add file && g "$1" commit -q -m "$2"; }

  # A: release/next holds main and one more commit.
  git init -q -b main "$dir/level" || return 2
  commit "$dir/level" "first"
  commit "$dir/level" "second"
  g "$dir/level" branch release/next
  g "$dir/level" checkout -q release/next
  commit "$dir/level" "third, on release/next only"
  out=$(cd "$dir/level" && bash "$self" --main main --next release/next 2>&1)
  rc=$?
  if [[ $rc -ne 0 ]]; then
    echo "FAIL a release/next that holds main: exit $rc: $out"
    failures=$((failures + 1))
  else
    echo "ok   a release/next that holds main passes"
  fi

  # B: main has a squashed release commit release/next lacks.
  git init -q -b main "$dir/behind" || return 2
  commit "$dir/behind" "first"
  g "$dir/behind" branch release/next
  commit "$dir/behind" "release 9.9.9, squashed"
  out=$(cd "$dir/behind" && bash "$self" --main main --next release/next 2>&1)
  rc=$?
  if [[ $rc -eq 0 ]] || [[ "$out" != *"release 9.9.9, squashed"* ]]; then
    echo "FAIL a release/next that lacks a commit of main: exit $rc: $out"
    failures=$((failures + 1))
  else
    echo "ok   a release/next that lacks a commit of main fails, naming it"
  fi

  echo "$failures failed"
  [[ $failures -eq 0 ]]
}

case "${1:-}" in
  --self-test)
    [[ $# -eq 2 ]] || { echo "usage: $0 --self-test <folder>" >&2; exit 2; }
    self_test "$2"
    exit $?
    ;;
esac

while [[ $# -gt 0 ]]; do
  case "$1" in
    --main) main_ref=$2; shift 2 ;;
    --next) next_ref=$2; shift 2 ;;
    *) echo "unknown argument: $1" >&2; exit 2 ;;
  esac
done

check
