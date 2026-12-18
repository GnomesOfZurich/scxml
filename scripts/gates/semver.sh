#!/usr/bin/env bash
#
# Semver gate: cargo semver-checks against the last release tag.
#
# The check runs as a minor release (--release-type minor): before 1.0 the
# minor release is the breaking one, so every lint runs and every break
# against the baseline is listed. Without the flag the tool infers a major
# release from a version that already breaks, and then checks nothing. The
# list is what the migration page and the changelog must cover
# (scripts/ci/check-breaks.sh matches the two).
#
# Usage:
#   scripts/gates/semver.sh [baseline-tag]
#   scripts/gates/semver.sh --self-test
#
# The baseline is the argument, else the most recent tag v<version> reachable
# from HEAD. The crate checked is the library, scxml (-p scxml), the one
# crate of the workspace that is published; the bindings in wasm/ are not. Exits 0 when no break is found, non-zero on a break or an error,
# and 77, with the reason, when the check cannot run here: cargo-semver-checks
# is not installed, the baseline tag is missing, or the baseline cannot be
# built (for example offline, with a dependency missing from the local cache).
# A caller records status 77 as skipped. Only a failure to build the
# baseline counts, a failure to resolve its dependencies included (the tool
# resolves them before it prints the baseline's own lines): once the current
# crate has been built and parsed ("Built [..] (current)", "Parsed [..]
# (current)") and the baseline has not been built, the output after the
# current crate's last line is read for the words of a network or cache
# fault. An error in the build of the current crate that
# happens to name a network or a download is a failure of the crate, not a
# missing cache. This script never sets RUSTUP_TOOLCHAIN.

set -u

root=$(cd "$(dirname "$0")/../.." && pwd)
SKIP_PATTERN='offline|network|failed to (download|fetch|get|load|retrieve|update)|no matching package|unable to update registry|unsupported rustdoc format|rustdoc format version'

# The table: a shim stands in for cargo and prints canned output with a canned
# exit status; the script's exit status is what a caller records.
self_test() {
  local dir failures=0 n=0 self="$root/scripts/gates/semver.sh"
  dir=$(mktemp -d "${TMPDIR:-/tmp}/semver.XXXXXX") || return 2
  mkdir -p "$dir/bin"
  printf '#!/bin/sh\nif [ "$1" = semver-checks ] && [ "$2" = --version ]; then echo cargo-semver-checks 0; exit 0; fi\necho "$*" > "%s/args.txt"\ncat "$SHIM_OUT"\nexit "$SHIM_RC"\n' "$dir" > "$dir/bin/cargo"
  chmod +x "$dir/bin/cargo"
  # case_ <name> <expected exit> <fragment> <exit of cargo> <output text>
  case_() {
    local name=$1 want=$2 fragment=$3 rc_in=$4 out rc
    printf '%s\n' "$5" > "$dir/out.txt"
    n=$((n + 1))
    out=$(cd "$root" && PATH="$dir/bin:$PATH" SHIM_OUT="$dir/out.txt" SHIM_RC="$rc_in" bash "$self" HEAD 2>&1)
    rc=$?
    if [[ $rc -eq $want ]] && grep -qF -- "$fragment" <<< "$out"; then
      echo "ok   $name (exit $rc)"
    else
      echo "FAIL $name: wanted exit $want with '$fragment', got exit $rc: $out"
      failures=$((failures + 1))
    fi
  }
  local built=$'    Building scxml v0.3.0 (current)\n       Built [   1.150s] (current)\n     Parsing scxml v0.3.0 (current)\n      Parsed [   0.014s] (current)'
  case_ "no break" 0 "Summary no semver update required" 0 "$built"$'\n    Building scxml v0.2.3 (baseline)\n       Built [   0.7s] (baseline)\n     Summary no semver update required'
  case_ "a reported break" 1 "--- failure" 1 "$built"$'\n    Building scxml v0.2.3 (baseline)\n       Built [   0.7s] (baseline)\n--- failure enum_variant_added: enum variant added'
  case_ "a baseline that cannot be fetched offline is skipped" 77 "skipped: the baseline" 101 "$built"$'\n    Building scxml v0.2.3 (baseline)\nerror: failed to get `foo` as a dependency of package `scxml v0.2.3`\nCaused by: attempting to make an HTTP request, but --offline was specified'
  case_ "a current build that fails naming the network is a failure, not a skip" 101 "the network" 101 $'    Building scxml v0.3.0 (current)\nerror: the network of states is not closed'
  case_ "a current build that fails naming a download is a failure, not a skip" 101 "failed to download" 101 $'    Building scxml v0.3.0 (current)\nerror: failed to download the schema'
  case_ "an error after both builds that names the network is a failure" 101 "network" 101 "$built"$'\n    Building scxml v0.2.3 (baseline)\n       Built [   0.7s] (baseline)\nerror: the network failed'
  case_ "no output at all from a failing run" 101 "baseline" 101 ""
  case_ "a baseline that cannot be resolved is skipped" 77 "skipped: the baseline" 101 "$built"$'\nerror: running \'cargo update\' on crate \'scxml\' failed with output:\n-----\nerror: failed to select a version for the requirement `pin-project-lite = "^0.2.6"`\n  version 0.2.19 is too new (published 3 days ago, minimum age 7 days)\nnote: offline mode (via `--offline`) can sometimes cause surprising resolution failures\n-----\nerror: failed to update dependencies for crate scxml v0.2.3\nerror: aborting due to failure to run \'cargo update\' for crate scxml v0.2.3'
  case_ "a parse of the current crate that fails naming the network is a failure" 101 "network" 101 $'    Building scxml v0.3.0 (current)\n       Built [   1.150s] (current)\n     Parsing scxml v0.3.0 (current)\nerror: the network of states is not closed'
  # The command names the published package, whatever else the workspace holds.
  n=$((n + 1))
  if grep -qE -- "^semver-checks check-release( | .* )-p scxml( |$)" "$dir/args.txt" 2> /dev/null; then
    echo "ok   the check names the package scxml"
  else
    echo "FAIL the check does not name the package scxml: cargo was given '$(cat "$dir/args.txt" 2> /dev/null)'"
    failures=$((failures + 1))
  fi
  # Every lint runs: the check is asked for a minor release.
  n=$((n + 1))
  if grep -qE -- "^semver-checks check-release .*--release-type minor( |$)" "$dir/args.txt" 2> /dev/null; then
    echo "ok   check-release is asked for a minor release"
  else
    echo "FAIL check-release is not asked for a minor release: cargo was given '$(cat "$dir/args.txt" 2> /dev/null)'"
    failures=$((failures + 1))
  fi
  find "$dir" -mindepth 1 -delete
  rmdir "$dir"
  echo "$n cases, $failures failed"
  [[ $failures -eq 0 ]]
}
[[ "${1:-}" == "--self-test" ]] && { self_test; exit $?; }

cd "$root" || exit 2

if ! cargo semver-checks --version > /dev/null 2>&1; then
  echo "skipped: cargo-semver-checks is not installed"
  exit 77
fi

baseline=${1:-$(git describe --tags --abbrev=0 --match 'v[0-9]*' 2> /dev/null)}
if [[ -z "$baseline" ]] || ! git rev-parse --verify --quiet "$baseline^{commit}" > /dev/null; then
  echo "skipped: no baseline tag found (fetch the tags first)"
  exit 77
fi

echo "cargo semver-checks check-release -p scxml --release-type minor --baseline-rev $baseline"
out=$(cargo semver-checks check-release -p scxml --release-type minor --baseline-rev "$baseline" 2>&1)
rc=$?
printf '%s\n' "$out"
[[ $rc -eq 0 ]] && exit 0

# A reported break is a failure, whatever else the output says.
if printf '%s\n' "$out" | grep -Eq 'semver requires new (major|minor) version|^ *--- failure'; then
  exit 1
fi
# Only the baseline's resolution or build can mean a cache that lacks the
# baseline's dependencies: the current crate has been built and parsed, the
# baseline has not been built, and the words come after the current crate's
# last line.
if printf '%s\n' "$out" | grep -Eq 'Built +\[[^]]*\] +\(current\)' \
  && printf '%s\n' "$out" | grep -Eq 'Parsed +\[[^]]*\] +\(current\)' \
  && ! printf '%s\n' "$out" | grep -Eq 'Built +\[[^]]*\] +\(baseline\)'; then
  if printf '%s\n' "$out" | awk '/\(current\)/ { buf = ""; next } { buf = buf $0 "\n" } END { printf "%s", buf }' \
    | grep -Eqi "$SKIP_PATTERN"; then
    echo "skipped: the baseline $baseline could not be built here (see the output above)"
    exit 77
  fi
fi
exit $rc
