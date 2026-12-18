#!/usr/bin/env bash
#
# The fuzz crate's lockfile agrees with the workspace's.
#
# fuzz/ is a workspace of its own, so it has a lockfile of its own. With
# nothing holding it to the root lockfile, the fuzz targets build against
# other versions of the crate's own dependencies than the crate ships with
# (serde_json, thiserror, memchr, the rkyv family, all differing at one
# point), and a young or vulnerable version could enter there with no check
# looking. So the lockfile is held to the root one: this fails when the fuzz
# lock holds a package at a version the root lock does not hold, while the
# root lock holds a version of it that cargo would have kept in one (the same
# major version, or the same minor under 0.x): cargo keeps one version of a
# package per such class, so the fuzz lock differing there is drift. A version
# in a class the root lock lacks (getrandom 0.4 beside the root's 0.3) comes
# from a crate only the fuzz crate depends on, and so does a package only the
# fuzz crate depends on (libfuzzer-sys, arbitrary); those are the fuzz lock's
# own business and are read by the age check (scripts/ci/check-cooldown.sh)
# and cargo deny like the rest. Whether the
# fuzz lock covers the fuzz manifest is cargo's to say:
# `cargo metadata --locked --manifest-path fuzz/Cargo.toml`.
#
# To bring it back in step after the root lock changes:
#
#   cp Cargo.lock fuzz/Cargo.lock
#   cargo metadata --manifest-path fuzz/Cargo.toml --format-version 1 > /dev/null
#
# Usage:
#   scripts/ci/check-fuzz-lock.sh [--locks <root lock> <fuzz lock>]
#   scripts/ci/check-fuzz-lock.sh --self-test

set -u

root=$(cd "$(dirname "$0")/../.." && pwd)

check() {
  local workspace_lock=$1 fuzz_lock=$2 lock
  if ! command -v python3 > /dev/null 2>&1; then
    echo "python3 is not installed: the lockfiles cannot be read"
    return 1
  fi
  for lock in "$workspace_lock" "$fuzz_lock"; do
    if [[ ! -f "$lock" ]]; then
      echo "ERROR: no lockfile at $lock"
      return 1
    fi
  done
  python3 -I -B - "$workspace_lock" "$fuzz_lock" << 'PY'
import re
import sys


def packages(path):
    """name -> set of versions, from the [[package]] tables of a lockfile."""
    held = {}
    text = open(path, encoding="utf-8").read()
    for table in text.split("[[package]]")[1:]:
        name = re.search(r'^name = "([^"]+)"$', table, re.M)
        version = re.search(r'^version = "([^"]+)"$', table, re.M)
        if name and version:
            held.setdefault(name.group(1), set()).add(version.group(1))
    return held


workspace, fuzz = packages(sys.argv[1]), packages(sys.argv[2])
if not workspace:
    sys.exit("ERROR: %s names no package" % sys.argv[1])
if not fuzz:
    sys.exit("ERROR: %s names no package" % sys.argv[2])
def compat(version):
    """The class cargo keeps one version of: the major, or 0.minor, or 0.0.patch."""
    parts = re.split(r"[.+-]", version)
    major, minor, patch = (parts + ["0", "0"])[:3]
    if major != "0":
        return (major,)
    if minor != "0":
        return ("0", minor)
    return ("0", "0", patch)


differing = [
    (name, version, sorted(workspace[name]))
    for name, versions in sorted(fuzz.items())
    if name in workspace
    for version in sorted(versions - workspace[name])
    if any(compat(version) == compat(held) for held in workspace[name])
]
if differing:
    print("ERROR: the fuzz lockfile holds packages at versions the root lockfile does not:\n")
    for name, version, held in differing:
        print("  %s %s (the root lockfile holds %s)" % (name, version, ", ".join(held)))
    print(
        "\nBring it back in step:\n"
        "  cp Cargo.lock fuzz/Cargo.lock\n"
        "  cargo metadata --manifest-path fuzz/Cargo.toml --format-version 1 > /dev/null"
    )
    sys.exit(1)
shared = sum(1 for name in fuzz if name in workspace)
print("OK: the fuzz lockfile holds %d shared packages at the root lockfile's versions." % shared)
PY
}

self_test() {
  local dir failures=0 n=0 work
  dir=$(mktemp -d "${TMPDIR:-/tmp}/check-fuzz-lock.XXXXXX") || return 2
  work=$dir
  # lock <name version>...: a lockfile's text.
  lock() {
    local pair
    printf 'version = 4\n'
    for pair in "$@"; do
      printf '\n[[package]]\nname = "%s"\nversion = "%s"\n' "${pair% *}" "${pair#* }"
    done
  }
  # case_ <name> <want> <fragment> <root lock text> <fuzz lock text>
  case_() {
    local name=$1 want=$2 fragment=$3 out rc
    printf '%s' "$4" > "$work/root.lock"
    printf '%s' "$5" > "$work/fuzz.lock"
    n=$((n + 1))
    out=$(bash "$0" --locks "$work/root.lock" "$work/fuzz.lock" 2>&1)
    rc=$?
    if [[ $rc -eq $want ]] && grep -qF -- "$fragment" <<< "$out"; then
      echo "ok   $name"
    else
      echo "FAIL $name: wanted exit $want with '$fragment', got exit $rc: $out"
      failures=$((failures + 1))
    fi
  }
  local base
  base=$(lock "scxml 0.3.0" "serde_json 1.0.151" "syn 1.0.109" "syn 2.0.100" "memchr 2.8.0")
  case_ "a subset of the root lock's packages passes" 0 "2 shared packages" "$base" "$(lock "serde_json 1.0.151" "memchr 2.8.0")"
  case_ "a package only the fuzz crate depends on is its own business" 0 "1 shared packages" "$base" "$(lock "memchr 2.8.0" "libfuzzer-sys 0.4.13")"
  case_ "either of two versions the root lock holds passes" 0 "OK" "$base" "$(lock "syn 1.0.109" "syn 2.0.100")"
  case_ "a newer version of a shared package is refused by name" 1 "serde_json 1.0.154 (the root lockfile holds 1.0.151)" "$base" "$(lock "serde_json 1.0.154")"
  case_ "a runtime dependency at an older version is refused" 1 "memchr 2.7.0 (the root lockfile holds 2.8.0)" "$base" "$(lock "memchr 2.7.0")"
  case_ "a version in a class the root lock lacks is the fuzz crate's own" 0 "OK" "$base" "$(lock "syn 2.0.100" "syn 3.0.0")"
  case_ "a new minor under 0.x is another class" 0 "OK" "$(lock "getrandom 0.3.4")" "$(lock "getrandom 0.3.4" "getrandom 0.4.3")"
  case_ "a newer patch in the class the root lock holds is refused" 1 "syn 2.0.101 (the root lockfile holds 1.0.109, 2.0.100)" "$base" "$(lock "syn 2.0.101" "syn 3.0.0")"
  case_ "a newer patch of a 0.x package is refused" 1 "getrandom 0.3.5 (the root lockfile holds 0.3.4)" "$(lock "getrandom 0.3.4")" "$(lock "getrandom 0.3.5")"
  case_ "the refusal says how to bring the file back in step" 1 "cp Cargo.lock fuzz/Cargo.lock" "$base" "$(lock "memchr 2.9.0")"
  case_ "a fuzz lock that names no package is refused" 1 "names no package" "$base" "version = 4"
  case_ "a root lock that names no package is refused" 1 "names no package" "version = 4" "$(lock "memchr 2.8.0")"
  n=$((n + 1))
  rm -f "$work/absent.lock"
  if out=$(bash "$0" --locks "$work/root.lock" "$work/absent.lock" 2>&1); then
    echo "FAIL a missing lock file passed"
    failures=$((failures + 1))
  elif grep -qF "no lockfile at" <<< "$out"; then
    echo "ok   a missing lock file is refused"
  else
    echo "FAIL a missing lock file: $out"
    failures=$((failures + 1))
  fi
  rm -rf -- "${dir:?}"
  echo "$n cases, $failures failed"
  [[ $failures -eq 0 ]]
}

case "${1:-}" in
  --self-test) self_test; exit $? ;;
  --locks)
    [[ $# -eq 3 ]] || { echo "usage: $0 --locks <root lock> <fuzz lock>" >&2; exit 2; }
    check "$2" "$3"
    exit $?
    ;;
  "") check "$root/Cargo.lock" "$root/fuzz/Cargo.lock"; exit $? ;;
  *) echo "usage: $0 [--locks <root lock> <fuzz lock>] | --self-test" >&2; exit 2 ;;
esac
