#!/usr/bin/env bash
#
# A release names its version in four places: the version in Cargo.toml
# (what cargo publishes), the version in wasm/Cargo.toml (the bindings
# crate, from which the npm package takes its version), the tag vX.Y.Z (what
# the release workflow starts from) and the newest heading of CHANGELOG.md,
# `## [X.Y.Z] - YYYY-MM-DD` (what a user reads before upgrading), an empty
# `## [Unreleased]` above it passed over. This script
# fails, naming the difference, unless they agree. A missing wasm/Cargo.toml
# is refused.
#
# It also refuses a release while scripts/ci/check-docs.sh is the placeholder
# it started as (the script that prints "no document check is defined yet"
# and checks nothing): CI runs the placeholder green so the rest of the
# repository can be worked on, and a release must not go out on its word.
# The package that writes the document checks replaces the script, and with
# it the marker line. A missing check-docs.sh is refused too. In the same way
# it refuses while a file under tests/, benches/, examples/ or wasm/tests/
# still holds the marker line of a placeholder target ("// No test is
# defined in this file yet." or "// No benchmark is defined in this file
# yet."), naming each file and quoting its marker; the first test or
# benchmark of the file replaces the marker.
#
# And it refuses while a golden file under tests/golden/, or the W3C
# conformance table tests/w3c/conformance.tsv, is not frozen: a
# file whose first line is the unfrozen marker of tests/common/golden.rs
# ("# unfrozen: SCXML_BLESS=1 regenerates this file until the release freezes
# it"), or a file named `<golden>.unfrozen`, the marker of a golden whose
# format holds no comment. Each one is named. A bless may rewrite an unfrozen
# golden, so a release made with one would not pin what it ships.
#
# Every reason found is reported before the script exits non-zero, not only
# the first.
#
# Usage:
#   scripts/ci/check-release-agreement.sh [--root <dir>] [--tag <tag>]
#   scripts/ci/check-release-agreement.sh --self-test
#
# Without --tag it checks Cargo.toml against CHANGELOG.md (tag.yml runs it so
# before it creates a tag). With --tag the tag must be exactly v<n>.<n>.<n>
# (anything else, a shell metacharacter included, is refused before it is
# used) and equal to v<Cargo.toml version>. --root names the tree to read
# (default: the repository). --self-test runs the script on its own table of
# cases in a temporary folder.

set -u

root=$(cd "$(dirname "$0")/../.." && pwd)
tag=""
have_tag=0

PLACEHOLDER_MARKER='no document check is defined yet'
# The marker lines of a placeholder test or benchmark, one per line.
TARGET_MARKERS='// No test is defined in this file yet.
// No benchmark is defined in this file yet.'
VERSION_FORM='^(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)$'
# The first line of an unfrozen text golden (tests/common/golden.rs, MARKER).
GOLDEN_MARKER='# unfrozen: SCXML_BLESS=1 regenerates this file until the release freezes it'

# The version of the [package] table of the manifest $1.
package_version() {
  sed -n '/^\[package\]/,/^\[/s/^version *= *"\([^"]*\)".*/\1/p' "$1" | head -n 1
}

# The golden files of the tree, one per line: every file under tests/golden/,
# and the conformance table with the marker file beside it, when present.
goldens() {
  local file
  if [[ -d tests/golden ]]; then
    find tests/golden -type f
  fi
  for file in tests/w3c/conformance.tsv tests/w3c/conformance.tsv.unfrozen; do
    if [[ -f "$file" ]]; then
      echo "$file"
    fi
  done
}

check() {
  local version="" wasm_version heading folder file line marker reasons=0
  refuse() {
    echo "refused: $*"
    reasons=$((reasons + 1))
  }
  if [[ ! -f "$root/scripts/ci/check-docs.sh" ]]; then
    refuse "scripts/ci/check-docs.sh does not exist"
  elif grep -qF -- "$PLACEHOLDER_MARKER" "$root/scripts/ci/check-docs.sh"; then
    refuse "scripts/ci/check-docs.sh is still the placeholder ('$PLACEHOLDER_MARKER'); a release needs the document checks"
  fi
  for folder in tests benches examples wasm/tests; do
    [[ -d "$root/$folder" ]] || continue
    while IFS=: read -r file line marker; do
      [[ -n "$file" ]] || continue
      refuse "$file:$line is still a placeholder target: '$marker'"
    done < <(cd "$root" && grep -rnxF -e "$(head -n 1 <<< "$TARGET_MARKERS")" -e "$(tail -n 1 <<< "$TARGET_MARKERS")" -- "$folder" | sort)
  done
  while IFS= read -r file; do
    [[ -n "$file" ]] || continue
    if [[ "$file" == *.unfrozen ]]; then
      refuse "$file marks the golden beside it as unfrozen; a release freezes every golden"
    elif [[ "$(head -n 1 -- "$root/$file")" == "$GOLDEN_MARKER" ]]; then
      refuse "$file starts with the unfrozen marker line; a release freezes every golden"
    fi
  done < <(cd "$root" && goldens | LC_ALL=C sort)
  version=$(package_version "$root/Cargo.toml")
  if [[ ! "$version" =~ $VERSION_FORM ]]; then
    refuse "Cargo.toml has no version X.Y.Z in [package] (read: '$version')"
    version=""
  fi
  if [[ ! -f "$root/wasm/Cargo.toml" ]]; then
    refuse "wasm/Cargo.toml does not exist; the bindings crate gives the npm package its version"
  else
    wasm_version=$(package_version "$root/wasm/Cargo.toml")
    if [[ -n "$version" && "$wasm_version" != "$version" ]]; then
      refuse "wasm/Cargo.toml names version '$wasm_version', Cargo.toml names $version; the two crates are released together"
    fi
  fi
  if [[ $have_tag -eq 1 ]]; then
    if [[ ! "$tag" =~ ^v(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)$ ]]; then
      refuse "$(printf 'the tag %q is not v<number>.<number>.<number>' "$tag")"
    elif [[ -n "$version" && "$tag" != "v$version" ]]; then
      refuse "the tag $tag is not v$version, the version in Cargo.toml"
    fi
  fi
  # An Unreleased section with no text under it is passed over; one with an
  # entry is refused, since the release would leave that entry out.
  heading=$(awk '/^## / { if ($0 == "## [Unreleased]" && !held) { held = $0; next } print; found = 1; exit }
    held && NF { print held; found = 1; exit }
    END { if (!found && held) print held }' "$root/CHANGELOG.md" 2> /dev/null)
  if [[ ! "$heading" =~ ^##\ \[([^]]*)\]\ -\ ([0-9]{4}-[0-9]{2}-[0-9]{2})$ ]]; then
    refuse "the newest heading of CHANGELOG.md is not '## [X.Y.Z] - YYYY-MM-DD': $heading"
  elif [[ -n "$version" && "${BASH_REMATCH[1]}" != "$version" ]]; then
    refuse "the newest heading of CHANGELOG.md names ${BASH_REMATCH[1]}, Cargo.toml names $version"
  fi
  if [[ $reasons -gt 0 ]]; then
    echo "refused: $reasons reason(s) above"
    return 1
  fi
  echo "OK: Cargo.toml, wasm/Cargo.toml, CHANGELOG.md${tag:+ and the tag} agree on $version, and no placeholder is left"
}

self_test() {
  local dir failures=0 n=0
  dir=$(mktemp -d "${TMPDIR:-/tmp}/release-agreement.XXXXXX") || return 2
  # case <expect pass|fail> <name> <version> <heading> [tag]
  # CASE_WASM: the version of wasm/Cargo.toml (default: <version>; "missing": no file).
  # CASE_FILE and CASE_TEXT: one more file of the tree and its text.
  case_() {
    local expect=$1 name=$2 version=$3 heading=$4
    n=$((n + 1))
    mkdir -p "$dir/$n"
    printf '[package]\nname = "x"\nversion = "%s"\n\n[dependencies]\nversion = "9.9.9"\n' "$version" > "$dir/$n/Cargo.toml"
    if [[ "${CASE_WASM:-}" != missing ]]; then
      mkdir -p "$dir/$n/wasm"
      printf '[package]\nname = "x-wasm"\nversion = "%s"\n\n[dependencies]\nx = { path = ".." }\n' "${CASE_WASM:-$version}" > "$dir/$n/wasm/Cargo.toml"
    fi
    printf '# Changelog\n\n%s\n\n- an entry\n\n## [0.0.1] - 2020-01-01\n' "$heading" > "$dir/$n/CHANGELOG.md"
    mkdir -p "$dir/$n/scripts/ci"
    printf '#!/usr/bin/env bash\nbash check-readme.sh\n' > "$dir/$n/scripts/ci/check-docs.sh"
    if [[ -n "${CASE_FILE:-}" ]]; then
      mkdir -p "$(dirname "$dir/$n/$CASE_FILE")"
      printf '%s\n' "$CASE_TEXT" > "$dir/$n/$CASE_FILE"
    fi
    local args=(--root "$dir/$n")
    [[ $# -ge 5 ]] && args+=(--tag "$5")
    local out rc
    out=$(bash "$0" "${args[@]}" 2>&1)
    rc=$?
    if [[ "$expect" == pass && $rc -ne 0 ]] || [[ "$expect" == fail && $rc -eq 0 ]]; then
      echo "FAIL $name: expected $expect, got exit $rc: $out"
      failures=$((failures + 1))
    elif [[ -n "${WANT_FRAGMENT:-}" ]] && ! grep -qF -- "$WANT_FRAGMENT" <<< "$out"; then
      echo "FAIL $name: $expect as expected, but the output lacks '$WANT_FRAGMENT': $out"
      failures=$((failures + 1))
    else
      echo "ok   $name ($expect): $out"
    fi
  }
  case_ pass "tag, version and heading agree" 1.2.3 "## [1.2.3] - 2026-11-14" v1.2.3
  case_ pass "version and heading agree, no tag" 1.2.3 "## [1.2.3] - 2026-11-14"
  case_ fail "the heading names another version" 1.2.3 "## [1.2.2] - 2026-11-14" v1.2.3
  case_ fail "the heading is undated" 1.2.3 "## [1.2.3] - unreleased" v1.2.3
  case_ fail "Unreleased holds an entry the release would leave out" 1.2.3 "## [Unreleased]" v1.2.3
  case_ pass "an empty Unreleased section above the release" 1.2.3 $'## [Unreleased]\n\n## [1.2.3] - 2026-11-14' v1.2.3
  case_ fail "an empty Unreleased section above another version" 1.2.3 $'## [Unreleased]\n\n## [1.2.2] - 2026-11-14' v1.2.3
  case_ fail "the tag names another version" 1.2.3 "## [1.2.3] - 2026-11-14" v1.2.4
  case_ fail "the tag has no v" 1.2.3 "## [1.2.3] - 2026-11-14" 1.2.3
  case_ fail "the tag carries a command substitution" 1.2.3 "## [1.2.3] - 2026-11-14" 'v1.2.3$(touch pwned)'
  case_ fail "the tag carries a semicolon" 1.2.3 "## [1.2.3] - 2026-11-14" 'v1.2.3;id'
  case_ fail "the tag carries a backquote" 1.2.3 "## [1.2.3] - 2026-11-14" 'v1.2.`id`'
  case_ fail "the tag carries a newline" 1.2.3 "## [1.2.3] - 2026-11-14" $'v1.2.3\nv1.2.3'
  case_ fail "the tag has a leading zero" 1.2.3 "## [1.2.3] - 2026-11-14" v1.02.3
  case_ fail "the version is not X.Y.Z" 1.2 "## [1.2] - 2026-11-14"
  WANT_FRAGMENT="wasm/Cargo.toml names version '1.2.4', Cargo.toml names 1.2.3" CASE_WASM=1.2.4 \
    case_ fail "the bindings crate names another version" 1.2.3 "## [1.2.3] - 2026-11-14" v1.2.3
  WANT_FRAGMENT="wasm/Cargo.toml does not exist" CASE_WASM=missing \
    case_ fail "the bindings crate's manifest is missing" 1.2.3 "## [1.2.3] - 2026-11-14" v1.2.3
  WANT_FRAGMENT="tests/simulator.rs:2 is still a placeholder target: '// No test is defined in this file yet.'" \
    CASE_FILE=tests/simulator.rs CASE_TEXT=$'//! The simulator.\n// No test is defined in this file yet.' \
    case_ fail "a placeholder test" 1.2.3 "## [1.2.3] - 2026-11-14" v1.2.3
  WANT_FRAGMENT="benches/ir.rs:2 is still a placeholder target: '// No benchmark is defined in this file yet.'" \
    CASE_FILE=benches/ir.rs CASE_TEXT=$'//! Benchmarks.\n// No benchmark is defined in this file yet.\nfn main() {}' \
    case_ fail "a placeholder benchmark" 1.2.3 "## [1.2.3] - 2026-11-14" v1.2.3
  WANT_FRAGMENT="wasm/tests/exports.rs:1 is still a placeholder target" \
    CASE_FILE=wasm/tests/exports.rs CASE_TEXT='// No test is defined in this file yet.' \
    case_ fail "a placeholder test of the bindings" 1.2.3 "## [1.2.3] - 2026-11-14" v1.2.3
  WANT_FRAGMENT="OK" CASE_FILE=tests/simulator.rs CASE_TEXT=$'//! The simulator.\n#[test]\nfn steps() {}' \
    case_ pass "a test that replaced its marker" 1.2.3 "## [1.2.3] - 2026-11-14" v1.2.3
  WANT_FRAGMENT="tests/golden/fingerprints.v2.txt starts with the unfrozen marker line" \
    CASE_FILE=tests/golden/fingerprints.v2.txt CASE_TEXT=$'# unfrozen: SCXML_BLESS=1 regenerates this file until the release freezes it\nabc 123' \
    case_ fail "a golden with the marker line is refused" 1.2.3 "## [1.2.3] - 2026-11-14" v1.2.3
  WANT_FRAGMENT="tests/golden/ir/layout-1.json.unfrozen marks the golden beside it as unfrozen" \
    CASE_FILE=tests/golden/ir/layout-1.json.unfrozen CASE_TEXT='# unfrozen: SCXML_BLESS=1 regenerates this file until the release freezes it' \
    case_ fail "a marker file beside a golden is refused" 1.2.3 "## [1.2.3] - 2026-11-14" v1.2.3
  WANT_FRAGMENT="tests/golden/codegen/settlement.rs.unfrozen marks the golden beside it as unfrozen" \
    CASE_FILE=tests/golden/codegen/settlement.rs.unfrozen CASE_TEXT='' \
    case_ fail "an empty marker file beside a golden is refused" 1.2.3 "## [1.2.3] - 2026-11-14" v1.2.3
  WANT_FRAGMENT="tests/w3c/conformance.tsv starts with the unfrozen marker line" \
    CASE_FILE=tests/w3c/conformance.tsv CASE_TEXT=$'# unfrozen: SCXML_BLESS=1 regenerates this file until the release freezes it\nid\tverdict\treason\tassertion' \
    case_ fail "the conformance table with the marker line is refused" 1.2.3 "## [1.2.3] - 2026-11-14" v1.2.3
  WANT_FRAGMENT="tests/w3c/conformance.tsv.unfrozen marks the golden beside it as unfrozen" \
    CASE_FILE=tests/w3c/conformance.tsv.unfrozen CASE_TEXT='' \
    case_ fail "a marker file beside the conformance table is refused" 1.2.3 "## [1.2.3] - 2026-11-14" v1.2.3
  WANT_FRAGMENT="OK" CASE_FILE=tests/w3c/conformance.tsv CASE_TEXT=$'id\tverdict\treason\tassertion\n355\tpass\tboth runners reach the final state pass\tx' \
    case_ pass "a frozen conformance table passes" 1.2.3 "## [1.2.3] - 2026-11-14" v1.2.3
  WANT_FRAGMENT="OK" CASE_FILE=tests/golden/fingerprints.v2.txt CASE_TEXT=$'abc 123\n# unfrozen: SCXML_BLESS=1 regenerates this file until the release freezes it' \
    case_ pass "frozen goldens pass" 1.2.3 "## [1.2.3] - 2026-11-14" v1.2.3
  WANT_FRAGMENT="refused: 3 reason(s) above" CASE_WASM=1.2.4 \
    CASE_FILE=examples/x.rs CASE_TEXT='// No test is defined in this file yet.' \
    case_ fail "three reasons at once, counted" 1.2.3 "## [Unreleased]" v1.2.3
  local multi=$n multi_out
  multi_out=$(bash "$0" --root "$dir/$multi" --tag v1.2.3 2>&1)
  for want in "examples/x.rs:1 is still a placeholder target" "wasm/Cargo.toml names version '1.2.4'" "the newest heading of CHANGELOG.md is not"; do
    n=$((n + 1))
    if grep -qF -- "$want" <<< "$multi_out"; then
      echo "ok   three reasons at once: '$want' is reported"
    else
      echo "FAIL three reasons at once: '$want' is not reported: $multi_out"
      failures=$((failures + 1))
    fi
  done
  # The placeholder document check: the otherwise valid release is refused.
  n=$((n + 1))
  mkdir -p "$dir/$n/scripts/ci" "$dir/$n/wasm"
  printf '[package]\nname = "x"\nversion = "1.2.3"\n' > "$dir/$n/Cargo.toml"
  printf '[package]\nname = "x-wasm"\nversion = "1.2.3"\n' > "$dir/$n/wasm/Cargo.toml"
  printf '# Changelog\n\n## [1.2.3] - 2026-11-14\n' > "$dir/$n/CHANGELOG.md"
  printf '#!/usr/bin/env bash\necho "OK: %s"\n' "$PLACEHOLDER_MARKER" > "$dir/$n/scripts/ci/check-docs.sh"
  if out=$(bash "$0" --root "$dir/$n" --tag v1.2.3 2>&1); then
    echo "FAIL the placeholder document check passed: $out"
    failures=$((failures + 1))
  elif grep -qF "still the placeholder" <<< "$out"; then
    echo "ok   the placeholder document check is refused (fail)"
  else
    echo "FAIL the placeholder document check: refused for another reason: $out"
    failures=$((failures + 1))
  fi
  rm -f -- "$dir/$n/scripts/ci/check-docs.sh"
  if out=$(bash "$0" --root "$dir/$n" --tag v1.2.3 2>&1); then
    echo "FAIL a missing document check passed: $out"
    failures=$((failures + 1))
  elif grep -qF "does not exist" <<< "$out"; then
    echo "ok   a missing document check is refused (fail)"
  else
    echo "FAIL a missing document check: refused for another reason: $out"
    failures=$((failures + 1))
  fi
  if [[ -e "$dir/1/pwned" || -e pwned ]]; then
    echo "FAIL a tag's command substitution ran"
    failures=$((failures + 1))
  fi
  rm -rf -- "$dir"
  echo "$n cases, $failures failed"
  [[ $failures -eq 0 ]]
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --root) root=$2; shift 2 ;;
    --tag) tag=$2; have_tag=1; shift 2 ;;
    --self-test) self_test; exit $? ;;
    *) echo "unknown argument: $1" >&2; exit 2 ;;
  esac
done

check
