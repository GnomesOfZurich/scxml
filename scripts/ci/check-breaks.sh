#!/usr/bin/env bash
#
# Every break against the last release is documented: each item that
# cargo-semver-checks reports, run as a minor release against the baseline
# (before 1.0 the minor release is the breaking one, so every lint runs),
# must have a row on the migration page and a line under "### Breaking" or
# "### Changed" in the newest section of the changelog.
#
# The breaks are read from the tool's report, lint by lint: each item of a
# lint's "Failed in:" list (a warning's too) becomes a path. "a.b", "a:b" and
# "a::b" read as "a::b"; a leading "scxml::" and the module path are dropped
# to the item's own name and its owner ("scxml::model::action::ActionKind"
# reads "ActionKind", "scxml::simulate::Simulator::new" reads
# "Simulator::new", a field of a variant reads "ActionKind::Send::message"),
# and a free function or a module keeps its own name. A lint this script
# cannot read fails the check, so a new lint is never passed unread.
#
# A table row of the page, or a list entry of the changelog section, covers
# a break when it names, each in backticks: the full path; or the owner and
# the member apart ("`ActionKind::Send`" and "`message`"); or, for a member
# of an "Archived*" type, that type alone, since an archive is rebuilt and
# not edited. A feature that is gone, or no longer a default one, is
# covered by its name in backticks in a row or entry that says "feature".
# Backticked text is read up to its first "(", "<", "{" or space, with the
# same normalisation as the paths.
#
# A report with no lint summary is a build fault and fails, unless it shows
# that only the baseline could not be built here (its dependencies could not
# be resolved or fetched offline): that exits 77, which a caller records as
# skipped.
#
# Usage:
#   scripts/ci/check-breaks.sh [--baseline <rev>] --page <file> --changelog <file>
#   scripts/ci/check-breaks.sh --report <file> --page <file> --changelog <file>
#   scripts/ci/check-breaks.sh --self-test
#
# Without --report it runs `cargo semver-checks --baseline-rev <rev>
# --release-type minor -p scxml` from the repository root and reads its
# output; the baseline is --baseline, else the most recent tag v<version>
# reachable from HEAD, and with neither the check exits 77. Every break is
# printed, as "break: <lint> <path>", then each one not documented.

set -u

root=$(cd "$(dirname "$0")/../.." && pwd)
report=""
page=""
changelog=""
baseline=""

# check <report> <status of the run, or "-" for a saved report>
check() {
  local text=$1 status=$2
  if [[ -z "$page" || -z "$changelog" ]]; then
    echo "usage: $0 [--report <file>] --page <file> --changelog <file>" >&2
    return 2
  fi
  python3 - "$text" "$status" "$page" "$changelog" <<'PY'
import re
import sys

report_path, status, page_path, changelog_path = sys.argv[1:5]
report = open(report_path, encoding="utf-8", errors="replace").read()
# A run under CARGO_TERM_COLOR=always writes colour codes around the words this reads.
report = re.sub(r"\x1b\[[0-9;]*[A-Za-z]", "", report)
lines = report.splitlines()

SKIP = re.compile(r"offline|network|failed to (download|fetch|get|load|retrieve|update)|"
                  r"no matching package|unable to update registry|too new|minimum age", re.I)

summary = any(re.search(r"Summary (semver requires new (major|minor) version|no semver update required)", l)
              for l in lines)
if not summary:
    built_current = any(re.search(r"Built +\[[^]]*\] +\(current\)", l) for l in lines)
    parsed_current = any(re.search(r"Parsed +\[[^]]*\] +\(current\)", l) for l in lines)
    built_baseline = any(re.search(r"Built +\[[^]]*\] +\(baseline\)", l) for l in lines)
    last_current = max((i for i, l in enumerate(lines) if "(current)" in l), default=-1)
    after = "\n".join(lines[last_current + 1:])
    if built_current and parsed_current and not built_baseline and SKIP.search(after):
        print("skipped: the baseline could not be built here (see the report)")
        sys.exit(77)
    print(f"refused: a build fault: the report holds no lint summary (status {status})")
    sys.exit(1)

def norm(path):
    path = path.strip().strip("`").rstrip(",.;")
    path = re.sub(r"(?<!:):(?!:)", "::", path).replace(".", "::")
    segs = [s for s in path.split("::") if s]
    if segs and segs[0] == "scxml":
        segs = segs[1:]
    for i, s in enumerate(segs):
        if s[:1].isupper():
            return segs[i:]
    return segs[-1:]

FORMS = {
    "auto_trait_impl_removed": (r"^type (\S+) is no longer", lambda m: m.group(1)),
    "constructible_struct_adds_field": (r"^field (\S+?)\.(\S+) in ", lambda m: m.group(1) + "::" + m.group(2)),
    "constructible_struct_adds_private_field": (r"^field (\S+?)\.(\S+) in ", lambda m: m.group(1) + "::" + m.group(2)),
    "struct_pub_field_now_doc_hidden": (r"^field (\S+?)\.(\S+) in ", lambda m: m.group(1) + "::" + m.group(2)),
    "enum_missing": (r"^enum (\S+?),", lambda m: m.group(1)),
    "struct_missing": (r"^struct (\S+?),", lambda m: m.group(1)),
    "module_missing": (r"^mod (\S+?),", lambda m: m.group(1)),
    "function_missing": (r"^function (\S+?),", lambda m: m.group(1)),
    "enum_no_repr_variant_discriminant_changed": (r"^variant (\S+) ", lambda m: m.group(1)),
    "enum_struct_variant_field_added": (r"^field (\S+) of variant (\S+?)(,| in )", lambda m: m.group(2) + "::" + m.group(1)),
    "enum_struct_variant_field_missing": (r"^field (\S+) of variant (\S+?)(,| in )", lambda m: m.group(2) + "::" + m.group(1)),
    "enum_tuple_variant_changed_kind": (r"^variant (\S+?)(,| in )", lambda m: m.group(1)),
    "enum_variant_added": (r"^variant (\S+?)(,| in )", lambda m: m.group(1)),
    "enum_variant_missing": (r"^variant (\S+?)(,| in )", lambda m: m.group(1)),
    "feature_missing": (r"^feature (\S+) in ", lambda m: m.group(1)),
    "feature_not_enabled_by_default": (r"^feature (\S+) in ", lambda m: m.group(1)),
    "function_parameter_count_changed": (r"^(\S+) now takes ", lambda m: m.group(1)),
    "method_parameter_count_changed": (r"^(\S+) takes \d+ parameters", lambda m: m.group(1)),
    "inherent_method_missing": (r"^(\S+?),", lambda m: m.group(1)),
    "struct_pub_field_missing": (r"^field (\S+) of struct (\S+?)(,| in )", lambda m: m.group(2) + "::" + m.group(1)),
    "type_mismatched_generic_lifetimes": (r"^(?:Struct|Enum|Union|Trait|Type) (\S+) \(", lambda m: m.group(1)),
    "repr_c_plain_struct_fields_reordered": (r"^(\S+?)\.(\S+) moved from", lambda m: m.group(1) + "::" + m.group(2)),
}

breaks = []
unread = []
lint = None
in_list = False
for line in lines:
    m = re.match(r"^--- (failure|warning) ([a-z0-9_]+): ", line)
    if m:
        lint, in_list = m.group(2), False
        if lint not in FORMS:
            unread.append(f"{lint} (a lint this check cannot read)")
        continue
    if lint is None:
        continue
    if line.startswith("Failed in:"):
        in_list = True
        continue
    if in_list:
        if not line.strip():
            in_list = False
            continue
        if lint not in FORMS:
            continue
        pattern, take = FORMS[lint]
        m = re.match(pattern, line.strip())
        if not m:
            unread.append(f"{lint}: {line.strip()}")
            continue
        segs = norm(take(m))
        kind = "feature" if lint in ("feature_missing", "feature_not_enabled_by_default") else "item"
        key = (lint, "::".join(segs))
        if key not in [(b[0], "::".join(b[1])) for b in breaks]:
            breaks.append((lint, segs, kind))

def units_of_page(text):
    return [l for l in text.splitlines()
            if l.lstrip().startswith("|") and not re.match(r"^\s*\|[\s:|-]*\|?\s*$", l)]

def units_of_changelog(text):
    out, section, heading, entry = [], 0, "", None
    # An Unreleased section with no text under it is passed over.
    text = re.sub(r"(?m)^## \[Unreleased\]\n\s*(?=^## )", "", text, count=1)
    for l in text.splitlines():
        if l.startswith("## "):
            section += 1
            if section > 1:
                break
            continue
        if section != 1:
            continue
        if l.startswith("### "):
            if entry is not None:
                out.append(entry)
            entry, heading = None, l[4:].strip().lower()
            continue
        if heading not in ("breaking", "changed"):
            continue
        if re.match(r"^[-*] ", l):
            if entry is not None:
                out.append(entry)
            entry = l
        elif entry is not None and l.strip() and l[:1].isspace():
            entry += "\n" + l
        elif entry is not None and not l.strip():
            out.append(entry)
            entry = None
    if entry is not None:
        out.append(entry)
    return out

def tokens(unit):
    found = []
    for t in re.findall(r"`([^`]+)`", unit):
        t = re.split(r"[(<{ ]", t.strip(), maxsplit=1)[0]
        if t:
            found.append("::".join(norm(t)))
    return found

def covers(unit, segs, kind):
    toks = tokens(unit)
    path = "::".join(segs)
    if kind == "feature":
        return path in toks and "feature" in unit.lower()
    if path in toks:
        return True
    if len(segs) >= 2 and "::".join(segs[:-1]) in toks and segs[-1] in toks:
        return True
    if len(segs) >= 2 and segs[0].startswith("Archived") and segs[0] in toks:
        return True
    return False

bad = 0

def read(path):
    global bad
    try:
        return open(path, encoding="utf-8").read()
    except OSError as e:
        print(f"refused: {path} cannot be read: {e}")
        bad += 1
        return ""

rows = units_of_page(read(page_path))
entries = units_of_changelog(read(changelog_path))
for u in unread:
    print(f"refused: {u}")
    bad += 1
for lint, segs, kind in breaks:
    print(f"break: {lint} {'::'.join(segs)}")
for lint, segs, kind in breaks:
    name = "::".join(segs)
    if not any(covers(r, segs, kind) for r in rows):
        print(f"no row: {lint} {name} has no row in {page_path}")
        bad += 1
    if not any(covers(e, segs, kind) for e in entries):
        print(f"no changelog line: {lint} {name} has no line under Breaking or Changed in the newest section of {changelog_path}")
        bad += 1
if bad:
    print(f"refused: {bad} gap(s) above, over {len(breaks)} break(s)")
    sys.exit(1)
print(f"OK: each of the {len(breaks)} break(s) has its row and its changelog line")
PY
}

run() {
  local out rc tmp
  cd "$root" || return 2
  if ! cargo semver-checks --version > /dev/null 2>&1; then
    echo "skipped: cargo-semver-checks is not installed"
    return 77
  fi
  [[ -n "$baseline" ]] || baseline=$(git describe --tags --abbrev=0 --match 'v[0-9]*' 2> /dev/null)
  if [[ -z "$baseline" ]] || ! git rev-parse --verify --quiet "$baseline^{commit}" > /dev/null; then
    echo "skipped: no baseline tag found (fetch the tags first)"
    return 77
  fi
  tmp=$(mktemp "${TMPDIR:-/tmp}/check-breaks.XXXXXX") || return 2
  echo "cargo semver-checks --baseline-rev $baseline --release-type minor -p scxml"
  out=$(cargo semver-checks --baseline-rev "$baseline" --release-type minor -p scxml 2>&1)
  rc=$?
  printf '%s\n' "$out" | tee "$tmp"
  check "$tmp" "$rc"
  rc=$?
  rm -f -- "$tmp"
  return $rc
}

self_test() {
  local dir failures=0 n=0
  dir=$(mktemp -d "${TMPDIR:-/tmp}/check-breaks.XXXXXX") || return 2
  local head=$'    Building scxml v0.3.0 (current)\n       Built [   1.5s] (current)\n     Parsing scxml v0.3.0 (current)\n      Parsed [   0.1s] (current)\n    Building scxml v0.2.3 (baseline)\n       Built [   0.7s] (baseline)\n     Parsing scxml v0.2.3 (baseline)\n      Parsed [   0.1s] (baseline)'
  local tail=$'\n     Summary semver requires new major version: 1 major and 0 minor checks failed'
  # case_ <pass|fail|skip> <name> <fragment> <report> <page, or - for none> <changelog>
  case_() {
    local want=$1 name=$2 fragment=$3 out rc wanted
    n=$((n + 1))
    printf '%s\n' "$4" > "$dir/report.txt"
    rm -f -- "$dir/MIGRATION.md"
    [[ "$5" == "-" ]] || printf '%s\n' "$5" > "$dir/MIGRATION.md"
    printf '%s\n' "$6" > "$dir/CHANGELOG.md"
    out=$(bash "$0" --report "$dir/report.txt" --page "$dir/MIGRATION.md" --changelog "$dir/CHANGELOG.md" 2>&1)
    rc=$?
    case "$want" in pass) wanted=0 ;; skip) wanted=77 ;; *) wanted=1 ;; esac
    if [[ $rc -ne $wanted ]]; then
      echo "FAIL $name: expected $want, got exit $rc: $out"
      failures=$((failures + 1))
    elif ! grep -qF -- "$fragment" <<< "$out"; then
      echo "FAIL $name: $want as expected, but the output lacks '$fragment': $out"
      failures=$((failures + 1))
    else
      echo "ok   $name ($want)"
    fi
  }
  # lint_case <lint> <line under "Failed in:"> <path read> <row text>
  lint_case() {
    local lint=$1 line=$2 path=$3 row=$4
    case_ pass "$lint" "break: $lint $path" \
      "$head"$'\n\n'"--- failure $lint: a description ---"$'\n\nDescription:\nWhat the lint finds.\n\nFailed in:\n  '"$line"$'\n'"$tail" \
      $'# Migrating\n\n## Area\n\n| Who | 0.2.3 | 0.3.0 | What to do |\n|---|---|---|---|\n| '"$row"$' | old | new | change it |' \
      $'# Changelog\n\n## [Unreleased]\n\n### Breaking\n\n- '"$row"$' changed; see the migration page.\n\n## [0.2.3] - 2026-01-01\n\n### Breaking\n\n- nothing'
  }
  local in=' in /work/src/x.rs:1' was=', previously in file /baseline/src/x.rs:1'
  lint_case auto_trait_impl_removed "type ScxmlError is no longer UnwindSafe,$in" ScxmlError 'Callers of `ScxmlError`'
  lint_case constructible_struct_adds_field "field ValidationReport.warnings$in" ValidationReport::warnings 'Callers of `ValidationReport` that build it: `warnings`'
  lint_case constructible_struct_adds_private_field "field InputLimits.max_targets$in" InputLimits::max_targets 'Callers of `InputLimits::max_targets`'
  lint_case enum_missing "enum scxml::model::action::ActionKind$was" ActionKind 'Callers of `scxml::model::action::ActionKind`'
  lint_case enum_no_repr_variant_discriminant_changed "variant ActionKind::Custom 9 -> 8$in" ActionKind::Custom 'Callers of `ActionKind::Custom`'
  lint_case enum_struct_variant_field_added "field message of variant ActionKind::Send$in" ActionKind::Send::message 'Callers of `ActionKind::Send` and its field `message`'
  lint_case enum_struct_variant_field_missing "field src of variant ScxmlError::UnknownTarget$was" ScxmlError::UnknownTarget::src 'Callers of `ScxmlError::UnknownTarget::src`'
  lint_case enum_tuple_variant_changed_kind "variant ScxmlError::DuplicateStateId$in" ScxmlError::DuplicateStateId 'Callers of `ScxmlError::DuplicateStateId { .. }`'
  lint_case enum_variant_added "variant ScxmlError:Archive$in" ScxmlError::Archive 'Callers that match `ScxmlError::Archive`'
  lint_case enum_variant_missing "variant ScxmlError::InvalidStateKind$was" ScxmlError::InvalidStateKind 'Callers of `ScxmlError::InvalidStateKind`'
  lint_case feature_missing "feature flatten in the package's Cargo.toml" flatten 'Builds with the feature `flatten`'
  lint_case feature_not_enabled_by_default "feature json in the package's Cargo.toml" json 'Builds that read JSON with the default features: enable the feature `json`'
  lint_case function_missing "function scxml::wasm::wasm_parse_json$was" wasm_parse_json 'Callers of `scxml::wasm::wasm_parse_json()`'
  lint_case function_parameter_count_changed "scxml::validate::liveness::validate_liveness now takes 1 parameters instead of 2,$in" validate_liveness 'Callers of `validate_liveness(chart)`'
  lint_case inherent_method_missing "Simulator::with_index$was" Simulator::with_index 'Callers of `Simulator::with_index`'
  lint_case method_parameter_count_changed "scxml::simulate::Simulator::new takes 1 parameters in /baseline/src/simulate.rs:56, but now takes 2 parameters$in" Simulator::new 'Callers of `Simulator::new(chart, guards)`'
  lint_case module_missing "mod scxml::model::action$was" action 'Callers of `scxml::model::action`'
  lint_case repr_c_plain_struct_fields_reordered "ArchivedResolvedTransition.targets moved from position 3 to 4,$in" ArchivedResolvedTransition::targets 'Readers of an archived `ArchivedResolvedTransition`'
  lint_case struct_missing "struct scxml::model::action::Action$was" Action 'Callers of `Action`'
  lint_case struct_pub_field_missing "field initial_child of struct ResolvedState$was" ResolvedState::initial_child 'Callers of `ResolvedState` that read `initial_child`'
  lint_case struct_pub_field_now_doc_hidden "field InputLimits.max_states in file /work/src/parse/sanitize.rs:48" InputLimits::max_states 'Callers of `InputLimits.max_states`'
  lint_case type_mismatched_generic_lifetimes "Struct Simulator (1 -> 0 lifetime params)$in" Simulator 'Callers of `Simulator<'"'"'a>`'
  local one="$head"$'\n\n--- failure enum_variant_missing: a description ---\n\nFailed in:\n  variant ScxmlError::InvalidStateKind, previously in file /baseline/src/error.rs:24\n'"$tail"
  local row=$'| Callers of `ScxmlError::InvalidStateKind` | a | b | c |'
  local line=$'## [Unreleased]\n\n### Breaking\n\n- `ScxmlError::InvalidStateKind` is gone.\n\n## [0.2.3] - 2026-01-01'
  case_ pass "a break with a row and a line passes" "OK: each of the 1 break(s)" "$one" "$row" "$line"
  case_ pass "an empty Unreleased section is passed over" "OK: each of the 1 break(s)" "$one" "$row" \
    $'## [Unreleased]\n\n## [0.3.0] - 2026-02-02\n\n### Breaking\n\n- `ScxmlError::InvalidStateKind` is gone.\n\n## [0.2.3] - 2026-01-01'
  case_ fail "a break with no row fails" "no row: enum_variant_missing ScxmlError::InvalidStateKind" "$one" $'| Callers of `ScxmlError::Other` | a | b | c |' "$line"
  case_ fail "a break with a row and no changelog line fails" "no changelog line: enum_variant_missing ScxmlError::InvalidStateKind" "$one" "$row" \
    $'## [Unreleased]\n\n### Added\n\n- `ScxmlError::InvalidStateKind` is gone.\n\n## [0.2.3] - 2026-01-01\n\n### Breaking\n\n- `ScxmlError::InvalidStateKind` is gone.'
  case_ fail "a build fault fails" "a build fault" $'    Building scxml v0.3.0 (current)\nerror[E0433]: failed to resolve: use of undeclared crate' "$row" "$line"
  case_ skip "a baseline that cannot be resolved is skipped" "skipped: the baseline" \
    $'    Building scxml v0.3.0 (current)\n       Built [   1.5s] (current)\n     Parsing scxml v0.3.0 (current)\n      Parsed [   0.1s] (current)\nerror: failed to select a version for the requirement `x = "^0.2.6"`\n  version 0.2.19 is too new (published 3 days ago, minimum age 7 days)\nerror: aborting due to failure to run \'cargo update\' for crate scxml v0.2.3' "$row" "$line"
  case_ pass "no break passes" "OK: each of the 0 break(s)" "$head"$'\n     Summary no semver update required' "$row" "$line"
  case_ fail "a lint the check cannot read fails" "a lint this check cannot read" \
    "$head"$'\n\n--- failure trait_method_added: a description ---\n\nFailed in:\n  trait Thing gains a method\n'"$tail" "$row" "$line"
  case_ fail "an item line in a form the check cannot read fails" "refused: enum_variant_missing: ScxmlError gone" \
    "$head"$'\n\n--- failure enum_variant_missing: a description ---\n\nFailed in:\n  ScxmlError gone\n'"$tail" "$row" "$line"
  case_ pass "an archived type covers its members" "OK: each of the 1 break(s)" \
    "$head"$'\n\n--- failure constructible_struct_adds_field: a description ---\n\nFailed in:\n  field ArchivedState.invokes in /work/src/model/state.rs:54\n'"$tail" \
    $'| Readers of `ArchivedState` | a | b | c |' $'## [Unreleased]\n\n### Changed\n\n- Every archived type, `ArchivedState` among them, changes layout.'
  case_ fail "a member name alone does not cover a break" "no row: struct_pub_field_missing ResolvedState::on_entry" \
    "$head"$'\n\n--- failure struct_pub_field_missing: a description ---\n\nFailed in:\n  field on_entry of struct ResolvedState, previously in file /b/src/resolve.rs:99\n'"$tail" \
    $'| Callers that read `on_entry` | a | b | c |' $'## [Unreleased]\n\n### Breaking\n\n- `ResolvedState::on_entry` is gone.'
  case_ fail "a line in an older section does not count" "no changelog line: enum_variant_missing ScxmlError::InvalidStateKind" "$one" "$row" \
    $'## [Unreleased]\n\n### Breaking\n\n- something else\n\n## [0.2.3] - 2026-01-01\n\n### Breaking\n\n- `ScxmlError::InvalidStateKind` is gone.'
  # CI sets CARGO_TERM_COLOR=always, so the tool's report arrives with colour codes around its words.
  case_ pass "a report in colour is read as the same report" "break: auto_trait_impl_removed ScxmlError" \
    $'\e[1m\e[32m    Checking\e[0m scxml v0.2.3 -> v0.3.0'$'\n\n'"--- failure auto_trait_impl_removed: a description ---"$'\n\nDescription:\nWhat the lint finds.\n\nFailed in:\n  type ScxmlError is no longer UnwindSafe, in /work/src/x.rs:1\n\n\e[1m\e[32m     Summary\e[0m semver requires new major version: 1 major and 0 minor checks failed' \
    $'# Migrating\n\n## Area\n\n| Who | 0.2.3 | 0.3.0 | What to do |\n|---|---|---|---|\n| Callers of `ScxmlError` | old | new | change it |' \
    $'# Changelog\n\n## [Unreleased]\n\n### Breaking\n\n- Callers of `ScxmlError` changed; see the migration page.\n\n## [0.2.3] - 2026-01-01\n\n### Breaking\n\n- nothing'
  case_ fail "a missing page fails, and every break is still listed" "MIGRATION.md cannot be read" "$one" - "$line"
  case_ fail "a feature named without the word feature fails" "no row: feature_missing flatten" \
    "$head"$'\n\n--- failure feature_missing: a description ---\n\nFailed in:\n  feature flatten in the package\'s Cargo.toml\n'"$tail" \
    $'| Callers of `flatten` | a | b | c |' $'## [Unreleased]\n\n### Breaking\n\n- The feature `flatten` is gone.'
  case_ fail "a default feature named without the word feature fails" "no row: feature_not_enabled_by_default json" \
    "$head"$'\n\n--- failure feature_not_enabled_by_default: a description ---\n\nFailed in:\n  feature json in the package\'s Cargo.toml\n'"$tail" \
    $'| Callers of `json` | a | b | c |' $'## [Unreleased]\n\n### Breaking\n\n- `json` is no longer a default feature.'
  find "$dir" -mindepth 1 -delete
  rmdir "$dir"
  echo "$n cases, $failures failed"
  [[ $failures -eq 0 ]]
}

[[ $# -eq 0 ]] && { echo "usage: $0 [--report <file>] --page <file> --changelog <file> | --self-test" >&2; exit 2; }
while [[ $# -gt 0 ]]; do
  case "$1" in
    --report) report=$2; shift 2 ;;
    --page) page=$2; shift 2 ;;
    --changelog) changelog=$2; shift 2 ;;
    --baseline) baseline=$2; shift 2 ;;
    --self-test) self_test; exit $? ;;
    *) echo "unknown argument: $1" >&2; exit 2 ;;
  esac
done

if [[ -n "$report" ]]; then
  [[ -f "$report" ]] || { echo "refused: the report $report does not exist"; exit 1; }
  check "$report" "-"
else
  run
fi
