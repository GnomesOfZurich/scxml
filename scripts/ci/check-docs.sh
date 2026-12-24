#!/usr/bin/env bash
#
# Checks of the documents against the tree. The documents are README.md,
# CHANGELOG.md, MIGRATION.md, ROADMAP.md, SECURITY.md, AGENTS.md,
# CONTRIBUTING.md, CODE_OF_CONDUCT.md, examples/README.md, demo/README.md,
# every Markdown file under docs/ and .github/PULL_REQUEST_TEMPLATE.md, each
# where it exists. The script runs no cargo and reads no network.
#
# The checks:
#   - no document holds an em dash (U+2014);
#   - every relative Markdown link of a document (one without a scheme, not
#     an anchor of its own page) names a file or folder of the tree;
#   - the npm section of MIGRATION.md (its "## " heading that names npm)
#     names every export of the 0.2.3 npm package (NPM_023 below), and the
#     0.2.3 cell of each of its `| npm |` rows calls no function, written
#     `name(`, that is not one of those exports;
#   - the newest section of CHANGELOG.md (an empty Unreleased one passed over) holds a "### Breaking" list, and
#     each of its "### " headings is one of Breaking, Security, Fixed,
#     Changed, Added and Removed;
#   - README.md states no literal count of tests;
#   - every feature a document names in a --features argument, in a
#     `features = [..]` list or in the table under README's "## Feature
#     flags" is a feature of Cargo.toml or wasm/Cargo.toml;
#   - every `cargo test --test <name>` and `cargo bench --bench <name>` in a
#     document names a target of Cargo.toml or a file under tests/ or
#     benches/;
#   - every test docs/conformance.md names, as `<file>::<name>`, is a function
#     of tests/<file>.rs or of a file under tests/<file>/;
#   - SECURITY.md names every entry point of ENTRY_POINTS below, each of
#     which takes outside text or bytes, each by its whole name, and src/
#     declares each as a pub fn of its own module or type;
#   - ROADMAP.md holds no "Considered and deferred" or "IR follow-ups"
#     heading and no "Revisit" line;
#   - AGENTS.md states the rule on `non_exhaustive`;
#   - every `name()` under demo/README.md's "## How it works", in its
#     diagram, table or text, is an export of the bindings, a `js_name` in
#     wasm/src/ outside an `extern "C"` block of imports.
#
# It prints "OK: ..." when every check passes, and otherwise one line
# `refused: <file>:<line>: <reason>` per finding, every finding before it
# exits non-zero.
#
# Usage:
#   scripts/ci/check-docs.sh [--root <dir>]
#   scripts/ci/check-docs.sh --self-test

set -u

ROOT=.

# The 14 functions the npm package of 0.2.3 exported (the functions its
# published scxml.d.ts declares; a CI checkout holds no tags, so they are
# written here). 0.2.3 was built without the feature xstate, so its package
# had no parseXstate and no toXstate, though src/wasm.rs at the tag v0.2.3
# defines both behind that feature.
NPM_023="parseXml parseJson validate toDot toMermaid toXml flatten resolve xmlToDot validateAll simulateStep availableEvents diff xmlDiff"

# The entry points that take outside text or bytes, as SECURITY.md names them.
ENTRY_POINTS="sanitize::parse_untrusted sanitize::parse_json_untrusted xstate::parse_xstate_untrusted sanitize::check sanitize::check_draft sanitize::check_input_bytes ResolvedChart::from_json ResolvedChart::from_json_with from_archived_bytes from_archived_bytes_with from_archived_resolved_bytes from_archived_resolved_bytes_with Machine::try_new Machine::try_new_with codegen::generate"

CHANGE_KINDS="Breaking Security Fixed Changed Added Removed"

docs() {
  local f
  for f in README.md CHANGELOG.md MIGRATION.md ROADMAP.md SECURITY.md AGENTS.md CONTRIBUTING.md \
    CODE_OF_CONDUCT.md examples/README.md demo/README.md .github/PULL_REQUEST_TEMPLATE.md; do
    [ -f "$ROOT/$f" ] && echo "$f"
  done
  if [ -d "$ROOT/docs" ]; then
    (cd "$ROOT" && find docs -name '*.md' -type f | LC_ALL=C sort)
  fi
}

# The lines of a document outside fenced code blocks, as "<line>\t<text>".
prose() {
  awk '/^[[:space:]]*```/ { fence = !fence; next } !fence { print NR "\t" $0 }' "$ROOT/$1"
}

check_em_dash() {
  local f
  for f in $(docs); do
    LC_ALL=C grep -n $'\xe2\x80\x94' "$ROOT/$f" | cut -d: -f1 | while read -r n; do
      echo "refused: $f:$n: an em dash"
    done
  done
}

check_links() {
  local f dir n target path
  for f in $(docs); do
    dir=$(dirname "$f")
    prose "$f" | awk -F'\t' '{
        line = $2; gsub(/`[^`]*`/, "", line)
        while (match(line, /\]\([^)[:space:]]+/)) {
          print $1 "\t" substr(line, RSTART + 2, RLENGTH - 2); line = substr(line, RSTART + RLENGTH)
        }
        if (match($2, /^\[[^]]+\]:[[:space:]]+[^[:space:]]+/)) {
          t = substr($2, RSTART, RLENGTH); sub(/^\[[^]]+\]:[[:space:]]+/, "", t); print $1 "\t" t
        }
      }' | while IFS=$'\t' read -r n target; do
      case "$target" in
        '#'*) continue ;;
      esac
      if printf '%s' "$target" | grep -qE '^[A-Za-z][A-Za-z0-9+.-]*:'; then continue; fi
      path=${target%%#*}; path=${path%%\?*}
      [ -n "$path" ] || continue
      case "$path" in
        /*) path="$ROOT$path" ;;
        *) path="$ROOT/$dir/$path" ;;
      esac
      [ -e "$path" ] || echo "refused: $f:$n: the link $target names no file of the tree"
    done
  done
}

check_npm_names() {
  local page="$ROOT/MIGRATION.md" name start section
  if [ ! -f "$page" ]; then
    echo "refused: MIGRATION.md:1: there is no migration page"
    return
  fi
  start=$(grep -nE '^## .*npm' "$page" | head -n 1 | cut -d: -f1)
  if [ -z "$start" ]; then
    echo "refused: MIGRATION.md:1: no section of the migration page names the npm package"
    return
  fi
  section=$(awk -v s="$start" 'NR == s { print; next } NR > s && /^## / { exit } NR > s { print }' "$page")
  for name in $NPM_023; do
    printf '%s\n' "$section" | grep -qE "\`$name(\\(|\`)" ||
      echo "refused: MIGRATION.md:$start: the npm section does not name the 0.2.3 export \`$name\`"
  done
  # The 0.2.3 cell is the third field of a row split at "|"; no npm row
  # holds a "|" inside a cell.
  awk -v s="$start" 'NR > s && /^## / { exit }
    NR > s && /^\| *npm *\|/ { split($0, f, "|"); cell = f[3]
      while (match(cell, /`[A-Za-z_][A-Za-z0-9_]*\(/)) {
        print NR "\t" substr(cell, RSTART + 1, RLENGTH - 2); cell = substr(cell, RSTART + RLENGTH)
      } }' "$page" | while IFS=$'\t' read -r n name; do
    case " $NPM_023 " in
      *" $name "*) ;;
      *) echo "refused: MIGRATION.md:$n: the 0.2.3 column names \`$name\`, which the 0.2.3 npm package did not export" ;;
    esac
  done
}

# The line of the newest "## [" section, an Unreleased one with no text under
# it passed over.
newest_section() {
  awk '/^## \[/ { if ($0 == "## [Unreleased]" && !held) { held = NR; next } print NR; found = 1; exit }
    held && NF { print held; found = 1; exit }
    END { if (!found && held) print held }' "$ROOT/CHANGELOG.md"
}

# The "### " headings of the newest section, as "<line>\t<heading>".
newest_headings() {
  awk -v s="$(newest_section)" 'NR <= s { next } /^## \[/ { exit } /^### / { h = $0; sub(/^### +/, "", h); print NR "\t" h }' "$ROOT/CHANGELOG.md"
}

check_changelog_breaking() {
  local log="$ROOT/CHANGELOG.md" first
  [ -f "$log" ] || { echo "refused: CHANGELOG.md:1: there is no changelog"; return; }
  first=$(newest_section)
  [ -n "$first" ] || { echo "refused: CHANGELOG.md:1: the changelog has no section"; return; }
  newest_headings | cut -f2 | grep -qx 'Breaking' ||
    echo "refused: CHANGELOG.md:$first: the newest section has no Breaking list"
}

check_changelog_kinds() {
  local n heading kind ok
  [ -f "$ROOT/CHANGELOG.md" ] || return
  newest_headings | while IFS=$'\t' read -r n heading; do
    ok=0
    for kind in $CHANGE_KINDS; do [ "$heading" = "$kind" ] && ok=1; done
    [ $ok -eq 1 ] || echo "refused: CHANGELOG.md:$n: the heading \"$heading\" is not a kind of change ($CHANGE_KINDS)"
  done
}

check_test_counts() {
  [ -f "$ROOT/README.md" ] || return
  grep -nE '(^|[^A-Za-z0-9.])[0-9][0-9,]* (doc-)?tests([^A-Za-z]|$)' "$ROOT/README.md" | cut -d: -f1 | while read -r n; do
    echo "refused: README.md:$n: a literal count of tests"
  done
}

known_features() {
  local m
  for m in Cargo.toml wasm/Cargo.toml; do
    [ -f "$ROOT/$m" ] || continue
    awk '/^\[/ { in_f = ($0 == "[features]"); next }
         in_f && /^[A-Za-z0-9_-]+[[:space:]]*=/ { sub(/[[:space:]]*=.*/, ""); print }' "$ROOT/$m"
  done
}

check_features() {
  local known f n name
  known=" $(known_features | tr '\n' ' ') "
  for f in $(docs); do
    {
      grep -nE -- '--features' "$ROOT/$f" | while IFS=: read -r n rest; do
        printf '%s\n' "$rest" | grep -oE -- "--features[= ]+[\"']?[A-Za-z0-9_,/:-]+" |
          sed -E "s/^--features[= ]+[\"']?//" | tr ',' '\n' | sed "s/^/$n\t/"
      done
      grep -nE 'features *= *\[' "$ROOT/$f" | while IFS=: read -r n rest; do
        printf '%s\n' "$rest" | sed -E 's/.*features *= *\[([^]]*)\].*/\1/' | grep -oE '"[^"]+"' | tr -d '"' | sed "s/^/$n\t/"
      done
      if [ "$f" = README.md ]; then
        awk '/^## / { in_t = ($0 ~ /^## Feature flags/); next }
             in_t && /^\| *`[^`]+` *\|/ { s = $0; sub(/^\| *`/, "", s); sub(/`.*/, "", s); print NR "\t" s }' "$ROOT/$f"
      fi
    } | while IFS=$'\t' read -r n name; do
      case "$name" in */* | dep:*) continue ;; esac
      case "$known" in *" $name "*) ;; *) echo "refused: $f:$n: the feature $name is not a feature of Cargo.toml or wasm/Cargo.toml" ;; esac
    done
  done
}

known_targets() {
  [ -f "$ROOT/Cargo.toml" ] && awk '/^\[\[(test|bench)\]\]/ { t = 1; next } /^\[/ { t = 0 }
    t && /^name *= *"/ { s = $0; sub(/^name *= *"/, "", s); sub(/".*/, "", s); print s }' "$ROOT/Cargo.toml"
}

check_targets() {
  local known f n kind name
  known=" $(known_targets | tr '\n' ' ') "
  for f in $(docs); do
    grep -nE 'cargo .*--(test|bench)[ =][A-Za-z0-9_-]+' "$ROOT/$f" | while IFS=: read -r n rest; do
      printf '%s\n' "$rest" | grep -oE -- '--(test|bench)[ =][A-Za-z0-9_-]+' | sed "s/^/$n /"
    done | while read -r n kind name; do
      case "$kind" in *=*) name=${kind#*=}; kind=${kind%%=*} ;; esac
      case "$known" in *" $name "*) continue ;; esac
      if [ "$kind" = --test ]; then
        [ -f "$ROOT/tests/$name.rs" ] || [ -f "$ROOT/tests/$name/main.rs" ] && continue
      else
        [ -f "$ROOT/benches/$name.rs" ] || [ -f "$ROOT/benches/$name/main.rs" ] && continue
      fi
      echo "refused: $f:$n: $kind $name names no target and no file of the tree"
    done
  done
}

check_security_names() {
  local page="$ROOT/SECURITY.md" e
  [ -f "$page" ] || { echo "refused: SECURITY.md:1: there is no security policy"; return; }
  # A name counts only whole, closed by a backtick or an opening
  # parenthesis, so `sanitize::check` is not found in `sanitize::check_draft`.
  for e in $ENTRY_POINTS; do
    grep -qF -e "\`$e\`" -e "\`$e(" "$page" || echo "refused: SECURITY.md:1: the untrusted entry point \`$e\` is not named"
  done
}

# Every pub fn under src/ by the names the entry point list uses: a function
# at the top of src/lib.rs by its bare name, a function at the top of any
# other file by each module of its path (src/parse/sanitize.rs gives
# parse::<name> and sanitize::<name>), and a method of a top-level impl
# block by its type (Machine::<name>).
declared_entry_points() {
  local f rel
  find "$ROOT/src" -name '*.rs' -type f 2>/dev/null | sort | while read -r f; do
    rel=${f#"$ROOT/src/"}
    awk -v rel="$rel" '
      function fn_name(s) {
        sub(/^ *pub (const |async |unsafe )*fn /, "", s); sub(/[<(].*/, "", s); return s
      }
      BEGIN {
        n = split(rel, parts, "/"); sub(/\.rs$/, "", parts[n]); mods = ""
        for (i = 1; i <= n; i++) if (!(i == n && (parts[i] == "mod" || parts[i] == "lib"))) mods = mods " " parts[i]
        nmods = split(mods, mod, " ")
      }
      /^impl[ <]/ {
        t = $0; sub(/^impl/, "", t); gsub(/->/, "", t)
        if (substr(t, 1, 1) == "<") {
          d = 0
          for (i = 1; i <= length(t); i++) {
            c = substr(t, i, 1)
            if (c == "<") d++
            else if (c == ">") { d--; if (d == 0) { t = substr(t, i + 1); break } }
          }
        }
        if (index(t, " for ")) t = substr(t, index(t, " for ") + 5)
        sub(/^[ \t]+/, "", t); match(t, /^[A-Za-z0-9_:]+/); t = substr(t, 1, RLENGTH); sub(/.*::/, "", t)
        if ($0 !~ /\}[ \t]*$/) ty = t
        next
      }
      /^}/ { ty = ""; next }
      ty != "" && /^    pub (const |async |unsafe )*fn [A-Za-z_][A-Za-z0-9_]*[<(]/ { print ty "::" fn_name($0); next }
      ty == "" && /^pub (const |async |unsafe )*fn [A-Za-z_][A-Za-z0-9_]*[<(]/ {
        name = fn_name($0)
        if (rel == "lib.rs") print name
        for (i = 1; i <= nmods; i++) print mod[i] "::" name
      }' "$f"
  done
}

# Each entry point must be declared under its own module or type, so a
# rename fails here even where another module or type keeps a function of
# the old name (`check` and `try_new` are declared three times each).
check_entry_points_declared() {
  local e n declared
  declared=" $(declared_entry_points | tr '\n' ' ') "
  for e in $ENTRY_POINTS; do
    case "$declared" in *" $e "*) continue ;; esac
    n=$(grep -nF -e "\`$e\`" -e "\`$e(" "$ROOT/SECURITY.md" 2>/dev/null | head -n 1 | cut -d: -f1)
    echo "refused: SECURITY.md:${n:-1}: the entry point $e is declared nowhere under src/ as a pub fn of its module or type"
  done
}

check_roadmap() {
  [ -f "$ROOT/ROADMAP.md" ] || return
  grep -nE '^#+ +(Considered and deferred|IR follow-ups)|\bRevisit\b' "$ROOT/ROADMAP.md" | cut -d: -f1 | while read -r n; do
    echo "refused: ROADMAP.md:$n: a deferred heading or a revisit line"
  done
}

check_agents_rule() {
  [ -f "$ROOT/AGENTS.md" ] || { echo "refused: AGENTS.md:1: there is no AGENTS.md"; return; }
  grep -q 'non_exhaustive' "$ROOT/AGENTS.md" || echo "refused: AGENTS.md:1: no rule on non_exhaustive"
}

check_demo_exports() {
  local page="$ROOT/demo/README.md" known n name
  [ -f "$page" ] || return
  # The js_name of every item outside an `extern "C"` block: the names
  # inside one are JavaScript functions the bindings import (JSON.parse),
  # not exports.
  known=" $(cat "$ROOT"/wasm/src/*.rs 2>/dev/null | awk '/^(pub )?extern "C" *\{/ { ext = 1; next } ext && /^}/ { ext = 0; next } !ext' |
    grep -oE 'js_name *= *"?[A-Za-z_][A-Za-z0-9_]*' | sed -E 's/js_name *= *"?//' | tr '\n' ' ') "
  awk '/^## / { in_s = ($0 ~ /^## How it works/); next }
       in_s { line = $0
         while (match(line, /[A-Za-z_][A-Za-z0-9_]*\(\)/)) {
           print NR "\t" substr(line, RSTART, RLENGTH - 2); line = substr(line, RSTART + RLENGTH)
         } }' "$page" | while IFS=$'\t' read -r n name; do
    case "$known" in *" $name "*) ;; *) echo "refused: demo/README.md:$n: $name() is not an export of the bindings" ;; esac
  done
}

run_checks() {
  check_em_dash
  check_links
  check_npm_names
  check_changelog_breaking
  check_changelog_kinds
  check_test_counts
  check_features
  check_targets
  check_conformance_tests
  check_security_names
  check_entry_points_declared
  check_roadmap
  check_agents_rule
  check_demo_exports
}

# ---- the self-test: a small tree whose documents agree with it, and one
# change per case that a check must refuse

check_conformance_tests() {
  local page=docs/conformance.md n file name
  [ -f "$ROOT/$page" ] || return
  awk '{ line = $0
      while (match(line, /`[a-z0-9_]+::[a-z0-9_]+`/)) {
        cited = substr(line, RSTART + 1, RLENGTH - 2); sub(/::/, "\t", cited)
        print NR "\t" cited; line = substr(line, RSTART + RLENGTH)
      } }' "$ROOT/$page" | while IFS=$'\t' read -r n file name; do
    grep -rqsE "fn $name\(" "$ROOT/tests/$file.rs" "$ROOT/tests/$file" ||
      echo "refused: $page:$n: $file::$name is no function of tests/$file.rs"
  done
}

fixture() {
  local d=$1 e name
  mkdir -p "$d/src" "$d/tests" "$d/benches" "$d/wasm/src" "$d/demo" "$d/examples"
  printf '[package]\nname = "x"\n\n[features]\ndefault = ["xml"]\nxml = []\ninterpret = []\n\n[[bench]]\nname = "statechart"\nharness = false\n' > "$d/Cargo.toml"
  printf '[package]\nname = "x-wasm"\n\n[features]\nxstate = []\n' > "$d/wasm/Cargo.toml"
  printf '#[wasm_bindgen]\nextern "C" {\n    #[wasm_bindgen(js_namespace = JSON, js_name = parse, catch)]\n    fn json_parse(text: &str) -> Result<JsValue, JsValue>;\n}\n\n#[wasm_bindgen(js_name = fromXml)]\npub fn from_xml() {}\n#[wasm_bindgen(js_name = toDot)]\npub fn to_dot() {}\n' > "$d/wasm/src/lib.rs"
  : > "$d/src/lib.rs"
  # Each entry point where its qualifier puts it: a bare name in lib.rs, a
  # module's function in src/<module>.rs, a type's method in an impl block.
  for e in $ENTRY_POINTS; do
    name=${e##*::}
    case "$e" in
      *::*) q=${e%::*} ;;
      *) q= ;;
    esac
    case "$q" in
      "") printf 'pub fn %s() {}\n' "$name" >> "$d/src/lib.rs" ;;
      [A-Z]*) printf 'impl %s {\n    pub fn %s() {}\n}\n' "$q" "$name" >> "$d/src/types.rs" ;;
      *) printf 'pub fn %s() {}\n' "$name" >> "$d/src/$q.rs" ;;
    esac
  done
  printf 'fn every_example_parses() {}\n' > "$d/tests/examples.rs"
  mkdir -p "$d/docs"
  printf '# Conformance\n\n| 3.1 | One | `examples::every_example_parses` |\n' > "$d/docs/conformance.md"
  : > "$d/benches/statechart.rs"
  printf '# x: a crate\n\nSee [the migration page](MIGRATION.md) and [examples](examples/README.md#top).\n\n## Feature flags\n\n| Feature | Default |\n|---|---|\n| `xml` | yes |\n| `interpret` | no |\n\n```bash\ncargo test --test examples --features interpret\ncargo bench --bench statechart\n```\n' > "$d/README.md"
  printf '# Examples\n\nBack to [the README](../README.md).\n' > "$d/examples/README.md"
  printf '# Changelog\n\n## [Unreleased]\n\n### Breaking\n\n- A change.\n\n### Added\n\n- An item.\n\n## [0.1.0] - 2020-01-01\n\n### Build\n\n- An old heading.\n' > "$d/CHANGELOG.md"
  {
    printf '# Migration\n\n## The npm package\n\n| Who | 0.2.3 | 0.3.0 | What to do |\n|---|---|---|---|\n'
    for name in $NPM_023; do printf '| npm | `%s` | a method | call it |\n' "$name"; done
  } > "$d/MIGRATION.md"
  {
    printf '# Security\n\n'
    for e in $ENTRY_POINTS; do printf -- '- `%s`\n' "$e"; done
  } > "$d/SECURITY.md"
  printf '# Roadmap\n\n## Known limitations\n\n- One.\n' > "$d/ROADMAP.md"
  printf '# Agents\n\nNo public type carries `#[non_exhaustive]`.\n' > "$d/AGENTS.md"
  printf '# Demo\n\n## How it works\n\n```text\nChart.fromXml() --> toDot()\n```\n' > "$d/demo/README.md"
}

drop_line() { grep -v -- "$2" "$1" > "$1.tmp"; mv "$1.tmp" "$1"; }

mutate() {
  local d=$1
  case "$2" in
    "an em dash in a document") printf 'One \xe2\x80\x94 two.\n' >> "$d/README.md" ;;
    "a relative link to a missing file") printf 'See [this](docs/missing.md).\n' >> "$d/README.md" ;;
    "an export of 0.2.3 the npm migration table does not name") drop_line "$d/MIGRATION.md" '`xmlDiff`' ;;
    "a 0.2.3 cell naming a function the 0.2.3 package did not export") printf '| npm | `toXstate(json)` | `chart.toXstate()` | call it |\n' >> "$d/MIGRATION.md" ;;
    "a newest changelog section without a Breaking list") drop_line "$d/CHANGELOG.md" '^### Breaking' ;;
    "an empty Unreleased section above the newest release") awk '{ print } /^## \[Unreleased\]/ { print ""; print "## [0.2.0] - 2020-02-02" }' "$d/CHANGELOG.md" > "$d/c.tmp" && mv "$d/c.tmp" "$d/CHANGELOG.md" ;;
    "a release without a Breaking list under an empty Unreleased section") awk '/^### Breaking/ { next } { print } /^## \[Unreleased\]/ { print ""; print "## [0.2.0] - 2020-02-02" }' "$d/CHANGELOG.md" > "$d/c.tmp" && mv "$d/c.tmp" "$d/CHANGELOG.md" ;;
    "a changelog heading that is not a kind of change") awk '{ print } /^- An item\./ { print ""; print "### Stability" }' "$d/CHANGELOG.md" > "$d/c.tmp" && mv "$d/c.tmp" "$d/CHANGELOG.md" ;;
    "a literal test count in the README") printf 'It runs 174 tests.\n' >> "$d/README.md" ;;
    "a removed feature named in a document") printf '```bash\ncargo add x --features wasm\n```\n' >> "$d/README.md" ;;
    "a command naming a test file that does not exist") printf '```bash\ncargo test --test nowhere\n```\n' >> "$d/README.md" ;;
    "a conformance row naming a test that does not exist") printf '| 3.2 | One | `examples::nowhere` |\n' >> "$d/docs/conformance.md" ;;
    "an untrusted entry point SECURITY.md does not name") drop_line "$d/SECURITY.md" 'check_draft' ;;
    "an entry point named only as the start of a longer name") drop_line "$d/SECURITY.md" '`sanitize::check`' ;;
    "an entry point of the list that src does not declare") drop_line "$d/src/sanitize.rs" 'pub fn check_draft' ;;
    "a method declared only on another type") drop_line "$d/src/types.rs" 'pub fn try_new()' && printf 'impl Simulator {\n    pub fn try_new() {}\n}\n' >> "$d/src/types.rs" ;;
    "a function declared only in another module") drop_line "$d/src/sanitize.rs" 'pub fn check()' && printf 'pub fn check() {}\n' >> "$d/src/resolve.rs" ;;
    "a deferred heading or revisit line in the roadmap") printf '## Considered and deferred\n\n- Something. Revisit later.\n' >> "$d/ROADMAP.md" ;;
    "an AGENTS.md without the rule on non_exhaustive") printf '# Agents\n\nNo rule here.\n' > "$d/AGENTS.md" ;;
    "a demo README naming an export the bindings do not have") awk '{ print } /^Chart\.fromXml/ { print "Chart.toNothing()" }' "$d/demo/README.md" > "$d/c.tmp" && mv "$d/c.tmp" "$d/demo/README.md" ;;
    "a demo README table naming an export the bindings do not have") printf '\n| Call | Feeds |\n|---|---|\n| `toNothing()` | nothing |\n' >> "$d/demo/README.md" ;;
    "a demo README naming a JavaScript function the bindings import") awk '{ print } /^Chart\.fromXml/ { print "JSON.parse()" }' "$d/demo/README.md" > "$d/c.tmp" && mv "$d/c.tmp" "$d/demo/README.md" ;;
    "documents that agree with their tree") ;;
  esac
}

# Each case: its name, then the text its refusal must hold ("" for the
# passing case).
CASES=(
  "an em dash in a document|an em dash"
  "a relative link to a missing file|names no file of the tree"
  "an export of 0.2.3 the npm migration table does not name|does not name the 0.2.3 export \`xmlDiff\`"
  "a 0.2.3 cell naming a function the 0.2.3 package did not export|the 0.2.3 column names \`toXstate\`"
  "a newest changelog section without a Breaking list|has no Breaking list"
  "an empty Unreleased section above the newest release|"
  "a release without a Breaking list under an empty Unreleased section|has no Breaking list"
  "a changelog heading that is not a kind of change|\"Stability\" is not a kind of change"
  "a literal test count in the README|a literal count of tests"
  "a removed feature named in a document|the feature wasm is not a feature"
  "a command naming a test file that does not exist|--test nowhere names no target"
  "a conformance row naming a test that does not exist|examples::nowhere is no function"
  "an untrusted entry point SECURITY.md does not name|\`sanitize::check_draft\` is not named"
  "an entry point named only as the start of a longer name|\`sanitize::check\` is not named"
  "an entry point of the list that src does not declare|sanitize::check_draft is declared nowhere"
  "a method declared only on another type|Machine::try_new is declared nowhere"
  "a function declared only in another module|sanitize::check is declared nowhere"
  "a deferred heading or revisit line in the roadmap|a deferred heading or a revisit line"
  "an AGENTS.md without the rule on non_exhaustive|no rule on non_exhaustive"
  "a demo README naming an export the bindings do not have|toNothing() is not an export"
  "a demo README table naming an export the bindings do not have|toNothing() is not an export"
  "a demo README naming a JavaScript function the bindings import|parse() is not an export"
  "documents that agree with their tree|"
)

self_test() {
  local entry name want tmp out rc failed=0
  for entry in "${CASES[@]}"; do
    name=${entry%%|*}; want=${entry#*|}
    tmp=$(mktemp -d "${TMPDIR:-/tmp}/check-docs.XXXXXX")
    fixture "$tmp"
    mutate "$tmp" "$name"
    out=$(bash "$0" --root "$tmp" 2>&1); rc=$?
    rm -rf "${tmp:?}"
    if [ -z "$want" ]; then
      if [ $rc -eq 0 ]; then echo "ok   $name (pass)"; else echo "FAIL $name: refused a tree whose documents agree with it: $out"; failed=1; fi
    elif [ $rc -ne 0 ] && printf '%s\n' "$out" | grep -qF -- "$want"; then
      echo "ok   $name (fail)"
    else
      echo "FAIL $name: expected a refusal holding \"$want\", got (status $rc): $out"; failed=1
    fi
  done
  return $failed
}

case "${1:-}" in
  --self-test) self_test; exit $? ;;
  --root) ROOT=${2:?--root needs a directory} ;;
  "") ;;
  *) echo "usage: scripts/ci/check-docs.sh [--root <dir>] | --self-test"; exit 2 ;;
esac

findings=$(run_checks)
if [ -n "$findings" ]; then
  printf '%s\n' "$findings"
  exit 1
fi
echo "OK: the documents agree with the tree"
