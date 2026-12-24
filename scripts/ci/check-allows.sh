#!/usr/bin/env bash
#
# No lint suppression. The repository's rule is that a warning is fixed, not
# silenced; this check holds it in every place a build takes one from:
#   - any `allow` or `expect` lint attribute (`#[allow(..)]`,
#     `#![allow(..)]`, `#[expect(..)]`, or either inside a `cfg_attr`) in a
#     .rs file under src/, wasm/src/ or lsp/src/ (the library, the
#     bindings and the language server),
#     outside comments and string literals (raw and raw byte strings
#     included), unless the line is listed in ADMITTED below with the reason
#     it cannot be fixed;
#   - a lint set to "allow" or "expect" in the [lints.*] or
#     [workspace.lints.*] tables of Cargo.toml or the [lints.*] tables of
#     wasm/Cargo.toml and lsp/Cargo.toml, as a string or as a table with a level (a member's
#     `[lints] workspace = true` takes the workspace's table and is no
#     suppression);
#   - rustflags or rustdocflags in .cargo/config.toml (any table, string or
#     list) that carry -A, --allow or --cap-lints, and such a flag in the
#     [env] table's RUSTFLAGS or RUSTDOCFLAGS;
#   - in every tracked .sh file under scripts/, read line by line with its
#     quotes (the body of a heredoc is read as lines too, since it becomes a
#     script that runs): an assignment of RUSTFLAGS, RUSTDOCFLAGS or
#     CARGO_ENCODED_RUSTFLAGS whose name stands outside any quoted string
#     (alone, after export, local, declare, typeset, readonly or env, or
#     before a command on the same line) and whose value as written, its
#     quoted parts included, carries -A, --allow or --cap-lints; and
#     --cap-lints as a word outside any quoted string. Text inside a quoted
#     string is data, never an assignment or a command line, so a table of
#     cases that quotes such a line passes;
#   - in every tracked .py file under scripts/, an assignment to a subscript
#     keyed by one of those three names (os.environ["RUSTFLAGS"] = ...)
#     whose value is a string literal that carries such a flag.
# The reading follows no value built from a variable or a command, no
# quoted string that runs over several lines, and no environment mapping
# built any other way (a dict literal, a keyword argument, update()). The
# workflows' env and run lines are read by scripts/ci/check-workflows.sh.
# Outside a git work tree (the self-test's folders), every .sh and .py file
# under scripts/ is read. Needs python3 (tomllib); fails without it.
#
# Usage:
#   scripts/ci/check-allows.sh [--root <dir>]
#   scripts/ci/check-allows.sh --self-test

set -u

# "<file under the root>|<the line, trimmed>", one entry per admitted line.
# No line is admitted.
ADMITTED=''

root=$(cd "$(dirname "$0")/../.." && pwd)

# Print "<file>:<line>" for every lint suppression attribute in the Rust
# files given, after blanking every comment, string literal and character
# literal (line breaks kept, so line numbers stay true).
find_allows() {
  local dirs=("$root/src")
  [[ -d "$root/wasm/src" ]] && dirs+=("$root/wasm/src")
  [[ -d "$root/lsp/src" ]] && dirs+=("$root/lsp/src")
  find "${dirs[@]}" -name '*.rs' -type f -exec perl -0777 -ne '
    s{ (?<![A-Za-z0-9_])[bc]?r(\#*)".*?"\1 | "(?:\\.|[^"\\])*" | b?'"'"'(?:\\.|[^'"'"'\\])'"'"' | //[^\n]* | /\*.*?\*/ }
     { (my $m = $&) =~ s/[^\n]/ /g; $m }gsex;
    while (/\#\s*!?\s*\[\s*(?:allow|expect)\s*\(|\bcfg_attr\s*\((?:[^()]|\([^()]*\))*?\b(?:allow|expect)\s*\(/g) {
      my $line = 1 + (substr($_, 0, $-[0]) =~ tr/\n//);
      print "$ARGV:$line\n";
    }
  ' {} + | sort -t: -k1,1 -k2,2n
}

# Print "<file>: <suppression>" for every suppression in the manifests' lint
# tables, in the cargo configuration files and in the scripts; exit 2 when a
# file cannot be read.
find_config_suppressions() {
  python3 -I -B - "$root" << 'PY'
import ast
import codecs
import os
import re
import subprocess
import sys

try:
    import tomllib
except ImportError:
    print("python3 has no tomllib (3.11 or newer is needed)")
    sys.exit(2)

root = sys.argv[1]
FLAG = re.compile(r"(^|\s)(-A|--allow|--cap-lints)([=\s]|$|[A-Za-z])")
NAMES = ("RUSTFLAGS", "RUSTDOCFLAGS", "CARGO_ENCODED_RUSTFLAGS")
found = []
unreadable = []


def load(rel, required):
    path = os.path.join(root, rel)
    if not os.path.isfile(path):
        if required:
            unreadable.append("%s: no such file" % rel)
        return None
    try:
        with open(path, "rb") as f:
            return tomllib.load(f)
    except (OSError, tomllib.TOMLDecodeError) as err:
        unreadable.append("%s: cannot be read as TOML (%s)" % (rel, err))
        return None


def level_of(value):
    if isinstance(value, str):
        return value
    if isinstance(value, dict):
        return value.get("level")
    return None


def lint_tables(doc):
    tables = []
    if isinstance(doc.get("lints"), dict):
        tables.append(("lints", doc["lints"]))
    ws = doc.get("workspace")
    if isinstance(ws, dict) and isinstance(ws.get("lints"), dict):
        tables.append(("workspace.lints", ws["lints"]))
    return tables


for rel, required in (("Cargo.toml", True), ("wasm/Cargo.toml", False), ("lsp/Cargo.toml", False)):
    manifest = load(rel, required)
    if manifest is None:
        continue
    for where, table in lint_tables(manifest):
        for tool, lints in table.items():
            if not isinstance(lints, dict):
                continue
            for lint, value in lints.items():
                if level_of(value) in ("allow", "expect"):
                    found.append("%s: [%s.%s] %s is set to %s" % (rel, where, tool, lint, level_of(value)))


def flags_of(value):
    if isinstance(value, list):
        return " ".join(str(v) for v in value)
    return str(value)


def walk(node, path, rel):
    if isinstance(node, dict):
        for key, value in node.items():
            here = path + [key]
            if key in ("rustflags", "rustdocflags") and FLAG.search(flags_of(value)):
                found.append("%s: %s carries a flag that silences lints: %s" % (rel, ".".join(here), flags_of(value)))
            elif path[-1:] == ["env"] and key in ("RUSTFLAGS", "RUSTDOCFLAGS"):
                text = value.get("value", "") if isinstance(value, dict) else value
                if FLAG.search(flags_of(text)):
                    found.append("%s: [env] %s carries a flag that silences lints: %s" % (rel, key, flags_of(text)))
            walk(value, here, rel)


for rel in (".cargo/config.toml", ".cargo/config"):
    doc = load(rel, False)
    if doc is not None:
        walk(doc, [], rel)


def script_files():
    """The .sh and .py files under scripts/: the tracked ones in a git work tree."""
    here = os.path.realpath(root)
    try:
        top = subprocess.run(["git", "-C", root, "rev-parse", "--show-toplevel"],
                             capture_output=True, text=True, check=True).stdout.strip()
        if os.path.realpath(top) == here:
            listed = subprocess.run(["git", "-C", root, "ls-files", "-z", "--", "scripts"],
                                    capture_output=True, check=True).stdout.decode().split("\0")
            return sorted(f for f in listed if f.endswith((".sh", ".py")))
    except (OSError, subprocess.CalledProcessError):
        pass
    files = []
    for base, _, names in os.walk(os.path.join(root, "scripts")):
        for name in names:
            if name.endswith((".sh", ".py")):
                files.append(os.path.relpath(os.path.join(base, name), root))
    return sorted(files)


def shell_words(line):
    """The words and operators of one line of shell, each word a list of
    (text, quoted) parts; a comment ends the line, and a quote left open
    runs to its end."""
    out, cur, i, n = [], None, 0, len(line)

    def part(text, quoted):
        nonlocal cur
        if cur is None:
            cur = []
        if cur and not quoted and not cur[-1][1]:
            cur[-1] = (cur[-1][0] + text, False)
        else:
            cur.append((text, quoted))

    def flush():
        nonlocal cur
        if cur is not None:
            out.append(("word", cur))
            cur = None

    while i < n:
        c = line[i]
        if c in " \t":
            flush()
            i += 1
        elif c == "#" and cur is None:
            break
        elif c == "\\":
            part(line[i + 1:i + 2], True)
            i += 2
        elif c == "'":
            j = line.find("'", i + 1)
            j = n if j < 0 else j
            part(line[i + 1:j], True)
            i = j + 1
        elif c in "$\"" and line.startswith(("$'", '"'), i):
            start = i + (2 if c == "$" else 1)
            close = "'" if c == "$" else '"'
            j = start
            while j < n and line[j] != close:
                j += 2 if line[j] == "\\" else 1
            text = line[start:j]
            if c == "$":
                try:
                    text = codecs.decode(text, "unicode_escape")
                except (UnicodeDecodeError, ValueError):
                    pass
            part(text, True)
            i = j + 1
        elif line.startswith("$(", i):
            flush()
            out.append(("op", "$("))
            i += 2
        elif c in ";&|()`":
            flush()
            j = i + 1
            if c in ";&|" and line[j:j + 1] == c:
                j += 1
            out.append(("op", line[i:j]))
            i = j
        else:
            part(c, False)
            i += 1
    flush()
    return out


ASSIGNMENT = re.compile(r"([A-Za-z_][A-Za-z0-9_]*)\+?=")
CARRIES = re.compile(r"(^|[\s\x1f])(-A|--allow|--cap-lints)([=\s\x1f]|$|[A-Za-z])")
KEEP_POSITION = {"if", "then", "else", "elif", "do", "while", "until", "!", "{", "time"}
DECLARE = {"export", "local", "declare", "typeset", "readonly"}


def assignment(word):
    """(name, value) when the word is an assignment whose name is unquoted."""
    first, quoted = word[0]
    m = ASSIGNMENT.match(first)
    if quoted or not m:
        return None
    value = first[m.end():] + "".join(text for text, _ in word[1:])
    return m.group(1), value


def shell_suppressions(rel, text):
    for number, line in enumerate(text.splitlines(), 1):
        tokens = shell_words(line)
        position = "command"
        for kind, token in tokens:
            if kind == "op":
                position = "command" if token != ")" else "arguments"
                continue
            first, quoted = token[0]
            if not quoted and (first == "--cap-lints" and len(token) == 1 or first.startswith("--cap-lints=")):
                found.append("%s:%d: --cap-lints outside a quoted string: %s" % (rel, number, line.strip()))
            pair = assignment(token)
            if position in ("command", "declare", "env") and pair is not None:
                name, value = pair
                if name in NAMES and CARRIES.search(value):
                    found.append("%s:%d: %s is set with a flag that silences lints: %s" % (rel, number, name, line.strip()))
                continue
            if position in ("declare", "env") and not quoted and first.startswith("-"):
                continue
            if position == "command" and not quoted and len(token) == 1:
                if first in KEEP_POSITION:
                    continue
                if first in DECLARE:
                    position = "declare"
                    continue
                if first == "env":
                    position = "env"
                    continue
            position = "arguments" if position != "declare" else "declare"


def python_suppressions(rel, text):
    try:
        tree = ast.parse(text, filename=rel)
    except (SyntaxError, ValueError) as err:
        unreadable.append("%s: cannot be read as Python (%s)" % (rel, err))
        return
    for node in ast.walk(tree):
        if isinstance(node, ast.Assign):
            targets = node.targets
        elif isinstance(node, (ast.AugAssign, ast.AnnAssign)):
            targets = [node.target]
        else:
            continue
        value = node.value
        if not (isinstance(value, ast.Constant) and isinstance(value.value, str) and CARRIES.search(value.value)):
            continue
        for target in targets:
            key = target.slice if isinstance(target, ast.Subscript) else None
            if isinstance(key, ast.Constant) and key.value in NAMES:
                found.append("%s:%d: %s is set with a flag that silences lints" % (rel, node.lineno, key.value))


for rel in script_files():
    try:
        with open(os.path.join(root, rel), encoding="utf-8") as f:
            text = f.read()
    except (OSError, UnicodeDecodeError) as err:
        unreadable.append("%s: cannot be read (%s)" % (rel, err))
        continue
    if rel.endswith(".sh"):
        shell_suppressions(rel, text)
    else:
        python_suppressions(rel, text)

for line in unreadable + found:
    print(line)
sys.exit(2 if unreadable else (1 if found else 0))
PY
}

check() {
  local hits failed=0 file line text rel config rc
  if [[ -z "$(find "$root/src" -name '*.rs' -type f 2> /dev/null)" ]]; then
    echo "no .rs file under $root/src"
    return 1
  fi
  if ! command -v python3 > /dev/null 2>&1; then
    echo "python3 is not installed: Cargo.toml and the cargo configuration cannot be read"
    return 1
  fi
  config=$(find_config_suppressions)
  rc=$?
  if [[ $rc -ne 0 ]]; then
    while IFS= read -r line; do
      [[ -n "$line" ]] && echo "REFUSED   $line"
    done <<< "$config"
    failed=1
  fi
  hits=$(find_allows)
  while IFS=: read -r file line; do
    [[ -z "$file" ]] && continue
    rel=${file#"$root/"}
    text=$(sed -n "${line}p" "$file" | sed 's/^[[:space:]]*//; s/[[:space:]]*$//')
    if printf '%s\n' "$ADMITTED" | grep -qxF "$rel|$text"; then
      echo "admitted  $rel:$line: $text"
    else
      echo "REFUSED   $rel:$line: $text"
      failed=1
    fi
  done <<< "$hits"
  if [[ $failed -eq 0 ]]; then
    echo "OK: no lint suppression in src/, wasm/src/, lsp/src/, the manifests, the cargo configuration or the scripts beyond the admitted lines"
  fi
  return $failed
}

self_test() {
  local dir failures=0 manifest=$'[package]\nname = "x"\n'
  dir=$(mktemp -d "${TMPDIR:-/tmp}/check-allows.XXXXXX") || return 2
  # judge <want> <name> <fragment>
  judge() {
    local want=$1 name=$2 fragment=$3 out rc
    out=$(bash "$0" --root "$dir" 2>&1)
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
  # expect <want> <name> <fragment> <file under src/> <body>: one source file, a plain manifest.
  expect() {
    find "$dir" -mindepth 1 -delete
    mkdir -p "$dir/src/model"
    printf '%s\n' "$5" > "$dir/src/$4"
    printf '%s' "$manifest" > "$dir/Cargo.toml"
    judge "$1" "$2" "$3"
  }
  # expect_cfg <want> <name> <fragment> <Cargo.toml text> <.cargo/config.toml text or empty> [wasm/Cargo.toml text]
  expect_cfg() {
    find "$dir" -mindepth 1 -delete
    mkdir -p "$dir/src" "$dir/.cargo"
    printf 'pub fn f() {}\n' > "$dir/src/lib.rs"
    printf '%s' "$4" > "$dir/Cargo.toml"
    [[ -n "$5" ]] && printf '%s' "$5" > "$dir/.cargo/config.toml"
    if [[ -n "${6:-}" ]]; then
      mkdir -p "$dir/wasm"
      printf '%s' "$6" > "$dir/wasm/Cargo.toml"
    fi
    judge "$1" "$2" "$3"
  }
  # expect_script <want> <name> <fragment> <file under scripts/> <body>: one script, a plain manifest.
  expect_script() {
    find "$dir" -mindepth 1 -delete
    mkdir -p "$dir/src" "$(dirname "$dir/scripts/$4")"
    printf 'pub fn f() {}\n' > "$dir/src/lib.rs"
    printf '%s' "$manifest" > "$dir/Cargo.toml"
    printf '%s\n' "$5" > "$dir/scripts/$4"
    judge "$1" "$2" "$3"
  }
  expect fail "an allow attribute" "REFUSED" lib.rs $'#[allow(dead_code)]\nfn f() {}'
  expect fail "an inner allow attribute" "REFUSED" lib.rs '#![allow(clippy::all)]'
  expect fail "an expect attribute" "REFUSED" lib.rs $'#[expect(unused)]\nfn f() {}'
  expect fail "an allow inside cfg_attr" "REFUSED" lib.rs '#[cfg_attr(test, allow(dead_code))]'
  expect fail "an allow inside cfg_attr with a nested condition" "REFUSED" lib.rs '#[cfg_attr(all(test, feature = "x"), allow(dead_code))]'
  expect fail "an allow spread over lines" "REFUSED" lib.rs $'#[allow(\n    dead_code\n)]\nfn f() {}'
  expect fail "the admitted text in another file" "REFUSED" lib.rs '#![cfg_attr(feature = "rkyv", allow(missing_docs))]'
  expect fail "an allow after a raw byte string ending in a backslash" "REFUSED" lib.rs $'const B: &[u8] = br"a\\";\n#[allow(dead_code)]\nfn f() {}\nconst S: &str = "x";'
  expect fail "the line once admitted" "REFUSED" model/action.rs '#![cfg_attr(feature = "rkyv", allow(missing_docs))]'
  expect pass "the word in a comment" "OK" lib.rs '// #[allow(dead_code)] is not used here'
  expect pass "the word in a string" "OK" lib.rs 'const S: &str = "#[allow(dead_code)]";'
  expect pass "a deny attribute" "OK" lib.rs '#![deny(missing_docs)]'
  expect pass "a cfg_attr without a suppression" "OK" lib.rs '#![cfg_attr(docsrs, feature(doc_cfg))]'

  expect_cfg fail "a lint allowed in the [lints.rust] table" "Cargo.toml: [lints.rust] dead_code is set to allow" $'[lints.rust]\ndead_code = "allow"\n' ''
  expect_cfg fail "a clippy lint allowed with a priority" "[lints.clippy] needless_return is set to allow" $'[lints.clippy]\nneedless_return = { level = "allow", priority = 1 }\n' ''
  expect_cfg fail "a lint set to expect" "is set to expect" $'[lints.rust]\nunused = "expect"\n' ''
  expect_cfg fail "a lint allowed in the workspace lint table" "[workspace.lints.rust] dead_code is set to allow" $'[workspace.lints.rust]\ndead_code = "allow"\n' ''
  expect_cfg pass "a lint denied and one warned" "OK" $'[lints.cargo]\nunused_dependencies = "deny"\n[lints.rust]\nunused = { level = "warn", priority = -1 }\n' ''
  expect_cfg fail "-A in the build rustflags" "carries a flag that silences lints" '[package]' $'[build]\nrustflags = ["-A", "dead_code"]\n'
  expect_cfg fail "--cap-lints in the build rustflags" "carries a flag that silences lints" '[package]' $'[build]\nrustflags = ["--cap-lints", "allow"]\n'
  expect_cfg fail "-Awarnings in a target's rustflags string" "carries a flag that silences lints" '[package]' $'[target.x86_64-unknown-linux-gnu]\nrustflags = "-Awarnings"\n'
  expect_cfg fail "-A in the env table's RUSTFLAGS" "[env] RUSTFLAGS carries a flag" '[package]' $'[env]\nRUSTFLAGS = "-A warnings"\n'
  expect_cfg fail "-A in the env table's RUSTDOCFLAGS as a table" "[env] RUSTDOCFLAGS carries a flag" '[package]' $'[env]\nRUSTDOCFLAGS = { value = "-A warnings", force = true }\n'
  expect_cfg pass "rustflags that deny warnings" "OK" '[package]' $'[build]\nrustflags = ["-D", "warnings"]\n'
  expect_cfg fail "a Cargo.toml that is not TOML" "cannot be read as TOML" $'[lints\n' ''
  expect_cfg fail "a cargo configuration that is not TOML" "cannot be read as TOML" '[package]' $'[build\n'
  expect_cfg fail "a lint allowed in the bindings' manifest" "wasm/Cargo.toml: [lints.rust] dead_code is set to allow" $'[package]\n' '' $'[lints.rust]\ndead_code = "allow"\n'
  expect_cfg pass "the bindings taking the workspace's lints" "OK" $'[workspace.lints.cargo]\nunused_dependencies = "deny"\n' '' $'[lints]\nworkspace = true\n'
  find "$dir" -mindepth 1 -delete
  mkdir -p "$dir/src" "$dir/wasm/src"
  printf 'pub fn f() {}\n' > "$dir/src/lib.rs"
  printf '#[allow(dead_code)]\nfn f() {}\n' > "$dir/wasm/src/lib.rs"
  printf '%s' "$manifest" > "$dir/Cargo.toml"
  judge fail "an allow attribute in the bindings" "REFUSED   wasm/src/lib.rs:1"
  mkdir -p "$dir/lsp/src"
  printf 'fn f() {}\n' > "$dir/wasm/src/lib.rs"
  printf '#[expect(dead_code)]\nfn f() {}\n' > "$dir/lsp/src/main.rs"
  judge fail "an expect attribute in the language server" "REFUSED   lsp/src/main.rs:1"
  printf 'fn f() {}\n' > "$dir/lsp/src/main.rs"
  printf '[lints.rust]\ndead_code = "allow"\n' > "$dir/lsp/Cargo.toml"
  judge fail "a lint allowed in the language server's manifest" "lsp/Cargo.toml: [lints.rust] dead_code is set to allow"

  expect_script fail "an exported RUSTFLAGS that allows warnings" "RUSTFLAGS is set with a flag that silences lints" ci/x.sh 'export RUSTFLAGS="-A warnings"'
  expect_script fail "RUSTFLAGS capping lints before a command" "RUSTFLAGS is set with a flag that silences lints" ci/x.sh 'RUSTFLAGS="--cap-lints allow" cargo build'
  expect_script fail "CARGO_ENCODED_RUSTFLAGS carrying -A" "CARGO_ENCODED_RUSTFLAGS is set with a flag" ci/x.sh "export CARGO_ENCODED_RUSTFLAGS=\$'-D\\x1fwarnings\\x1f-A\\x1fdead_code'"
  expect_script fail "--cap-lints on a command line" "--cap-lints outside a quoted string" ci/x.sh 'cargo rustc -- --cap-lints allow'
  expect_script fail "RUSTDOCFLAGS in a local assignment" "RUSTDOCFLAGS is set with a flag" gates/x.sh $'f() {\n  local RUSTDOCFLAGS="-Amissing_docs"\n}'
  expect_script fail "RUSTFLAGS after env and an option" "RUSTFLAGS is set with a flag" ci/x.sh 'env -i RUSTFLAGS=--allow=warnings cargo check'
  expect_script fail "an assignment after a semicolon" "RUSTFLAGS is set with a flag" ci/x.sh 'cd x; RUSTFLAGS+=" -A dead_code" cargo build'
  expect_script fail "an assignment in the body of a heredoc" "RUSTFLAGS is set with a flag" ci/x.sh $'cat > run.sh << \'EOF\'\nRUSTFLAGS=-Awarnings cargo build\nEOF'
  expect_script fail "an environment entry set in Python" "x.py:2: RUSTFLAGS is set with a flag" lib/x.py $'import os\nos.environ["RUSTFLAGS"] = "-A warnings"'
  expect_script pass "such a line quoted in a table of cases" "OK" ci/x.sh $'other \'RUSTFLAGS="-A warnings" cargo check --locked\' fail "a step suppressing lints"'
  expect_script pass "RUSTFLAGS that instrument the build" "OK" ci/x.sh 'export RUSTFLAGS="-C instrument-coverage"'
  expect_script pass "RUSTDOCFLAGS from a variable" "OK" gates/x.sh 'RUSTDOCFLAGS="$flags" "$@"'
  expect_script pass "the name as an argument" "OK" ci/x.sh $'unset RUSTFLAGS\necho "RUSTFLAGS=-A warnings"\ngrep -e --cap-lints-x f'
  expect_script pass "the flag in a comment" "OK" ci/x.sh '# RUSTFLAGS=-Awarnings is refused; so is --cap-lints'
  expect_script pass "an environment entry set in Python without a suppression" "OK" lib/x.py $'import os\nos.environ["RUSTFLAGS"] = "-D warnings"'
  expect_script fail "a Python script that does not parse" "cannot be read as Python" lib/x.py 'def ('
  find "$dir" -mindepth 1 -delete
  mkdir -p "$dir/src"
  printf 'pub fn f() {}\n' > "$dir/src/lib.rs"
  judge fail "no Cargo.toml" "no such file"
  find "$dir" -mindepth 1 -delete
  judge fail "no source at all" "no .rs file"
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
