#!/usr/bin/env bash
#
# Every feature must do something, and every target names its features.
#
# Features: a feature of the library's Cargo.toml gates code under src/
# (feature = "<name>") or enables an optional dependency (dep:<crate>); a
# feature of wasm/Cargo.toml, the bindings crate, gates code under wasm/src.
#
# Targets: every file cargo would find as a target of the library on its own
# (a .rs file at the top of tests/, benches/ or examples/, or a main.rs one
# folder below) has a [[test]], [[bench]] or [[example]] entry of that kind
# in Cargo.toml, by name or by path. The entry is where a target names the
# features it needs (required-features), so a build with any feature set
# skips the targets it cannot build; a file without one would be found by
# cargo and built in every feature set. Files one folder below that are not
# main.rs (tests/common/, the golden files) are modules or data, not targets.
#
# Exits non-zero when a feature does neither, when wasm/Cargo.toml is
# missing, when lsp/Cargo.toml (the language server) has a feature that gates
# no code under lsp/src, or when a target file has no entry. Needs python3 (tomllib).
#
# Usage: scripts/gates/check-features.sh

set -u

root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root" || exit 2

# One line per feature of the manifest $1: "<name> <value>", a value spread
# over several lines joined.
feature_table() {
  awk '
    /^\[features\]/ { in_table = 1; next }
    /^\[/ { in_table = 0 }
    !in_table { next }
    /^[A-Za-z0-9_-]+ *=/ {
      if (line != "") print line
      name = $1
      sub(/^[^=]*= */, "")
      line = name " " $0
      next
    }
    line != "" && NF { line = line " " $0 }
    END { if (line != "") print line }
  ' "$1"
}

failed=0

table=$(feature_table Cargo.toml)
if [[ -z "$table" ]]; then
  echo "no [features] table found in Cargo.toml" >&2
  exit 1
fi
while read -r name value; do
  [[ "$name" == default ]] && continue
  if grep -rqF "feature = \"$name\"" src; then
    echo "ok   $name: gates code under src/"
  elif [[ "$value" == *'"dep:'* ]]; then
    echo "ok   $name: enables an optional dependency"
  else
    echo "FAIL $name: gates no code under src/ and enables no optional dependency"
    failed=1
  fi
done <<< "$table"

if [[ ! -f wasm/Cargo.toml ]]; then
  echo "FAIL wasm/Cargo.toml: the manifest of the bindings crate is missing"
  failed=1
else
  while read -r name value; do
    [[ -z "$name" || "$name" == default ]] && continue
    if grep -rqF "feature = \"$name\"" wasm/src; then
      echo "ok   wasm/$name: gates code under wasm/src"
    else
      echo "FAIL wasm/$name: a feature of the bindings crate that gates no code under wasm/src"
      failed=1
    fi
  done <<< "$(feature_table wasm/Cargo.toml)"
fi

while read -r name value; do
  [[ -z "$name" || "$name" == default ]] && continue
  if grep -rqF "feature = \"$name\"" lsp/src; then
    echo "ok   lsp/$name: gates code under lsp/src"
  else
    echo "FAIL lsp/$name: a feature of the language server that gates no code under lsp/src"
    failed=1
  fi
done <<< "$(feature_table lsp/Cargo.toml)"

# Every target file has its entry.
if ! command -v python3 > /dev/null 2>&1; then
  echo "FAIL python3 is not installed: the target entries of Cargo.toml cannot be read"
  exit 1
fi
python3 -I -B - "$root" << 'PY' || failed=1
import os
import sys
import tomllib

root = sys.argv[1]
with open(os.path.join(root, "Cargo.toml"), "rb") as f:
    manifest = tomllib.load(f)
failed = 0
for kind, folder in (("test", "tests"), ("bench", "benches"), ("example", "examples")):
    entries = manifest.get(kind, [])
    names = {e.get("name") for e in entries}
    paths = {os.path.normpath(e["path"]) for e in entries if "path" in e}
    here = os.path.join(root, folder)
    if not os.path.isdir(here):
        continue
    for item in sorted(os.listdir(here)):
        full = os.path.join(here, item)
        if os.path.isfile(full) and item.endswith(".rs"):
            name, rel = item[:-3], os.path.join(folder, item)
        elif os.path.isfile(os.path.join(full, "main.rs")):
            name, rel = item, os.path.join(folder, item, "main.rs")
        else:
            continue
        if name in names or os.path.normpath(rel) in paths:
            print("ok   %s: [[%s]] %s" % (rel, kind, name))
        else:
            print("FAIL %s: no [[%s]] entry in Cargo.toml names it, so it builds in every feature set" % (rel, kind))
            failed = 1
sys.exit(failed)
PY

exit $failed
