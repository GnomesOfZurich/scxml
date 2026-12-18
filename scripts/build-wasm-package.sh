#!/usr/bin/env bash
#
# Builds the npm package from the bindings crate, wasm/ (the crate
# scxml-wasm), with wasm-pack. The package keeps its name (@<scope>/scxml, or
# scxml without a scope) and its file names (scxml.js, scxml_bg.wasm,
# scxml.d.ts, through --out-name scxml), and its version must be the version
# of the root package, which the bindings crate repeats; the script refuses
# a package.json of another version. The licence files are copied from the
# repository root, and its MIGRATION.md, when there is one, is copied beside
# the README and listed in `files`. The out dir is taken relative to the
# repository root (default pkg) or as given when absolute, and handed to
# wasm-pack relative to wasm/, as wasm-pack reads it.
#
# The package is built with the tools already installed, never with ones
# fetched at run time: `--mode no-install` makes wasm-pack use the
# wasm-bindgen CLI on PATH instead of downloading a prebuilt one, and
# `--no-opt` keeps wasm-pack from fetching its optimiser (a downloaded binary
# with no pinned digest); a caller that has a checked wasm-opt passes it with
# `--wasm-opt`, and the script runs it as wasm-pack would. So the script
# refuses unless `wasm-bindgen --version` is the version Cargo.lock locks for
# the wasm-bindgen crate (CI installs it with `cargo install --locked
# wasm-bindgen-cli@<that version>`), and a local build cannot differ from
# CI's.
#
# Usage: see --help. `--print-command` checks the bindgen tool, prints the
# wasm-pack command and stops; `--self-test` runs the script's own table.

set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
OUT_DIR="pkg"
TARGET="web"
FEATURES=""
SCOPE=""
PACKAGE_NAME=""
SYNC_DEMO=0
WASM_OPT=""
PRINT_COMMAND=0
SELF_TEST=0
CARGO_LOCK="${WASM_CARGO_LOCK:-$ROOT_DIR/Cargo.lock}"

usage() {
  cat <<'EOF'
Usage: ./scripts/build-wasm-package.sh [options]

Options:
  --scope <scope>              npm scope to pass to wasm-pack (for example: gnomes)
  --out-dir <dir>              output directory for wasm-pack (default: pkg)
  --target <target>            wasm-pack target (default: web)
  --features <features>        features of the bindings crate to enable (default: none;
                               the one feature is xstate)
  --with-xstate                shorthand for --features xstate
  --package-name <name>        override the generated npm package name
  --sync-demo                  replace demo/pkg with the freshly generated package, and
                               demo/examples with the charts of examples/ (its *.scxml
                               and *.xstate.json files)
  --wasm-opt <path>            optimise the generated .wasm files with this wasm-opt
                               binary, as wasm-pack would; without it the package is
                               not optimised (wasm-pack is told to fetch no optimiser)
  --print-command              check the bindgen tool, print the wasm-pack command, stop
  --self-test                  run the script's own table of cases
  --help                       show this help text
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --scope)
      SCOPE="$2"
      shift 2
      ;;
    --out-dir)
      OUT_DIR="$2"
      shift 2
      ;;
    --target)
      TARGET="$2"
      shift 2
      ;;
    --features)
      FEATURES="$2"
      shift 2
      ;;
    --with-xstate)
      FEATURES="xstate"
      shift
      ;;
    --package-name)
      PACKAGE_NAME="$2"
      shift 2
      ;;
    --sync-demo)
      SYNC_DEMO=1
      shift
      ;;
    --wasm-opt)
      WASM_OPT="$2"
      shift 2
      ;;
    --print-command)
      PRINT_COMMAND=1
      shift
      ;;
    --self-test)
      SELF_TEST=1
      shift
      ;;
    --help)
      usage
      exit 0
      ;;
    *)
      echo "Unknown argument: $1" >&2
      usage >&2
      exit 1
      ;;
  esac
done

# The library's wasm feature is gone: the bindings are the crate at wasm/.
if [[ ",$FEATURES," == *",wasm,"* ]]; then
  echo "build-wasm-package: there is no feature 'wasm': the bindings are the crate at wasm/, which this script builds; drop it from --features (xstate is the one feature)" >&2
  exit 1
fi

# Refuse an optimiser that is not there before anything is built.
if [[ -n "$WASM_OPT" && ! ( -f "$WASM_OPT" && -x "$WASM_OPT" ) ]]; then
  echo "build-wasm-package: --wasm-opt names no executable file: $WASM_OPT" >&2
  exit 1
fi

# The wasm-bindgen CLI on PATH is the version Cargo.lock locks.
check_bindgen() {
  local want have
  want=$(awk '$0 == "name = \"wasm-bindgen\"" { getline; gsub(/^version = "|"$/, ""); print; exit }' "$CARGO_LOCK" 2> /dev/null || true)
  have=$(wasm-bindgen --version 2> /dev/null || true)
  if [[ -z "$want" ]]; then
    echo "refused: $CARGO_LOCK locks no wasm-bindgen" >&2
    return 1
  fi
  if [[ "$have" != "wasm-bindgen $want" ]]; then
    echo "refused: Cargo.lock locks wasm-bindgen '$want' and the CLI on PATH is '${have:-none}'; run: cargo install --locked wasm-bindgen-cli@$want" >&2
    return 1
  fi
}

# Write package.json and the files beside it into the out dir <out> of a
# built package, for the repository at <root>:
#   write_package <root> <out> <package name> <features> <scope>
write_package() {
  python3 - "$@" <<'PY'
import json
import pathlib
import re
import shutil
import sys

root_dir = pathlib.Path(sys.argv[1])
out_dir = pathlib.Path(sys.argv[2])
package_name = sys.argv[3].strip()
features = {feature for feature in sys.argv[4].split(",") if feature}
scope = sys.argv[5].strip()

package_json_path = out_dir / "package.json"
package_json = json.loads(package_json_path.read_text())

# wasm-pack takes the version from the bindings crate, which repeats the
# version of the root package; a package of another version is refused.
manifest = (root_dir / "Cargo.toml").read_text()
table = re.search(r"^\[package\]\n(.*?)(?=^\[|\Z)", manifest, re.M | re.S)
version = re.search(r'^version *= *"([^"]*)"', table.group(1), re.M) if table else None
want = version.group(1) if version else ""
if package_json.get("version") != want:
    sys.exit(
        "build-wasm-package: refused: package.json names version %r and the root package of "
        "Cargo.toml is %r; wasm/Cargo.toml must repeat the root's version"
        % (package_json.get("version"), want)
    )

has_xstate = "xstate" in features

# The package keeps the library's name, whatever the crate it is built from
# is called; --package-name overrides it.
package_json["name"] = package_name or ("@%s/scxml" % scope if scope else "scxml")

if has_xstate:
    package_json["description"] = (
        "Browser-first WebAssembly package for parsing, validating, exporting, diffing, "
        "simulating, and converting between W3C SCXML and XState statecharts."
    )
else:
    package_json["description"] = (
        "Browser-first WebAssembly package for parsing, validating, exporting, diffing, "
        "and simulating W3C SCXML statecharts."
    )

package_json["bugs"] = {"url": "https://github.com/GnomesOfZurich/scxml/issues"}
package_json["homepage"] = "https://github.com/GnomesOfZurich/scxml#readme"
package_json["main"] = "scxml.js"
package_json["module"] = "scxml.js"
package_json["types"] = "scxml.d.ts"
package_json["exports"] = {
    ".": {
        "types": "./scxml.d.ts",
        "default": "./scxml.js",
    },
    "./package.json": "./package.json",
}
package_json["publishConfig"] = {"access": "public"}
package_json["sideEffects"] = False

# The licence files of the repository; the bindings crate's folder holds none
# for wasm-pack to copy.
for license_name in ("LICENSE-APACHE", "LICENSE-MIT"):
    shutil.copyfile(root_dir / license_name, out_dir / license_name)

files = ["README.md", "scxml_bg.wasm", "scxml.js", "scxml.d.ts"]
# The migration page of the release, beside the README, when the repository
# holds one.
if (root_dir / "MIGRATION.md").exists():
    shutil.copyfile(root_dir / "MIGRATION.md", out_dir / "MIGRATION.md")
    files.insert(1, "MIGRATION.md")
else:
    print("build-wasm-package: the package holds no migration page (no MIGRATION.md at the root)")
if (out_dir / "scxml_bg.wasm.d.ts").exists():
    files.append("scxml_bg.wasm.d.ts")
for license_name in ("LICENSE-APACHE", "LICENSE-MIT"):
    if (out_dir / license_name).exists():
        files.append(license_name)
package_json["files"] = files

keywords = [
    "scxml",
    "statechart",
    "state-machine",
    "workflow",
    "webassembly",
    "wasm",
    "xml",
    "visualization",
    "simulation",
]
if has_xstate:
    keywords.append("xstate")
package_json["keywords"] = keywords

package_json_path.write_text(json.dumps(package_json, indent=2) + "\n")
(out_dir / "README.md").write_text((root_dir / "README.md").read_text())
PY
}

# Copy the charts of <from>, its *.scxml and *.xstate.json files, into <to>,
# which is emptied first: what the demo's picker loads.
sync_demo_examples() {
  local from=$1 to=$2 file
  rm -rf "$to"
  mkdir -p "$to"
  for file in "$from"/*.scxml "$from"/*.xstate.json; do
    [[ -f "$file" ]] || continue
    cp "$file" "$to/"
  done
}

self_test() {
  local dir failures=0 n=0 out rc
  dir=$(mktemp -d "${TMPDIR:-/tmp}/wasm-package.XXXXXX") || return 2
  mkdir -p "$dir/bin"
  printf '[[package]]\nname = "wasm-bindgen"\nversion = "0.2.129"\n' > "$dir/Cargo.lock"
  # case_ <name> <want exit> <fragment> <wasm-bindgen --version output, or none> [arguments]
  # The cases see the shim in $dir/bin and no other bindgen CLI: a directory
  # of PATH that holds one (a runner that installed it) is left out, so the
  # case without a shim finds none wherever it runs.
  local case_path="$dir/bin" part
  local -a parts
  IFS=: read -ra parts <<< "$PATH"
  for part in "${parts[@]}"; do
    [[ -x "$part/wasm-bindgen" ]] || case_path="$case_path:$part"
  done
  case_() {
    local name=$1 want=$2 fragment=$3 shim=$4
    shift 4
    rm -f "$dir/bin/wasm-bindgen"
    if [[ "$shim" != none ]]; then
      printf '#!/bin/sh\necho "%s"\n' "$shim" > "$dir/bin/wasm-bindgen"
      chmod +x "$dir/bin/wasm-bindgen"
    fi
    n=$((n + 1))
    rc=0
    out=$(PATH="$case_path" WASM_CARGO_LOCK="$dir/Cargo.lock" bash "$ROOT_DIR/scripts/build-wasm-package.sh" --print-command "$@" 2>&1) || rc=$?
    if [[ $rc -eq $want ]] && grep -qF -- "$fragment" <<< "$out"; then
      echo "ok   $name"
    else
      echo "FAIL $name: wanted exit $want with '$fragment', got exit $rc: $out"
      failures=$((failures + 1))
    fi
  }
  # check_ <name> <function>: a case whose function returns 0 when it holds.
  check_() {
    local name=$1
    n=$((n + 1))
    if out=$("$2" 2>&1); then
      echo "ok   $name"
    else
      echo "FAIL $name: $out"
      failures=$((failures + 1))
    fi
  }
  demo_sync_case() {
    local from="$dir/sync/examples" to="$dir/sync/demo/examples" got
    mkdir -p "$from" "$to"
    printf 'old\n' > "$to/stale.scxml"
    for file in a.scxml b.xstate.json README.md codegen.rs notes.json; do
      printf '%s\n' "$file" > "$from/$file"
    done
    sync_demo_examples "$from" "$to"
    got=$(cd "$to" && ls | tr '\n' ' ')
    [[ "$got" == "a.scxml b.xstate.json " ]] || { echo "copied: $got"; return 1; }
    cmp -s "$from/a.scxml" "$to/a.scxml"
  }
  migration_case() {
    local root="$dir/package/root" out="$dir/package/out" listed
    mkdir -p "$root" "$out"
    printf '[package]\nname = "scxml"\nversion = "9.9.9"\n' > "$root/Cargo.toml"
    for file in README.md MIGRATION.md LICENSE-APACHE LICENSE-MIT; do
      printf '%s\n' "$file" > "$root/$file"
    done
    printf '{"name": "scxml-wasm", "version": "9.9.9"}\n' > "$out/package.json"
    write_package "$root" "$out" "" "" "" > /dev/null || return 1
    listed=$(python3 -I -c 'import json, sys; print(" ".join(json.load(open(sys.argv[1]))["files"]))' "$out/package.json")
    [[ " $listed " == *" README.md MIGRATION.md "* ]] || { echo "files: $listed"; return 1; }
    cmp -s "$root/MIGRATION.md" "$out/MIGRATION.md"
  }
  case_ "the command takes no download and no optimiser" 0 "wasm-pack build --mode no-install --no-opt --target web" "wasm-bindgen 0.2.129"
  case_ "the command builds the bindings crate under the package's file names" 0 "--target web --out-dir ../pkg --out-name scxml wasm -- --locked" "wasm-bindgen 0.2.129"
  case_ "the command keeps the scope and the features" 0 "--out-name scxml --scope gnomes wasm -- --features xstate --locked" "wasm-bindgen 0.2.129" --scope gnomes --with-xstate
  case_ "the library's removed wasm feature is refused by name" 1 "there is no feature 'wasm'" "wasm-bindgen 0.2.129" --features wasm
  case_ "the removed feature beside another is refused" 1 "there is no feature 'wasm'" "wasm-bindgen 0.2.129" --features xstate,wasm
  case_ "another bindgen version than the lockfile's" 1 "locks wasm-bindgen '0.2.129' and the CLI on PATH is 'wasm-bindgen 0.2.128'" "wasm-bindgen 0.2.128"
  case_ "no bindgen tool on PATH" 1 "the CLI on PATH is 'none'" none
  case_ "output that is not a bindgen version" 1 "refused" "something else"
  check_ "the demo sync copies the charts only" demo_sync_case
  check_ "the package lists MIGRATION.md" migration_case
  find "$dir" -mindepth 1 -delete
  rmdir "$dir"
  echo "$n cases, $failures failed"
  [[ $failures -eq 0 ]]
}

if [[ "$SELF_TEST" -eq 1 ]]; then
  self_test
  exit $?
fi

cd "$ROOT_DIR"

check_bindgen

# The out dir: relative to the repository root, or as given when absolute;
# wasm-pack takes it relative to the crate it builds.
case "$OUT_DIR" in
  /*) OUT_ABS="$OUT_DIR" ;;
  *) OUT_ABS="$ROOT_DIR/$OUT_DIR" ;;
esac
OUT_FOR_PACK=$(python3 -I -c 'import os, sys; print(os.path.relpath(os.path.realpath(sys.argv[1]), os.path.realpath(sys.argv[2])))' "$OUT_ABS" "$ROOT_DIR/wasm")

# --mode no-install: a missing wasm-bindgen CLI, or one whose version differs
# from the wasm-bindgen of Cargo.lock, is an error, never a download.
# --no-opt: wasm-pack fetches and runs no optimiser (see --wasm-opt below).
# --out-name scxml: the file names of the package, which callers import.
build_cmd=(wasm-pack build --mode no-install --no-opt --target "$TARGET" --out-dir "$OUT_FOR_PACK" --out-name scxml)
if [[ -n "$SCOPE" ]]; then
  build_cmd+=(--scope "$SCOPE")
fi
# The crate, then cargo's options. --locked: cargo resolves every dependency
# from Cargo.lock, the workspace's one lockfile.
build_cmd+=(wasm --)
if [[ -n "$FEATURES" ]]; then
  build_cmd+=(--features "$FEATURES")
fi
build_cmd+=(--locked)

if [[ "$PRINT_COMMAND" -eq 1 ]]; then
  echo "${build_cmd[*]}"
  exit 0
fi

"${build_cmd[@]}"

# wasm-pack 0.15.1, when it optimises a release build (src/wasm_opt.rs and
# CargoWasmPackProfile::wasm_opt_args in src/manifest/mod.rs), runs
# `wasm-opt <file> -o <file>.wasm-opt.wasm -O` for every .wasm file of the
# out dir and renames the result over the file. The same is done here with
# the caller's binary; the script downloads none.
if [[ -n "$WASM_OPT" ]]; then
  for wasm in "$OUT_ABS"/*.wasm; do
    [[ -e "$wasm" && "$wasm" != *.wasm-opt.wasm ]] || continue
    optimised="${wasm%.wasm}.wasm-opt.wasm"
    "$WASM_OPT" "$wasm" -o "$optimised" -O
    mv "$optimised" "$wasm"
  done
else
  echo "build-wasm-package: the package is not optimised (no --wasm-opt given)"
fi

write_package "$ROOT_DIR" "$OUT_ABS" "$PACKAGE_NAME" "$FEATURES" "$SCOPE"

if [[ "$SYNC_DEMO" -eq 1 ]]; then
  rm -rf "$ROOT_DIR/demo/pkg"
  mkdir -p "$ROOT_DIR/demo/pkg"
  cp -R "$OUT_ABS/." "$ROOT_DIR/demo/pkg/"

  sync_demo_examples "$ROOT_DIR/examples" "$ROOT_DIR/demo/examples"
fi