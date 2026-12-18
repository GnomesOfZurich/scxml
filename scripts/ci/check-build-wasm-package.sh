#!/usr/bin/env bash
# Check the command lines of scripts/build-wasm-package.sh with stub tools:
# nothing is built and nothing is downloaded.
#
# Usage: scripts/ci/check-build-wasm-package.sh
#
# BUILD_SCRIPT names another copy of the script to check (it must sit in a
# tree that holds README.md, Cargo.toml, LICENSE-APACHE, LICENSE-MIT and the
# folder wasm/ one level above its folder).
#
# Cases:
# - wasm-pack builds the crate at wasm/ with --mode no-install, --no-opt and
#   --out-name scxml, the out dir relative to wasm/, and cargo with --locked
#   and no feature by default; without --wasm-opt the script says the
#   package is not optimised;
# - --with-xstate gives cargo --features xstate, and a --features that names
#   the library's removed feature wasm is refused before wasm-pack runs;
# - package.json is named scxml, or @<scope>/scxml with a scope, unless
#   --package-name says otherwise; a package.json whose version is not the
#   root package's is refused; the licence files are copied into the out
#   dir and listed in `files`;
# - with --wasm-opt, the given binary is run on every generated .wasm file as
#   wasm-pack 0.15.1 runs wasm-opt (`<file> -o <file>.wasm-opt.wasm -O`), and
#   its output replaces the file;
# - an --wasm-opt path that is missing or not executable is an error before
#   wasm-pack is run;
# - the script's own --self-test passes, and holds the cases of what it does
#   that a stub build cannot show: --sync-demo copies only the *.scxml and
#   *.xstate.json charts of examples/ into the demo, and MIGRATION.md, when
#   the root holds it, is copied into the package and listed in `files`.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
script="${BUILD_SCRIPT:-$root/scripts/build-wasm-package.sh}"
tree="$(cd "$(dirname "$script")/.." && pwd)"
version="$(sed -n '/^\[package\]/,/^\[/s/^version *= *"\([^"]*\)".*/\1/p' "$tree/Cargo.toml" | head -n 1)"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/bin" "$work/log"

# A stub wasm-pack: records its arguments one per line and writes what a build
# leaves in the out dir that the script reads. As wasm-pack does, it takes a
# relative --out-dir against the crate path it is given, names the files
# after --out-name (default: the crate's name, scxml_wasm), and names the
# package after the crate (scxml-wasm, under the scope) with the version
# STUB_VERSION.
cat >"$work/bin/wasm-pack" <<'STUB'
#!/usr/bin/env bash
printf '%s\n' "$@" >"$STUB_LOG/wasm-pack.args"
out="pkg"
name="scxml_wasm"
scope=""
crate="."
shift # build
while [[ $# -gt 0 ]]; do
  case "$1" in
    --out-dir) out="$2"; shift 2 ;;
    --out-name) name="$2"; shift 2 ;;
    --scope) scope="$2"; shift 2 ;;
    --mode | --target | --profile) shift 2 ;;
    --) break ;;
    -*) shift ;;
    *) crate="$1"; shift ;;
  esac
done
case "$out" in
  /*) ;;
  *) out="$crate/$out" ;;
esac
mkdir -p "$out"
printf 'module' >"$out/${name}_bg.wasm"
printf '{"name": "%sscxml-wasm", "version": "%s"}\n' "${scope:+@$scope/}" "$STUB_VERSION" >"$out/package.json"
STUB

# A stub optimiser: records each call on one line and writes its input,
# marked, to the file after -o.
cat >"$work/wasm-opt" <<'STUB'
#!/usr/bin/env bash
printf '%s\n' "$*" >>"$STUB_LOG/wasm-opt.calls"
out=""
prev=""
for arg in "$@"; do
  if [[ "$prev" == "-o" ]]; then out="$arg"; fi
  prev="$arg"
done
cp "$1" "$out"
printf ' optimised' >>"$out"
STUB
# The build script refuses unless the wasm-bindgen CLI on PATH is the version
# the lockfile locks: a stub CLI and a lockfile that agree.
cat >"$work/bin/wasm-bindgen" <<'STUB'
#!/usr/bin/env bash
echo "wasm-bindgen 0.2.129"
STUB
printf '[[package]]\nname = "wasm-bindgen"\nversion = "0.2.129"\n' >"$work/Cargo.lock"
chmod +x "$work/bin/wasm-pack" "$work/bin/wasm-bindgen" "$work/wasm-opt"
printf 'not a program\n' >"$work/not-executable"

failed=0
fail() {
  echo "check-build-wasm-package: $1" >&2
  failed=1
}

# Run the script in a fresh out dir; its output goes to $work/log/<case>.out.
# STUB_VERSION, the version the stub writes, is the root package's unless the
# caller sets it.
run() {
  local name=$1
  shift
  rm -rf "$work/out" "$work/log/wasm-pack.args" "$work/log/wasm-opt.calls"
  PATH="$work/bin:$PATH" STUB_LOG="$work/log" WASM_CARGO_LOCK="$work/Cargo.lock" STUB_VERSION="${STUB_VERSION:-$version}" \
    bash "$script" --out-dir "$work/out" "$@" >"$work/log/$name.out" 2>&1
}

# wasm-pack's arguments, joined by single spaces.
pack_args() {
  tr '\n' ' ' <"$work/log/wasm-pack.args"
}

# A field of the package.json the script wrote, as JSON.
field() {
  python3 -I -c 'import json, sys; print(json.dumps(json.load(open(sys.argv[1]))[sys.argv[2]]))' "$work/out/package.json" "$1"
}

# 1. The command line, without an optimiser.
if run plain; then
  args="$(pack_args)"
  [[ "$args" == "build --mode no-install --no-opt "* ]] ||
    fail "wasm-pack is not run as 'build --mode no-install --no-opt ...': $args"
  [[ " $args" == *" --out-name scxml "* ]] ||
    fail "wasm-pack is not given '--out-name scxml': $args"
  [[ " $args" == *" wasm -- --locked " ]] ||
    fail "wasm-pack is not given the crate wasm, then cargo '--locked' and no feature: $args"
  rel_out="$(sed -n '/^--out-dir$/{n;p;}' "$work/log/wasm-pack.args")"
  [[ "$rel_out" != /* && "$(cd "$tree/wasm" && cd "$rel_out" && pwd -P)" == "$(cd "$work/out" && pwd -P)" ]] ||
    fail "the out dir is not handed to wasm-pack relative to wasm/: '$rel_out'"
  [[ -s "$work/out/scxml_bg.wasm" ]] || fail "the module is not named scxml_bg.wasm"
  [[ "$(field name)" == '"scxml"' ]] || fail "package.json is not named scxml without a scope: $(field name)"
  [[ "$(field version)" == "\"$version\"" ]] || fail "package.json does not name the root's version $version: $(field version)"
  for licence in LICENSE-APACHE LICENSE-MIT; do
    cmp -s "$tree/$licence" "$work/out/$licence" || fail "$licence is not copied from the root into the out dir"
    grep -qF "\"$licence\"" <<<"$(field files)" || fail "$licence is not listed in files: $(field files)"
  done
  grep -q 'the package is not optimised' "$work/log/plain.out" ||
    fail "without --wasm-opt the script does not say that the package is not optimised"
  [[ ! -e "$work/log/wasm-opt.calls" ]] || fail "an optimiser ran without --wasm-opt"
else
  fail "the script failed without --wasm-opt: $(cat "$work/log/plain.out")"
fi

# 2. A scope, the XState exports, and a package name of the caller's.
if run scoped --scope gnomes --with-xstate; then
  [[ " $(pack_args)" == *" --scope gnomes wasm -- --features xstate --locked " ]] ||
    fail "wasm-pack is not given the scope, the crate and cargo '--features xstate --locked': $(pack_args)"
  [[ "$(field name)" == '"@gnomes/scxml"' ]] || fail "package.json is not named @gnomes/scxml: $(field name)"
else
  fail "the script failed with --scope and --with-xstate: $(cat "$work/log/scoped.out")"
fi
if run named --scope gnomes --package-name other; then
  [[ "$(field name)" == '"other"' ]] || fail "--package-name does not name the package: $(field name)"
else
  fail "the script failed with --package-name: $(cat "$work/log/named.out")"
fi

# 3. A package.json of another version than the root package's is refused.
if STUB_VERSION=9.9.9 run other-version; then
  fail "a package.json naming version 9.9.9 was accepted"
else
  grep -qF "package.json names version '9.9.9' and the root package of Cargo.toml is '$version'" "$work/log/other-version.out" ||
    fail "a package.json of another version failed with another error: $(cat "$work/log/other-version.out")"
fi

# 4. The library's removed feature wasm is refused before wasm-pack runs.
for features in wasm xstate,wasm; do
  if run removed-feature --features "$features"; then
    fail "--features $features was accepted"
  else
    grep -qF "there is no feature 'wasm'" "$work/log/removed-feature.out" ||
      fail "--features $features failed with another error: $(cat "$work/log/removed-feature.out")"
  fi
  [[ ! -e "$work/log/wasm-pack.args" ]] || fail "wasm-pack ran although --features $features names the removed feature"
done

# 5. With an optimiser.
if run optimised --wasm-opt "$work/wasm-opt"; then
  wasm="$work/out/scxml_bg.wasm"
  expected="$wasm -o ${wasm%.wasm}.wasm-opt.wasm -O"
  calls="$(cat "$work/log/wasm-opt.calls" 2>/dev/null || true)"
  [[ "$calls" == "$expected" ]] ||
    fail "the optimiser was not called once as '$expected': '${calls}'"
  [[ "$(cat "$wasm")" == "module optimised" ]] ||
    fail "the optimised module did not replace $wasm"
  [[ ! -e "${wasm%.wasm}.wasm-opt.wasm" ]] || fail "the optimiser's output file was left behind"
  [[ " $(pack_args)" == *" --no-opt "* ]] || fail "wasm-pack is not given --no-opt with --wasm-opt"
  if grep -q 'the package is not optimised' "$work/log/optimised.out"; then
    fail "with --wasm-opt the script says that the package is not optimised"
  fi
else
  fail "the script failed with --wasm-opt: $(cat "$work/log/optimised.out")"
fi

# 6. An optimiser that is not there, or not executable, stops the script
#    before wasm-pack runs.
for bad in "$work/missing" "$work/not-executable"; do
  if run refused --wasm-opt "$bad"; then
    fail "--wasm-opt $bad was accepted"
  else
    grep -q -- '--wasm-opt names no executable file' "$work/log/refused.out" ||
      fail "--wasm-opt $bad failed with another error: $(cat "$work/log/refused.out")"
  fi
  [[ ! -e "$work/log/wasm-pack.args" ]] || fail "wasm-pack ran although --wasm-opt $bad is no executable"
done

# 7. The script's own table passes and holds the demo sync and MIGRATION.md.
if bash "$script" --self-test >"$work/log/self-test.out" 2>&1; then
  for name in "the demo sync copies the charts only" "the package lists MIGRATION.md"; do
    grep -qxF "ok   $name" "$work/log/self-test.out" || fail "the script's --self-test has no passing case '$name'"
  done
else
  fail "the script's --self-test fails: $(cat "$work/log/self-test.out")"
fi

if [[ "$failed" -ne 0 ]]; then
  exit 1
fi
echo "check-build-wasm-package: $script passes"
