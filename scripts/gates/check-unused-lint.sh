#!/usr/bin/env bash
#
# The unused-dependency lint ([workspace.lints.cargo] unused_dependencies in
# Cargo.toml, which every member of the workspace takes with `[lints]
# workspace = true`) fires where the gate relies on it, in each member. The
# lint denies a declared dependency that the selected build does not use,
# with one exemption: a crate that another dependency also pulls in is never
# reported. So a probe only proves the lint when its crate is outside the
# dependency tree of the lockfile; a crate that is already in the tree stays
# silent whether the lint works or not.
#
# The probe, once per member (the library scxml at the root, the bindings
# scxml-wasm in wasm/, the language server scxml-lsp in lsp/): a copy of the tracked files, with PROBE_CRATE added
# to that member's [dependencies] (a crate the local registry cache holds and
# the lockfile's tree does not, checked below) and the copy's lockfile
# brought up to date (offline when CARGO_NET_OFFLINE is set, which cargo
# reads; online on CI). In that copy each invocation of the table below runs
# with -p <member>. The ones the gate relies on (the third field of MEMBERS)
# must exit non-zero with an error that names the probe crate and says
# unused; the others are printed, to say where the lint is silent. A control
# run on a copy without the probe crate must exit zero in the same
# invocation, so a failure of any other cause is not read as the lint. Cargo
# older than 1.100 runs no such lint; where it prints "unused manifest key"
# for the lint table, the check fails.
#
# Where it reports (cargo 1.100.0, measured with --explore): in every
# member, `cargo clippy --all-targets` with the default and with all
# features (the clippy steps of scripts/gates/matrix.sh) and `cargo check
# --all-targets --all-features`; in the library also the build `cargo
# package` verifies with. It is silent in builds of a library target alone
# (`cargo build --lib`, `cargo check --lib`), which the minimum-Rust steps
# are. `cargo package` fails for the bindings and the server in the control
# copy as in the probe (the crates are publish = false), so their probes do
# not demand it. A
# member without `[lints] workspace = true` only warns: the lint's default
# level in cargo 1.100.0 is warn, and the probe of such a member fails.
#
# Usage:
#   scripts/gates/check-unused-lint.sh
#   scripts/gates/check-unused-lint.sh --explore    # print every invocation, assert none
#
# Needs the probe crate and its dependencies, from the registry cache when
# CARGO_NET_OFFLINE is set and from the registry otherwise. Writes only
# a temporary folder and, under $CARGO_TARGET_DIR (default <root>/target),
# the folder unused-probe.

set -u

PROBE_CRATE=pretty_assertions
PROBE_REQ="1.4.1"

root=$(cd "$(dirname "$0")/../.." && pwd)
explore=0
case "${1:-}" in
  "") ;;
  --explore) explore=1 ;;
  *) echo "usage: $0 [--explore]" >&2; exit 2 ;;
esac

work=$(mktemp -d "${TMPDIR:-/tmp}/unused-lint.XXXXXX") || exit 2
trap 'rm -rf -- "$work"' EXIT
target="${CARGO_TARGET_DIR:-$root/target}/unused-probe"


copy_tree() {
  mkdir -p "$1"
  (cd "$root" && git ls-files -z | xargs -0 tar -cf -) | tar -xf - -C "$1"
}

# The invocations: "<name>|<cargo arguments>".
INVOCATIONS='clippy-default|clippy --locked --all-targets -- -D warnings
clippy-all-features|clippy --locked --all-targets --all-features -- -D warnings
build-lib|build --locked --lib
check-lib|check --locked --lib
package-lib|package --locked --allow-dirty
check-all-targets|check --locked --all-targets --all-features'
# The members, "<package>|<manifest>|<the invocations the check demands>"
# (the others are printed to say where the lint is silent). The bindings and the
# server are publish = false, so cargo package does not apply to them.
MEMBERS='scxml|Cargo.toml|clippy-default clippy-all-features package-lib check-all-targets
scxml-wasm|wasm/Cargo.toml|clippy-default clippy-all-features check-all-targets
scxml-lsp|lsp/Cargo.toml|clippy-default clippy-all-features check-all-targets'

# The probe crate must not be in the lockfile's tree.
if grep -q "^name = \"$PROBE_CRATE\"\$" "$root/Cargo.lock"; then
  echo "refused: $PROBE_CRATE is in Cargo.lock; a crate in the tree is exempt from the lint, so it proves nothing"
  exit 1
fi

copy_tree "$work/control"

failed=0
while IFS='|' read -r member manifest required; do
  [[ -n "$member" ]] || continue
  required=" $required "
  probe="$work/probe-$member"
  copy_tree "$probe"
  echo "== $member ($manifest)"
  perl -0pi -e 's/(\[dependencies\]\n)/$1'"$PROBE_CRATE"' = "'"$PROBE_REQ"'"\n/' "$probe/$manifest"
  if ! grep -q "^$PROBE_CRATE = " "$probe/$manifest"; then
    echo "refused: the probe crate was not added to [dependencies] of $manifest"
    exit 1
  fi
  if ! (cd "$probe" && cargo metadata --format-version 1 > /dev/null 2> "$work/metadata.err"); then
    echo "refused: the probe crate cannot be resolved (offline: is $PROBE_CRATE $PROBE_REQ in the registry cache?)"
    sed 's/^/  /' "$work/metadata.err"
    exit 1
  fi
  while IFS='|' read -r name args; do
    [[ -n "$name" ]] || continue
    # The subcommand, then -p <member>, then the rest (cargo's options must
    # come before a `--`).
    # shellcheck disable=SC2086
    set -- $args
    sub=$1
    shift
    (cd "$work/control" && CARGO_TARGET_DIR="$target/control" cargo "$sub" -p "$member" "$@") > "$work/control-$member-$name.log" 2>&1
    control_rc=$?
    (cd "$probe" && CARGO_TARGET_DIR="$target/probe-$member" cargo "$sub" -p "$member" "$@") > "$work/probe-$member-$name.log" 2>&1
    probe_rc=$?
    message=$(grep -iE "unused (dependency|dependencies)|unused_dependencies" "$work/probe-$member-$name.log" | grep -F "$PROBE_CRATE" | head -n 1)
    fires=0
    [[ $probe_rc -ne 0 && -n "$message" ]] && fires=1
    printf '%-20s control exit %s, probe exit %s, lint %s\n' "$name" "$control_rc" "$probe_rc" "$([[ $fires -eq 1 ]] && echo FIRES || echo silent)"
    [[ -n "$message" ]] && printf '    %s\n' "$message"
    [[ $explore -eq 1 ]] && continue
    if [[ "$required" == *" $name "* ]]; then
      if [[ $control_rc -ne 0 ]]; then
        echo "refused: $member: $name fails on the copy without the probe crate (exit $control_rc); the lint is not what is measured"
        tail -n 20 "$work/control-$member-$name.log" | sed 's/^/  /'
        failed=1
      elif [[ $fires -ne 1 ]]; then
        echo "refused: $member: $name does not report the unused dependency $PROBE_CRATE"
        tail -n 20 "$work/probe-$member-$name.log" | sed 's/^/  /'
        failed=1
      fi
    fi
  done <<< "$INVOCATIONS"
done <<< "$MEMBERS"

if grep -q "unused manifest key.*lints" "$work"/probe-*.log 2> /dev/null; then
  echo "refused: this cargo ignores the lint table (unused manifest key)"
  failed=1
fi
[[ $failed -eq 0 && $explore -eq 0 ]] && echo "OK: the unused-dependency lint reports $PROBE_CRATE in every required invocation of every member"
exit $failed
