#!/usr/bin/env bash
#
# Runs the XState oracle (tools/xstate-oracle): the runner's own test, the
# recorded cases, then the Rust tests that judge the XState bridge by
# XState itself, and the test of the bridge's time, which the suite leaves
# out. The oracle must be installed first; this script installs
# nothing:
#
#   (cd tools/xstate-oracle && bun install --frozen-lockfile)
#
# Usage: scripts/xstate-oracle.sh [runtime]   (default runtime: node)
#
# The runtime is node or bun. Under node the recorded cases are compared
# whole; under bun an error the engine raised is compared by its kind, not
# by the engine's wording (tools/xstate-oracle/README.md, "Errors").

set -u

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root" || exit 2

runtime=${1:-node}
oracle=tools/xstate-oracle

if ! command -v "$runtime" >/dev/null 2>&1; then
  echo "xstate-oracle: no JavaScript runtime '$runtime' on PATH" >&2
  exit 2
fi
if [ ! -f "$oracle/node_modules/xstate/package.json" ]; then
  echo "xstate-oracle: XState is not installed; run: (cd $oracle && bun install --frozen-lockfile)" >&2
  exit 2
fi

status=0
(cd "$oracle" && "$runtime" test.mjs) || status=1
(cd "$oracle" && "$runtime" check.mjs) || status=1
SCXML_XSTATE_ORACLE="$runtime:$oracle" \
  cargo test --features xstate,interpret --test xstate_oracle -- --nocapture || status=1
# The test of the bridge's time is ignored in the suite, since it measures
# elapsed time; it is run here.
cargo test --features xstate --test xstate_time -- --ignored --nocapture || status=1
exit $status
