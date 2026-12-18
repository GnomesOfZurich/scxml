#!/usr/bin/env bash
# Check the demo page for markup built from chart text and for the
# integrity hash of its viz.js script tag.
#
# Usage: scripts/ci/check-demo.sh [page]
#
# The page (default demo/index.html) fails the check when its module script:
# - builds HTML from strings: an innerHTML or outerHTML assignment,
#   insertAdjacentHTML or document.write; chart ids, events, guards and diff
#   values reach the page only as textContent of nodes the script creates;
# - writes an inline event handler attribute (onclick="..." and the like)
#   into a string; handlers are attached with addEventListener.
#
# - calls a function the bindings exported before the class `Chart` on the
#   module (wasm.parseXml( and the others), or getAvailableTransitions;
# - never starts or steps a simulation through the class (.start( and
#   .step( are absent).
#
# The viz.js script tag (dist/viz-global.js, the file name viz.js has
# shipped its global build under since 3.15.0) must carry an integrity
# attribute with a sha256, sha384 or sha512 hash, and
# crossorigin="anonymous". With VIZ_JS set to a copy of the file the tag
# loads, the hash must match that file.
#
# Usage: scripts/ci/check-demo.sh --self-test runs the check's own table of
# cases over copies of demo/index.html.
set -euo pipefail

# The functions the bindings exported on the module before the class.
REMOVED='parseXml|parseJson|parseXstate|validate|validateAll|toDot|toMermaid|toXml|toXstate|xmlToDot|flatten|resolve|simulateStep|availableEvents|diff|xmlDiff'

self_test() {
  local self dir real failures=0 n=0
  self="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/$(basename "${BASH_SOURCE[0]}")"
  real="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)/demo/index.html"
  dir=$(mktemp -d "${TMPDIR:-/tmp}/check-demo.XXXXXX") || return 2
  # page <name> <awk program>: the real page rewritten by the program.
  page() {
    awk "$2" "$real" >"$dir/$1.html"
  }
  # expect <want> <name> <page> <fragment>
  expect() {
    local want=$1 name=$2 file=$3 fragment=$4 out rc=0
    n=$((n + 1))
    out=$(bash "$self" "$dir/$file.html" 2>&1) || rc=$?
    if [[ "$want" == pass && $rc -eq 0 ]] || [[ "$want" == fail && $rc -ne 0 ]] && grep -qF -- "$fragment" <<<"$out"; then
      echo "ok   $name"
    else
      echo "FAIL $name: wanted $want with '$fragment', got exit $rc: $out"
      failures=$((failures + 1))
    fi
  }
  local after='{ print } /<script type="module">/ && !done { print LINE; done = 1 }'
  page real '{ print }'
  page removed "${after/LINE/\"      const old = wasm.parseXml(text);\"}"
  page transitions "${after/LINE/\"      const rows = liveChart.getAvailableTransitions();\"}"
  page unstarted '{ gsub(/\.start\(/, ".begin("); print }'
  page unstepped '{ gsub(/\.step\(/, ".advance("); print }'
  page unhashed '{ gsub(/integrity="[^"]*"/, ""); print }'
  page standalone '{ gsub(/dist\/viz-global\.js/, "lib/viz-standalone.js"); print }'
  expect pass "the demo page passes" real "passes"
  expect fail "a call of a function the bindings no longer export fails" removed "wasm.parseXml("
  expect fail "a call of getAvailableTransitions fails" transitions "getAvailableTransitions"
  expect fail "a page that never starts a simulation through the class fails" unstarted ".start("
  expect fail "a page that never steps a simulation through the class fails" unstepped ".step("
  expect fail "a viz.js tag without an integrity attribute fails" unhashed "has no integrity attribute"
  expect fail "a page that loads the file viz.js no longer ships fails" standalone "no viz-global.js script tag"
  find "$dir" -mindepth 1 -delete
  rmdir "$dir"
  echo "$n cases, $failures failed"
  [[ $failures -eq 0 ]]
}

page=""
for arg in "$@"; do
  case "$arg" in
    --self-test) self_test; exit $? ;;
    -*) echo "unknown option: $arg" >&2; exit 2 ;;
    *) page="$arg" ;;
  esac
done
if [[ -z "$page" ]]; then
  page="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)/demo/index.html"
fi
if [[ ! -f "$page" ]]; then
  echo "check-demo: no page at $page" >&2
  exit 2
fi

failed=0
fail() {
  echo "check-demo: $1" >&2
  failed=1
}

# The module script, with the line number of the page before each line.
script="$(awk '
  /<script type="module">/ { inside = 1; next }
  inside && /<\/script>/ { inside = 0 }
  inside { printf "%d:%s\n", NR, $0 }
' "$page")"
if [[ -z "$script" ]]; then
  fail "no <script type=\"module\"> block in $page"
fi

markup="$(grep -E 'innerHTML|outerHTML|insertAdjacentHTML|document\.write' <<<"$script" || true)"
if [[ -n "$markup" ]]; then
  fail "the module script builds HTML from strings; create nodes and set textContent instead:"
  echo "$markup" >&2
fi

handlers="$(grep -E '(^|[^[:alnum:]_.])on[a-z]+=["'\''\\]' <<<"$script" || true)"
if [[ -n "$handlers" ]]; then
  fail "the module script writes inline event handlers; use addEventListener instead:"
  echo "$handlers" >&2
fi

removed="$(grep -E "(^|[^[:alnum:]_.])wasm\.($REMOVED)\(|getAvailableTransitions" <<<"$script" || true)"
if [[ -n "$removed" ]]; then
  fail "the module script calls what the bindings no longer export; read a chart with wasm.Chart and call its methods:"
  echo "$removed" >&2
fi
for call in start step; do
  grep -qF ".$call(" <<<"$script" || fail "the module script never calls .$call( of the class Chart"
done

# The whole start tag, which may span several lines.
viz_tag="$(tr '\n' ' ' <"$page" | grep -oE '<script[^>]*viz-global\.js[^>]*>' || true)"
if [[ -z "$viz_tag" ]]; then
  fail "no viz-global.js script tag in $page"
elif [[ "$viz_tag" == *integrity=* ]]; then
  hash="$(sed -E 's/.*integrity="([^"]*)".*/\1/' <<<"$viz_tag")"
  if ! [[ "$hash" =~ ^sha(256|384|512)-[A-Za-z0-9+/]+=*$ ]]; then
    fail "the integrity attribute of the viz.js tag is not a sha256, sha384 or sha512 hash: $hash"
  fi
  if [[ "$viz_tag" != *'crossorigin="anonymous"'* ]]; then
    fail "the viz.js tag has an integrity attribute but not crossorigin=\"anonymous\""
  fi
  if [[ -n "${VIZ_JS:-}" ]]; then
    algorithm="${hash%%-*}"
    expected="${algorithm}-$(openssl dgst "-$algorithm" -binary "$VIZ_JS" | openssl base64 -A)"
    if [[ "$hash" != "$expected" ]]; then
      fail "the integrity hash of the viz.js tag does not match $VIZ_JS ($expected)"
    fi
  fi
else
  fail "the viz.js script tag has no integrity attribute"
fi

if [[ "$failed" -ne 0 ]]; then
  exit 1
fi
echo "check-demo: $page passes"
