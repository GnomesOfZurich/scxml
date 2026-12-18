#!/usr/bin/env bash
#
# Crafted cases for the two publish jobs of .github/workflows/release.yml:
# publish-crate (its toolchain step and its publish step) and publish-npm
# (its publish step); and for two steps before them: verify's check of the
# branch rules (a release line is asked for by its encoded name) and the
# package job's SBOMs (one per crate, the same bytes on a second run).
#
# publish-crate publishes by crates.io trusted publishing: it asks GitHub for
# the job's OIDC token, exchanges it at crates.io for a token that publishes,
# runs cargo publish with it, revokes it, and compares what crates.io's index
# then lists with the attested file. publish-npm fetches the npm release the
# workflow names, checks it against the SHA-512 the workflow names, checks
# that the attested tarball is a subject of the attestation and the package
# it says it is, publishes that file under the right dist-tag, and compares
# the integrity npm then lists with the attested file.
#
# Each step's script is read out of the workflow (scripts/lib/workflow_yaml.py)
# and run as the runner runs a step that names no shell (bash -e), in a
# directory that holds the attested files where the job downloads them, with
# a recorded curl, cargo, node, sleep and date first on the path. Each case
# sets what they answer and asserts the exit status, a fragment of the
# output, and where it matters what was asked of them. The refusals are the
# contract: every way a publish can fail ends the job by name, and no
# credential reaches the log, an argument list or a file that outlives the
# step.
#
# The recorded curl behaves as curl does where the steps depend on it: an
# HTTP error is exit 22 only under --fail-with-body or --fail, a transient
# error is tried again as often as --retry says, and an answer already
# written to a pipe stays there while a named file is emptied first. It
# records whether a header or a body came from a file, and refuses a
# credential in its arguments, as the recorded cargo refuses a token in its
# own.
#
# Nothing here reaches the network, so what the cases prove is the steps'
# handling of each answer, not that GitHub, crates.io and npm give those
# answers.
#
# Usage: scripts/ci/release-publish-tests.sh

set -uo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WORKFLOW="${RELEASE_WORKFLOW:-$SCRIPT_DIR/../../.github/workflows/release.yml}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/scxml-release-publish.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

# The steps' scripts, and the facts of their jobs the cases check.
python3 -I -B - "$SCRIPT_DIR/../lib" "$WORKFLOW" "$WORK" <<'PY' || { echo "FAIL: the publish steps could not be read from $WORKFLOW" >&2; exit 1; }
import os, sys
sys.path.insert(0, sys.argv[1])
import workflow_yaml as yaml
doc = yaml.read(open(sys.argv[2], encoding="utf-8").read())
jobs = doc.get("jobs")

def named(job, prefix, out):
    steps = [s for s in job.get("steps").items if s.get("name") is not None
             and s.get("name").value.startswith(prefix)]
    if len(steps) != 1:
        sys.exit(f"expected one step named '{prefix}...'")
    open(os.path.join(sys.argv[3], out), "w").write(steps[0].get("run").value)
    return steps[0]

def secret_in_env(job):
    for s in job.get("steps").items:
        env = s.get("env")
        if env is None:
            continue
        for _, value in env.pairs:
            if "secrets." in value.value:
                return "yes"
    return "no"

named(jobs.get("verify"), "The commit is on main or on a release", "branch-step.sh")
named(jobs.get("package"), "Make the SBOMs", "sbom-step.sh")
crate = jobs.get("publish-crate")
step = named(crate, "Publish the crate", "crate-step.sh")
guard = named(crate, "The toolchain is", "guard.sh")
items = crate.get("steps").items
uses = [s.get("uses").value for s in items if s.get("uses") is not None]
# Every script of the job, for the checks that no step of it builds.
open(os.path.join(sys.argv[3], "crate-job.sh"), "w").write(
    "\n".join(s.get("run").value for s in items if s.get("run") is not None))
job_env = crate.get("env")
npm = jobs.get("publish-npm")
npm_step = named(npm, "Publish the attested tarball", "npm-step.sh")
npm_uses = [s.get("uses").value for s in npm.get("steps").items if s.get("uses") is not None]
perms = crate.get("permissions")
npm_perms = npm.get("permissions")
facts = {
    "crate-id-token": perms.get("id-token").value if perms.get("id-token") is not None else "",
    "crate-environment": crate.get("environment").get("name").value,
    "crate-secret-in-env": secret_in_env(crate),
    "crate-shell": step.get("shell").value if step.get("shell") is not None else "unset",
    "crate-actions-not-github's-own": ",".join(u for u in uses if not u.startswith("actions/")) or "none",
    "crate-toolchain": job_env.get("TOOLCHAIN").value if job_env is not None and job_env.get("TOOLCHAIN") is not None else "unset",
    "crate-needs-package": "yes" if crate.get("needs") is not None and any(n.value == "package" for n in crate.get("needs").items) else "no",
    "package-toolchain-output": jobs.get("package").get("outputs").get("toolchain").value if jobs.get("package").get("outputs") is not None and jobs.get("package").get("outputs").get("toolchain") is not None else "unset",
    "crate-first-step-after-checkout": "guard" if items[0].get("uses") is not None and items[0].get("uses").value.startswith("actions/checkout@") and items[1] is guard else "other",
    "crate-guard-shell": guard.get("shell").value if guard.get("shell") is not None else "unset",
    "npm-id-token": npm_perms.get("id-token").value if npm_perms.get("id-token") is not None else "",
    "npm-permissions": ",".join(k.value for k, _ in npm_perms.pairs),
    "npm-environment": npm.get("environment").get("name").value,
    "npm-secret-in-env": secret_in_env(npm),
    "npm-shell": npm_step.get("shell").value if npm_step.get("shell") is not None else "unset",
    "npm-actions-not-github's-own": ",".join(u for u in npm_uses if not u.startswith("actions/")) or "none",
    "npm-checkout": "yes" if any(u.startswith("actions/checkout@") for u in npm_uses) else "no",
}
open(os.path.join(sys.argv[3], "facts"), "w").write("".join(f"{k}={v}\n" for k, v in facts.items()))
PY

AGENT='GnomesOfZurich/scxml release.yml (https://github.com/GnomesOfZurich/scxml)'
VERSION=0.3.0
export JWT='eyJhbGciOiJSUzI1NiJ9.oidc-claims.signature'
export RUNNER_REQUEST='runner-request-token'
# The instant the recorded date calls now, and the two dates it reads.
NOW=1767225600
AHEAD='Thu, 01 Jan 2026 00:05:00 GMT'
BEHIND='Wed, 31 Dec 2025 23:00:00 GMT'

mkdir -p "$WORK/bin"
cat >"$WORK/bin/curl" <<'CURL'
#!/usr/bin/env bash
set -u
for arg in "$@"; do
  case "$arg" in *"$JWT"*|*"$RUNNER_REQUEST"*|*cio_tp_*)
    echo "curl credential-in-arguments" >>"$LOG"
    echo "recorded curl: a credential was passed as an argument" >&2; exit 2 ;;
  esac
done
method=GET; headers=""; data=""; url=""; agent=""; retry=0; time=""; output=""; fail=no; writeout=""
while [ $# -gt 0 ]; do
  case "$1" in
    --silent|--show-error) ;;
    --fail-with-body|--fail) fail=yes ;;
    --max-time) time="$2"; shift ;;
    --retry) retry="$2"; shift ;;
    --request) method="$2"; shift ;;
    --user-agent) agent="$2"; shift ;;
    --output) output="$2"; shift ;;
    --write-out) writeout="$2"; shift ;;
    --header) case "$2" in @*) headers="$headers|@$(cat "${2#@}")" ;; *) headers="$headers|$2" ;; esac; shift ;;
    --data-binary) case "$2" in @*) data="@$(cat "${2#@}")" ;; *) data="$2" ;; esac; shift ;;
    --url) url="$2"; shift ;;
    *) echo "recorded curl: $1 is not an argument the steps are known to pass" >&2; exit 2 ;;
  esac
  shift
done
printf 'curl %s %s retry=[%s] time=[%s] agent=[%s] to=[%s] headers=[%s] data=[%s]\n' "$method" "$url" "$retry" "$time" "$agent" \
  "${output:+file}" "$headers" "$data" >>"$LOG"
# answer STATUS BODY [STATUS BODY]...: what the server says to each attempt.
answer() {
  local left="$retry" status body
  while [ $# -ge 2 ]; do
    status="$1"; body="$2"; shift 2
    if [ "$status" = "unreachable" ]; then echo "curl: (6) Could not resolve host" >&2; exit 6; fi
    if [ -n "$output" ]; then printf '%s' "$body" >"$output"; else printf '%s' "$body"; fi
    case "$status" in
      408|429|500|502|503|504)
        if [ "$left" -gt 0 ] && [ $# -ge 2 ]; then left=$((left - 1)); continue; fi ;;
    esac
    if [ "$writeout" = '%{http_code}' ]; then printf '%s' "$status"; fi
    if [ "$status" -ge 400 ] && [ "$fail" = yes ]; then exit 22; fi
    exit 0
  done
}
# answer_file STATUS FILE: a file's bytes as the body.
answer_file() {
  if [ "$1" -ge 400 ] && [ "$fail" = yes ]; then exit 22; fi
  cp "$2" "$output"; exit 0
}
case "$method $url" in
  "GET https://github.example/oidc?x=1&audience=crates.io")
    if [ -n "${OIDC_FIRST_STATUS:-}" ]; then answer "$OIDC_FIRST_STATUS" "$OIDC_FIRST_BODY" "$OIDC_STATUS" "$OIDC_BODY"; fi
    answer "$OIDC_STATUS" "$OIDC_BODY" ;;
  "POST https://crates.io/api/v1/trusted_publishing/tokens")
    n=$(( $(cat "$COUNTER") + 1 )); echo "$n" >"$COUNTER"
    if [ "$n" -ge "${EXCHANGE_FAIL_AT:-1000}" ]; then answer "$EXCHANGE_STATUS" "$EXCHANGE_BODY"; fi
    answer 200 "${EXCHANGE_OK_BODY-{\"token\":\"cio_tp_$n\"}}" ;;
  "DELETE https://crates.io/api/v1/trusted_publishing/tokens")
    if [ -n "${REVOKE_FIRST_STATUS:-}" ]; then answer "$REVOKE_FIRST_STATUS" "$REVOKE_FIRST_BODY" "$REVOKE_STATUS" "$REVOKE_BODY"; fi
    answer "$REVOKE_STATUS" "$REVOKE_BODY" ;;
  "GET https://index.crates.io/sc/xm/scxml")
    # INDEX says what the index lists for this release: ok the attested
    # file's checksum, other another one, late nothing until the third read,
    # never nothing, missing no file, garbage a line that is not JSON.
    reads="$WORK_DIR/index-reads"; echo x >>"$reads"
    sum=$(sha256sum -- "$WORK_DIR/checkout/attested/scxml-0.3.0.crate"); sum="${sum%% *}"
    older="{\"name\":\"scxml\",\"vers\":\"0.2.3\",\"deps\":[],\"cksum\":\"$(printf 'a%.0s' $(seq 1 64))\",\"features\":{},\"yanked\":false}"
    line() { printf '%s\n{"name":"scxml","vers":"0.3.0","deps":[],"cksum":"%s","features":{},"yanked":false}\n' "$older" "$1"; }
    case "${INDEX:-ok}" in
      ok) answer 200 "$(line "$sum")" ;;
      other) answer 200 "$(line "$(printf 'b%.0s' $(seq 1 64))")" ;;
      late) if [ "$(wc -l <"$reads")" -ge 3 ]; then answer 200 "$(line "$sum")"; else answer 200 "$older"; fi ;;
      never) answer 200 "$older" ;;
      missing) answer 404 '{"errors":[{"detail":"Not Found"}]}' ;;
      garbage) answer 200 "<html>busy</html>" ;;
      flaky) answer 503 "<html>busy</html>" 200 "$(line "$sum")" ;;
    esac ;;
  "GET https://registry.npmjs.org/npm/-/npm-11.21.3.tgz")
    if [ "${NPM_TARBALL:-ok}" = unreachable ]; then echo "curl: (6) Could not resolve host" >&2; exit 6; fi
    answer_file 200 "$WORK_DIR/npm-${NPM_TARBALL:-ok}.tgz" ;;
  "GET https://registry.npmjs.org/@gnomes%2fscxml")
    # PACKUMENT: none (404), older (0.2.3 only), held (0.3.0 too), newer
    # (0.4.0 too, the highest), busy (503), garbage.
    case "${PACKUMENT:-older}" in
      none) answer 404 '{"error":"Not found"}' ;;
      older) answer 200 '{"name":"@gnomes/scxml","dist-tags":{"latest":"0.2.3"},"versions":{"0.2.3":{}}}' ;;
      prerelease) answer 200 '{"name":"@gnomes/scxml","dist-tags":{"latest":"0.2.3"},"versions":{"0.2.3":{},"0.4.0-rc.1":{}}}' ;;
      held) answer 200 '{"name":"@gnomes/scxml","dist-tags":{"latest":"0.3.0"},"versions":{"0.2.3":{},"0.3.0":{}}}' ;;
      newer) answer 200 '{"name":"@gnomes/scxml","dist-tags":{"latest":"0.4.0"},"versions":{"0.2.3":{},"0.4.0":{}}}' ;;
      tenth) answer 200 '{"name":"@gnomes/scxml","dist-tags":{"latest":"0.10.0"},"versions":{"0.2.3":{},"0.10.0":{}}}' ;;
      busy) answer 503 '<html>busy</html>' ;;
      garbage) answer 200 '<html>busy</html>' ;;
    esac ;;
  "GET https://registry.npmjs.org/@gnomes%2fscxml/0.3.0")
    reads="$WORK_DIR/npm-reads"; echo x >>"$reads"
    want="sha512-$(openssl dgst -sha512 -binary "$WORK_DIR/checkout/attested/gnomes-scxml-0.3.0.tgz" | base64 -w 0)"
    case "${LISTED:-ok}" in
      ok) answer 200 "{\"version\":\"0.3.0\",\"dist\":{\"integrity\":\"$want\"}}" ;;
      other) answer 200 '{"version":"0.3.0","dist":{"integrity":"sha512-AAAA"}}' ;;
      late) if [ "$(wc -l <"$reads")" -ge 3 ]; then answer 200 "{\"version\":\"0.3.0\",\"dist\":{\"integrity\":\"$want\"}}"; else answer 404 '{}'; fi ;;
      never) answer 404 '{"error":"Not found"}' ;;
    esac ;;
  *) echo "recorded curl: no answer for $method $url" >&2; exit 2 ;;
esac
CURL
# The recorded cargo: answers cargo publish as CARGO says, ok by default,
# and records the token it was given. limited answers 429 once, then a
# publish; interrupted ends the step with the signal a cancelled run gets
# and stays until it is stopped.
cat >"$WORK/bin/cargo" <<'CARGO'
#!/usr/bin/env bash
# A toolchain named with +X is recorded with every call (none when the call
# names none).
named=none
case "${1:-}" in +*) named="${1#+}"; shift ;; esac
# cargo -vV: the toolchain's release, as $CARGO_RELEASE says, the toolchain
# named by default (fail for a cargo that does not run, unnamed for one that
# names no release).
if [ "$*" = "-vV" ]; then
  echo "cargo -vV toolchain=[$named]" >>"$LOG"
  release="${CARGO_RELEASE:-$named}"
  case "$release" in
    fail) echo "error: toolchain '$named' is not installed" >&2; exit 1 ;;
    unnamed) printf 'cargo 1.100.1 (797e8a9bc 2026-10-01)\nhost: x86_64-unknown-linux-gnu\n' ;;
    *) printf 'cargo %s (797e8a9bc 2026-10-01)\nrelease: %s\ncommit-hash: 797e8a9bca276c1c9f9f738d2a20f484fa4eea9d\nhost: x86_64-unknown-linux-gnu\n' "$release" "$release" ;;
  esac
  exit 0
fi
for arg in "$@"; do
  case "$arg" in --token|*cio_tp_*)
    echo "cargo credential-in-arguments" >>"$LOG"
    echo "recorded cargo: a token was passed as an argument" >&2; exit 2 ;;
  esac
done
echo "cargo $* token=[${CARGO_REGISTRY_TOKEN:-}] toolchain=[$named]" >>"$LOG"
limited() {
  if [ ! -e "$WORK_DIR/limited" ]; then
    touch "$WORK_DIR/limited"
    printf 'error: failed to publish to registry at https://crates.io\n\nCaused by:\n  the remote server responded with an error (status 429 Too Many Requests): %s\n' "$1"
    exit 101
  fi
  echo "Uploaded scxml"
}
many='You have published too many versions of this crate in the last 24 hours.'
case "${CARGO:-ok}" in
  ok) echo "Uploaded scxml" ;;
  uploaded) echo "error: crate version \`scxml@0.3.0\` is already uploaded"; exit 101 ;;
  exists) echo "error: crate scxml@0.3.0 already exists on crates.io index"; exit 101 ;;
  limited) limited "$many Please try again after $AHEAD or email help@crates.io to have your limit increased." ;;
  limited-behind) limited "$many Please try again after $BEHIND or email help@crates.io to have your limit increased." ;;
  limited-unnamed) limited "$many" ;;
  fail) echo "error: failed to publish"; exit 101 ;;
  forbidden) printf 'error: failed to publish scxml to registry at https://crates.io\n\nCaused by:\n  the remote server responded with an error (status 403 Forbidden): not allowed\n'; exit 101 ;;
  interrupted)
    echo $$ >"$WORK_DIR/child.pid"
    until [ -s "$WORK_DIR/step.pid" ]; do :; done
    kill -TERM "$(cat "$WORK_DIR/step.pid")"
    mkfifo "$WORK_DIR/never"; read -r -t 20 _ <>"$WORK_DIR/never"
    echo "cargo outlived the step" >>"$LOG" ;;
esac
CARGO
# The recorded rustup: installs the toolchain it is asked for, or fails as
# RUSTUP says.
cat >"$WORK/bin/rustup" <<'RUSTUP'
#!/usr/bin/env bash
echo "rustup $*" >>"$LOG"
case "${RUSTUP:-ok}" in
  ok) echo "info: installed toolchain $3" ;;
  fail) echo "error: could not download the toolchain $3" >&2; exit 1 ;;
esac
RUSTUP
# The recorded node: runs the npm the step fetched (only --version and
# publish), as NPM says.
cat >"$WORK/bin/node" <<'NODE'
#!/usr/bin/env bash
cli="$1"; shift
case "$cli" in */npm-cli/package/bin/npm-cli.js) ;; *) echo "recorded node: not the fetched npm: $cli" >&2; exit 2 ;; esac
[ -f "$cli" ] || { echo "recorded node: $cli is not there" >&2; exit 2; }
if [ "$*" = "--version" ]; then
  case "${NODE:-ok}" in
    old) echo "ERROR: npm 11.21.3 is known not to run on Node.js v16.20.0." >&2; exit 1 ;;
    *) echo "11.21.3" ;;
  esac
  exit 0
fi
echo "node npm $* id-token=[${ACTIONS_ID_TOKEN_REQUEST_TOKEN:-}]" >>"$LOG"
case "${NPM:-ok}" in
  ok) echo "+ @gnomes/scxml@0.3.0" ;;
  over) echo "npm error You cannot publish over the previously published versions: 0.3.0." >&2; exit 1 ;;
  auth) echo "npm error code ENEEDAUTH" >&2; exit 1 ;;
  interrupted)
    echo $$ >"$WORK_DIR/child.pid"
    until [ -s "$WORK_DIR/step.pid" ]; do :; done
    kill -TERM "$(cat "$WORK_DIR/step.pid")"
    mkfifo "$WORK_DIR/never"; read -r -t 20 _ <>"$WORK_DIR/never"
    echo "npm outlived the step" >>"$LOG" ;;
esac
NODE
# sleep and date: recorded, so no case waits or reads the machine's clock.
printf '#!/usr/bin/env bash\necho "sleep $*" >>"$LOG"\n' >"$WORK/bin/sleep"
cat >"$WORK/bin/date" <<'DATE'
#!/usr/bin/env bash
case "$*" in
  "-u +%s") echo "$NOW" ;;
  "-u -d $AHEAD +%s") echo $((NOW + 300)) ;;
  "-u -d $BEHIND +%s") echo $((NOW - 3600)) ;;
  *) exit 1 ;;
esac
DATE
chmod +x "$WORK/bin/curl" "$WORK/bin/cargo" "$WORK/bin/rustup" "$WORK/bin/node" "$WORK/bin/sleep" "$WORK/bin/date"
export NOW AHEAD BEHIND

# Two npm releases the recorded registry serves: one whose SHA-512 the step
# is made to name (ok), and one it is not (other). The step's own SHA-512 is
# that of the real npm 11.21.3, which neither is.
mkdir -p "$WORK/npm-src/package/bin"
printf '// npm\n' >"$WORK/npm-src/package/bin/npm-cli.js"
tar -czf "$WORK/npm-ok.tgz" -C "$WORK/npm-src" package
printf '// another\n' >"$WORK/npm-src/package/bin/npm-cli.js"
tar -czf "$WORK/npm-other.tgz" -C "$WORK/npm-src" package
NPM_OK_SHA512=$(sha512sum -- "$WORK/npm-ok.tgz" | cut -d' ' -f1)
REAL_SHA512=$(sed -n 's/^npm_sha512=\([0-9a-f]*\)$/\1/p' "$WORK/npm-step.sh")
sed "s/^npm_sha512=[0-9a-f]*$/npm_sha512=$NPM_OK_SHA512/" "$WORK/npm-step.sh" >"$WORK/npm-step-ok.sh"

passed=0
failed=0

# A package tarball: package/package.json with NAME, VERSION and REPO.
tarball() {
  local dir="$WORK/pkg-src" out="$1" name="$2" version="$3" repo="$4"
  rm -rf "$dir"; mkdir -p "$dir/package"
  printf '{"name":"%s","version":"%s","repository":{"type":"git","url":"%s"}}\n' "$name" "$version" "$repo" >"$dir/package/package.json"
  printf 'wasm\n' >"$dir/package/scxml_bg.wasm"
  tar -czf "$out" -C "$dir" package
}

# The subjects attest hands on, for the attested files as they now are.
subjects() {
  local f s out="[" sep=""
  for f in "$WORK/checkout/attested/"*.crate "$WORK/checkout/attested/"*.tgz; do
    [ -f "$f" ] || continue
    s=$(sha256sum -- "$f"); s="${s%% *}"
    out="$out$sep{\"name\":\"${f##*/}\",\"sha256\":\"$s\"}"; sep=","
  done
  printf '%s{"name":"sbom.cdx.json","sha256":"%s"}]' "$out$sep" "$(printf 'c%.0s' $(seq 1 64))"
}

# The answers of a run in which everything works; a case changes what it is
# about.
reset() {
  export LOG="$WORK/requests.log" COUNTER="$WORK/counter" WORK_DIR="$WORK"
  : >"$LOG"; echo 0 >"$COUNTER"
  rm -rf "$WORK/runner" "$WORK/checkout" "$WORK/never" "$WORK/step.pid" "$WORK/child.pid" "$WORK/limited" "$WORK/index-reads" "$WORK/npm-reads"
  mkdir -p "$WORK/runner" "$WORK/checkout/attested"
  # The attested files, where the jobs' download step puts them.
  printf 'the package of scxml\n' >"$WORK/checkout/attested/scxml-$VERSION.crate"
  tarball "$WORK/checkout/attested/gnomes-scxml-$VERSION.tgz" @gnomes/scxml "$VERSION" https://github.com/GnomesOfZurich/scxml
  export TAG="v$VERSION"
  SUBJECTS=$(subjects); export SUBJECTS
  # What the runner hands a job with id-token: write, given to the step
  # under its own names by the Python program that runs it.
  export OIDC_URL='https://github.example/oidc?x=1' OIDC_REQUEST="$RUNNER_REQUEST"
  export OIDC_STATUS=200 OIDC_BODY="{\"count\":1,\"value\":\"$JWT\"}"
  export EXCHANGE_STATUS=400 EXCHANGE_BODY='' REVOKE_STATUS=204 REVOKE_BODY=''
  unset EXCHANGE_FAIL_AT EXCHANGE_OK_BODY OIDC_FIRST_STATUS OIDC_FIRST_BODY REVOKE_FIRST_STATUS REVOKE_FIRST_BODY
  unset CARGO INDEX NPM NODE NPM_TARBALL PACKUMENT LISTED CARGO_RELEASE RUSTUP
  # The release the package job built with, which the job's env hands on.
  export TOOLCHAIN=1.100.1
}

# run_ STEP NAME EXPECTED_EXIT FRAGMENT: run a step and judge its output.
run_() {
  local script="$1" name="$2" want="$3" fragment="$4" status
  python3 -I -B - "$WORK" "$WORK/$script" >"$WORK/out" 2>&1 <<'PY'
import os, subprocess, sys
work = sys.argv[1]
env = dict(os.environ, PATH=os.path.join(work, "bin") + os.pathsep + os.environ["PATH"],
           RUNNER_TEMP=os.path.join(work, "runner"))
for name, source in (("ACTIONS_ID_TOKEN_REQUEST_URL", "OIDC_URL"), ("ACTIONS_ID_TOKEN_REQUEST_TOKEN", "OIDC_REQUEST")):
    env.pop(name, None)
    if source in env:
        env[name] = env[source]
# A step that names no shell is run by the runner as bash -e {0}.
step = subprocess.Popen(["bash", "-e", sys.argv[2]], env=env, cwd=os.path.join(work, "checkout"))
open(os.path.join(work, "step.pid"), "w").write(str(step.pid))
code = step.wait()
# A step the signal killed is not a step that left with the signal's status.
sys.exit(code if code >= 0 else 99)
PY
  status=$?
  if [ "$status" -ne "$want" ] || ! grep -qF -- "$fragment" "$WORK/out"; then
    failed=$((failed + 1))
    echo "FAIL: $name: wanted exit $want with '$fragment', got exit $status:" >&2
    sed 's/^/    /' "$WORK/out" >&2
    return
  fi
  # A credential appears in the log only where the runner is told to mask it.
  if grep -qE "cio_tp_|$JWT|$RUNNER_REQUEST" < <(grep -v '^::add-mask::' "$WORK/out"); then
    failed=$((failed + 1))
    echo "FAIL: $name: a credential reached the log unmasked" >&2
    return
  fi
  # No credential was an argument of curl or cargo.
  if grep -q 'credential-in-arguments' "$LOG"; then
    failed=$((failed + 1))
    echo "FAIL: $name: a credential was passed as an argument" >&2
    return
  fi
  # Nothing the step fetched or wrote stays in the runner's temporary directory.
  if [ -n "$(ls -A "$WORK/runner")" ]; then
    failed=$((failed + 1))
    echo "FAIL: $name: files left in RUNNER_TEMP: $(ls -A "$WORK/runner")" >&2
    return
  fi
  passed=$((passed + 1))
}
crate_() { run_ crate-step.sh "$@"; }
npm_() { run_ npm-step-ok.sh "$@"; }

# logged_ NAME FRAGMENT [COUNT]: the requests hold FRAGMENT (COUNT times).
logged_() {
  local count
  count=$(grep -cF -- "$2" "$LOG")
  if { [ $# -eq 3 ] && [ "$count" -eq "$3" ]; } || { [ $# -eq 2 ] && [ "$count" -gt 0 ]; }; then
    passed=$((passed + 1))
  else
    failed=$((failed + 1))
    echo "FAIL: $1: '$2' requested $count time(s)${3:+, wanted $3}:" >&2
    sed 's/^/    /' "$LOG" >&2
  fi
}

# printed_ NAME FRAGMENT: the output of the last run holds FRAGMENT.
printed_() {
  if grep -qF -- "$2" "$WORK/out"; then passed=$((passed + 1)); else
    failed=$((failed + 1)); echo "FAIL: $1: the output does not hold '$2'" >&2
  fi
}

# quiet_ NAME FRAGMENT: the output of the last run does not hold FRAGMENT.
quiet_() {
  if grep -qF -- "$2" "$WORK/out"; then
    failed=$((failed + 1)); echo "FAIL: $1: the output holds '$2'" >&2
  else passed=$((passed + 1)); fi
}

# ── The jobs ──────────────────────────────────────────────────────
fact_() {
  if grep -qxF -- "$2" "$WORK/facts"; then passed=$((passed + 1)); else
    failed=$((failed + 1)); echo "FAIL: $1: the job does not have $2:" >&2; sed 's/^/    /' "$WORK/facts" >&2
  fi
}
fact_ "publish-crate may ask for an OIDC token" "crate-id-token=write"
fact_ "it runs in the environment the crate's settings name" "crate-environment=release"
fact_ "no step of it is handed a stored secret" "crate-secret-in-env=no"
fact_ "its publish step names no shell, so the runner's is bash -e, as here" "crate-shell=unset"
fact_ "every action of it is GitHub's own" "crate-actions-not-github's-own=none"
fact_ "its toolchain is the release the package job built with" 'crate-toolchain=${{ needs.package.outputs.toolchain }}'
fact_ "so it waits for the package job" "crate-needs-package=yes"
fact_ "which names that release as an output" 'package-toolchain-output=${{ steps.toolchain.outputs.release }}'
fact_ "the toolchain is checked by the first step after the checkout" "crate-first-step-after-checkout=guard"
fact_ "the toolchain step names no shell either" "crate-guard-shell=unset"
fact_ "publish-npm may ask for an OIDC token" "npm-id-token=write"
fact_ "and for nothing else" "npm-permissions=id-token"
fact_ "it runs in the environment the package's settings name" "npm-environment=release"
fact_ "no step of it is handed a stored secret" "npm-secret-in-env=no"
fact_ "its publish step names no shell" "npm-shell=unset"
fact_ "every action of it is GitHub's own" "npm-actions-not-github's-own=none"
fact_ "it checks out no repository code" "npm-checkout=no"
for s in crate-step.sh npm-step.sh; do
  if grep -qE 'secrets\.|\$\{\{' "$WORK/$s"; then
    failed=$((failed + 1)); echo "FAIL: $s names an expression or a secret" >&2
  else passed=$((passed + 1)); fi
done
# No step of publish-crate builds: every cargo package and cargo publish in
# it passes --no-verify, and it runs no other cargo command that compiles.
sed 's/cargo +"\$TOOLCHAIN"/cargo/g' "$WORK/crate-job.sh" >"$WORK/crate-job-calls.sh"
if grep -qE 'cargo (package|publish)' "$WORK/crate-job-calls.sh" \
   && ! grep -qv -- '--no-verify' < <(grep -E 'cargo (package|publish)' "$WORK/crate-job-calls.sh") \
   && ! grep -qE 'cargo (build|test|check|run|install|clippy|doc|bench)( |$)' "$WORK/crate-job-calls.sh"; then
  passed=$((passed + 1))
else
  failed=$((failed + 1)); echo "FAIL: a step of publish-crate builds (a cargo package or publish without --no-verify, or a build command)" >&2
fi
if grep -qE 'npm (install|i|ci) |npx ' "$WORK/npm-step.sh"; then
  failed=$((failed + 1)); echo "FAIL: the npm publish step installs from a registry" >&2
else passed=$((passed + 1)); fi

# ── The toolchain is the release the package job built with ─────
# guard_ NAME EXIT FRAGMENT: run the toolchain step with the job's TOOLCHAIN,
# the recorded rustup installing as $RUSTUP says and the recorded cargo
# answering cargo -vV as $CARGO_RELEASE says.
guard_() {
  local name="$1" want="$2" fragment="$3" status
  python3 -I -B - "$WORK" >"$WORK/out" 2>&1 <<'PY'
import os, subprocess, sys
work = sys.argv[1]
env = dict(os.environ, PATH=os.path.join(work, "bin") + os.pathsep + os.environ["PATH"],
           RUNNER_TEMP=os.path.join(work, "runner"))
sys.exit(subprocess.run(["bash", "-e", os.path.join(work, "guard.sh")], env=env,
                        cwd=os.path.join(work, "checkout")).returncode)
PY
  status=$?
  if [ "$status" -eq "$want" ] && grep -qF -- "$fragment" "$WORK/out"; then passed=$((passed + 1)); else
    failed=$((failed + 1))
    echo "FAIL: $name: wanted exit $want with '$fragment', got exit $status:" >&2
    sed 's/^/    /' "$WORK/out" >&2
  fi
}
reset
guard_ "the release the package job named passes" 0 "OK: the toolchain is 1.100.1, the release the package job built the crate with."
printed_ "and what cargo says is in the log" "release: 1.100.1"
logged_ "rustup installs that release by name" "rustup toolchain install 1.100.1 --profile minimal" 1
logged_ "and cargo is asked for it by name" "cargo -vV toolchain=[1.100.1]" 1
reset; printf '[toolchain]\nchannel = "stable"\n' >"$WORK/checkout/rust-toolchain.toml"
guard_ "the release is the package job's, whatever rust-toolchain.toml names" 0 "OK: the toolchain is 1.100.1"
reset; export CARGO_RELEASE=1.100.2
guard_ "another release stops the job by name" 1 "::error::refused: the toolchain is 1.100.2 and the package job built the crate with 1.100.1; nothing was packaged or published."
reset; export RUSTUP=fail
guard_ "a release rustup cannot install stops the job by name" 1 "::error::refused: rustup could not install the toolchain 1.100.1; nothing was packaged or published."
logged_ "and cargo is not asked" "cargo -vV" 0
reset; export CARGO_RELEASE=fail
guard_ "a cargo that does not run stops the job by name" 1 "::error::refused: cargo did not run, so the toolchain 1.100.1 is not installed"
reset; export CARGO_RELEASE=unnamed
guard_ "a cargo that names no release stops the job" 1 "refused: the toolchain is of no release cargo names and the package job built the crate with 1.100.1"
for moving in stable beta nightly nightly-2026-11-13 1.100 1.100.1-beta.2 '' ' 1.100.1' $'1.100.1\nstable' '1.100.1;stable'; do
  reset; export TOOLCHAIN="$moving"
  guard_ "a toolchain that is no exact release stops the job ($(printf '%q' "$moving"))" 1 "::error::refused: the package job names no exact release (X.Y.Z) as its toolchain; nothing was packaged or published."
  logged_ "and installs nothing ($(printf '%q' "$moving"))" "rustup" 0
done
reset; unset TOOLCHAIN
guard_ "a job that is handed no toolchain stops" 1 "names no exact release (X.Y.Z) as its toolchain"

# ── The crate, with a token of its own ────────────────────────────
reset
crate_ "a release publishes the crate" 0 "Uploaded scxml"
logged_ "the crate is published once" "cargo publish --locked -p scxml --no-verify token=" 1
logged_ "with a token of its own" "cargo publish --locked -p scxml --no-verify token=[cio_tp_1]" 1
logged_ "by the release the package job built with, named" "cargo publish --locked -p scxml --no-verify token=[cio_tp_1] toolchain=[1.100.1]" 1
logged_ "the token is revoked" "curl DELETE https://crates.io/api/v1/trusted_publishing/tokens" 1
logged_ "GitHub is asked for the crates.io audience with the runner's token, from a file" \
  "curl GET https://github.example/oidc?x=1&audience=crates.io retry=[2] time=[30] agent=[] to=[file] headers=[|@Authorization: bearer $RUNNER_REQUEST]"
logged_ "crates.io is handed GitHub's token as jwt from a file, told who asks, and asked once" \
  "curl POST https://crates.io/api/v1/trusted_publishing/tokens retry=[0] time=[30] agent=[$AGENT] to=[] headers=[|Content-Type: application/json] data=[@{"
logged_ "the body is the JSON crates.io reads" "\"jwt\": \"$JWT\""
logged_ "a token is revoked by presenting it, from a file, and crates.io is told who asks" \
  "curl DELETE https://crates.io/api/v1/trusted_publishing/tokens retry=[2] time=[30] agent=[$AGENT] to=[file] headers=[|@Authorization: Bearer cio_tp_1]" 1
if [ "$(grep -nE 'tokens retry|cargo publish|index.crates.io' "$LOG" | sed -n '1,4p' | cut -d' ' -f2 | tr '\n' ' ')" = "POST publish DELETE GET " ]; then
  passed=$((passed + 1))
else
  failed=$((failed + 1)); echo "FAIL: the token is not issued, used and revoked, and the crate then compared, in that order:" >&2; sed 's/^/    /' "$LOG" >&2
fi

# ── An exchange that fails ends the job before the crate ──────────
reset; unset OIDC_URL
crate_ "a job without the OIDC permission is refused" 1 "::error::refused: this job cannot ask GitHub for an OIDC token; it needs 'permissions: id-token: write'."
logged_ "and publishes nothing" "cargo publish" 0
logged_ "and asks nobody" "curl" 0
reset; export OIDC_REQUEST=''
crate_ "an empty request token is refused" 1 "this job cannot ask GitHub for an OIDC token"
reset; export OIDC_STATUS=unreachable
crate_ "GitHub unreachable is named" 1 "::error::refused: GitHub gave this job no OIDC token (curl exit 6)"
logged_ "and crates.io is not asked" "curl POST" 0
printed_ "the crate is named" "::error::scxml was not published."
reset; export OIDC_STATUS=403 OIDC_BODY='{"message":"forbidden"}'
crate_ "a refusal by GitHub is named with its answer" 1 'GitHub gave this job no OIDC token (curl exit 22): {"message":"forbidden"}'
reset; export OIDC_BODY='{"count":0}'
crate_ "an answer from GitHub without a token is named" 1 "::error::refused: GitHub's answer to the OIDC token request holds no token."
reset; export OIDC_BODY='{"value":""}'
crate_ "an empty token from GitHub is named" 1 "holds no token"
reset; export OIDC_BODY='{"value":42}'
crate_ "a token from GitHub that is not a string is named" 1 "holds no token"
reset; export OIDC_BODY='<html>rate limited</html>'
crate_ "an answer from GitHub that is not JSON is named" 1 "holds no token"
logged_ "and crates.io is not asked" "curl POST" 0
reset; export OIDC_FIRST_STATUS=503 OIDC_FIRST_BODY='{"value":"not-the-token"}'
crate_ "a failed attempt that looks like an answer is not the answer" 0 "Uploaded scxml"
logged_ "the token sent to crates.io is the second attempt's" "\"jwt\": \"$JWT\"" 1
logged_ "and never the first's" "not-the-token" 0
reset; export EXCHANGE_FAIL_AT=1 EXCHANGE_STATUS=unreachable
crate_ "crates.io unreachable is named" 1 "::error::refused: crates.io issued no trusted-publishing token (curl exit 6)"
reset; export EXCHANGE_FAIL_AT=1 EXCHANGE_BODY='{"errors":[{"detail":"No matching Trusted Publishing config found"}]}'
crate_ "a refusal by crates.io is named with its reason" 1 \
  "refused: crates.io issued no trusted-publishing token (curl exit 22): No matching Trusted Publishing config found."
printed_ "a refusal points at the settings" "must name GnomesOfZurich/scxml, release.yml and the release environment."
logged_ "and nothing is published" "cargo publish" 0
reset; export EXCHANGE_FAIL_AT=1 EXCHANGE_STATUS=502 EXCHANGE_BODY='<html>Bad Gateway</html>'
crate_ "an answer that is not JSON is printed as it stands" 1 "(curl exit 22): <html>Bad Gateway</html>."
logged_ "and the exchange is not tried again" "curl POST" 1
reset; export EXCHANGE_FAIL_AT=1 EXCHANGE_BODY=$'{"errors":[{"detail":"no\\n::add-mask::x\\u001b[31m"}]}'
crate_ "a reason is one line of printable text" 1 "(curl exit 22): no ::add-mask::x [31m."
reset; export EXCHANGE_OK_BODY='{"ok":true}'
crate_ "a 200 from crates.io without a token is named" 1 "::error::refused: crates.io answered the token exchange with no token."
reset; export EXCHANGE_OK_BODY='{"token":["a"]}'
crate_ "a token from crates.io that is not a string is named" 1 "answered the token exchange with no token"

# ── What cargo answers ────────────────────────────────────────────
reset; export CARGO=uploaded
crate_ "a crate already uploaded is skipped" 0 "::notice::scxml already published; skipping"
logged_ "and its token is revoked" "curl DELETE" 1
logged_ "and it is compared with its attested file" "curl GET https://index.crates.io/sc/xm/scxml" 1
reset; export CARGO=exists
crate_ "cargo's own wording is a skip too" 0 "::notice::scxml already published; skipping"
reset; export CARGO=limited
crate_ "a rate limit waits until the time crates.io names" 0 "::notice::scxml rate-limited; sleeping 310s"
logged_ "then publishes with a token of its own" "cargo publish --locked -p scxml --no-verify token=[cio_tp_2]" 1
logged_ "both tokens are revoked" "curl DELETE" 2
reset; export CARGO=limited-behind
crate_ "a named time that has passed waits two minutes" 0 "::notice::scxml rate-limited; sleeping 120s"
reset; export CARGO=limited-unnamed
crate_ "a rate limit that names no time waits two minutes" 0 "::notice::scxml rate-limited; sleeping 120s"
reset; export CARGO=fail
crate_ "a failed publish stops the job by name" 1 "::error::publishing scxml failed"
logged_ "its token is revoked" "curl DELETE" 1
reset; export CARGO=forbidden
crate_ "a crate that does not trust the workflow stops the job by name" 1 \
  "::error::crates.io refused the token for scxml: its Trusted Publishing settings may not name GnomesOfZurich/scxml"

# ── A token that outlives nothing ─────────────────────────────────
reset; export REVOKE_STATUS=401 REVOKE_BODY='{"errors":[{"detail":"Invalid authorization header"}]}'
crate_ "a token that is not revoked is a warning, not a stop" 0 \
  "::warning::the token issued to publish scxml was not revoked (curl exit 22): Invalid authorization header; it ends by itself when its short lifetime runs out."
reset; export REVOKE_FIRST_STATUS=503 REVOKE_FIRST_BODY='<html>busy</html>'
crate_ "a revocation that works at the second attempt is no warning" 0 "Uploaded scxml"
quiet_ "nothing is warned of" "::warning::"
reset; export CARGO=interrupted
crate_ "a run stopped in the middle of an upload leaves with the signal's status" 143 ""
if kill -0 "$(cat "$WORK/child.pid")" 2>/dev/null; then
  failed=$((failed + 1)); echo "FAIL: cargo is stopped with the step: it is still running" >&2
  kill "$(cat "$WORK/child.pid")"
else passed=$((passed + 1)); fi
logged_ "the token of the upload under way is revoked, asked once and briefly" \
  "curl DELETE https://crates.io/api/v1/trusted_publishing/tokens retry=[0] time=[5] agent=[$AGENT] to=[file] headers=[|@Authorization: Bearer cio_tp_1]" 1
logged_ "and the step did not wait for cargo to end by itself" "cargo outlived the step" 0
reset; export CARGO=interrupted REVOKE_STATUS=500 REVOKE_BODY='<html>busy</html>'
crate_ "a stopped run whose token is not revoked says so" 143 \
  "::warning::the token issued to publish scxml was not revoked on the way out; it ends by itself when its short lifetime runs out."

# ── What crates.io holds is the attested file ─────────────────────
reset
crate_ "the crate is compared with its attested file" 0 "OK: crates.io holds the attested scxml 0.3.0 ($(sha256sum -- "$WORK/checkout/attested/scxml-0.3.0.crate" | cut -d' ' -f1))."
logged_ "at the crate's own index file, and told who asks" \
  "curl GET https://index.crates.io/sc/xm/scxml retry=[2] time=[30] agent=[$AGENT] to=[file] headers=[] data=[]" 1
reset; export INDEX=other
crate_ "a published crate that is not the attested file stops the job by name" 1 \
  "::error::refused: crates.io holds scxml 0.3.0 with SHA-256 $(printf 'b%.0s' $(seq 1 64)), and the attested file has $(sha256sum -- "$WORK/checkout/attested/scxml-0.3.0.crate" | cut -d' ' -f1). They are not the same file"
reset; export CARGO=uploaded INDEX=other
crate_ "a crate already there that is not the attested file stops the job by name" 1 \
  "::error::refused: crates.io holds scxml 0.3.0 with SHA-256 $(printf 'b%.0s' $(seq 1 64))"
printed_ "after cargo said it was there" "::notice::scxml already published; skipping"
reset; export INDEX=late
crate_ "a version the index lists a moment later is waited for" 0 "OK: crates.io holds the attested scxml 0.3.0"
logged_ "it is read until it lists the version" "curl GET https://index.crates.io/sc/xm/scxml" 3
logged_ "30 seconds apart" "sleep 30" 2
reset; export INDEX=never
crate_ "a version the index never lists stops the job by name" 1 \
  "::error::refused: crates.io's index did not list scxml 0.3.0 in 10 reads (curl exit 0)"
reset; export INDEX=missing
crate_ "a crate the index does not know stops the job by name" 1 "did not list scxml 0.3.0 in 10 reads (curl exit 22)"
reset; export INDEX=garbage
crate_ "an index answer that is not the index stops the job by name" 1 "did not list scxml 0.3.0 in 10 reads (curl exit 0)"
reset; export INDEX=flaky
crate_ "an index answer that came at the second attempt is read alone" 0 "OK: crates.io holds the attested scxml 0.3.0"
reset; rm "$WORK/checkout/attested/scxml-0.3.0.crate"
crate_ "no attested crate is refused before anything is asked" 1 "::error::refused: the attested files hold 0 packages of scxml, not one."
logged_ "nobody is asked" "curl" 0
reset; printf 'another\n' >"$WORK/checkout/attested/scxml-0.3.1.crate"
crate_ "two attested crates are refused" 1 "::error::refused: the attested files hold 2 packages of scxml, not one."
logged_ "nothing is published" "cargo publish" 0

# ── npm: the npm that publishes is the one the workflow names ─────
reset
npm_ "a release publishes the attested tarball" 0 "OK: npm holds the attested @gnomes/scxml 0.3.0 (sha512-"
logged_ "the npm release is fetched from the registry" "curl GET https://registry.npmjs.org/npm/-/npm-11.21.3.tgz" 1
logged_ "the file published is the attested tarball, named as a path, with provenance, under latest, running no script" \
  "node npm publish ./attested/gnomes-scxml-0.3.0.tgz --provenance --access public --tag latest --ignore-scripts id-token=[$RUNNER_REQUEST]" 1
logged_ "what npm holds is read after the publish" "curl GET https://registry.npmjs.org/@gnomes%2fscxml/0.3.0" 1
reset
run_ npm-step.sh "an npm whose SHA-512 is not the one the workflow names is refused" 1 \
  "::error::refused: the npm 11.21.3 tarball is not the one whose SHA-512 this workflow names; nothing was published."
logged_ "and nothing is published" "node npm publish" 0
if [ "$REAL_SHA512" = e427fe8c4f9772d6e11ffce338ea970be8adcbb79e73f4e4938425dfcb5feb0fb586da76c183c7984e1cd51d44b370d8db6ec0735e3e48bae5609c2406271b4e ]; then
  passed=$((passed + 1))
else
  failed=$((failed + 1)); echo "FAIL: the step names another SHA-512 for npm 11.21.3 than the registry's published integrity: $REAL_SHA512" >&2
fi
reset; export NPM_TARBALL=other
npm_ "a different npm tarball is refused" 1 "is not the one whose SHA-512 this workflow names"
reset; export NPM_TARBALL=unreachable
npm_ "an npm that cannot be fetched is refused" 1 "::error::refused: npm 11.21.3 could not be fetched; nothing was published."
reset; export NODE=old
npm_ "an npm the runner's node cannot run is refused" 1 "::error::refused: npm 11.21.3 does not run here"
logged_ "and nothing is published" "node npm publish" 0

# ── npm: the file is the attested tarball ─────────────────────────
reset; SUBJECTS=$(printf '[{"name":"scxml-0.3.0.crate","sha256":"%s"}]' "$(printf '%064d' 0 | tr 0 d)"); export SUBJECTS
npm_ "a tarball that is not a subject of the attestation is refused" 1 "::error::refused: gnomes-scxml-0.3.0.tgz ("
logged_ "and npm is not even fetched" "curl" 0
reset; rm "$WORK/checkout/attested/gnomes-scxml-0.3.0.tgz"
npm_ "no attested tarball is refused" 1 "::error::refused: the attested files hold 0 tarballs"
reset; tarball "$WORK/checkout/attested/gnomes-scxml-0.3.1.tgz" @gnomes/scxml 0.3.1 https://github.com/GnomesOfZurich/scxml
npm_ "a second tarball is refused" 1 "::error::refused: the attested files hold 2 tarballs"
reset; tarball "$WORK/checkout/attested/gnomes-scxml-0.3.0.tgz" @attacker/scxml 0.3.0 https://github.com/GnomesOfZurich/scxml; SUBJECTS=$(subjects); export SUBJECTS
npm_ "a tarball of another package is refused" 1 "does not name @gnomes/scxml 0.3.0 of https://github.com/GnomesOfZurich/scxml"
reset; tarball "$WORK/checkout/attested/gnomes-scxml-0.3.0.tgz" @gnomes/scxml 0.3.1 https://github.com/GnomesOfZurich/scxml; SUBJECTS=$(subjects); export SUBJECTS
npm_ "a tarball of another version is refused" 1 "does not name @gnomes/scxml 0.3.0"
reset; tarball "$WORK/checkout/attested/gnomes-scxml-0.3.0.tgz" @gnomes/scxml 0.3.0 https://github.com/someone/scxml; SUBJECTS=$(subjects); export SUBJECTS
npm_ "a tarball of another repository is refused" 1 "does not name @gnomes/scxml 0.3.0 of https://github.com/GnomesOfZurich/scxml"
reset; tarball "$WORK/checkout/attested/gnomes-scxml-0.3.0.tgz" @gnomes/scxml 0.3.0 git+https://github.com/GnomesOfZurich/scxml.git; SUBJECTS=$(subjects); export SUBJECTS
npm_ "the git+ and .git spellings of the repository are the repository" 0 "OK: npm holds the attested"

# ── npm: the dist-tag ─────────────────────────────────────────────
reset; export PACKUMENT=none
npm_ "a first version is latest" 0 "Publishing @gnomes/scxml 0.3.0 with dist-tag latest"
reset; export PACKUMENT=newer
npm_ "a version below the highest is published under its line's tag" 0 "Publishing @gnomes/scxml 0.3.0 with dist-tag release-0.3"
logged_ "and latest is not moved back" "--tag release-0.3 " 1
reset; export PACKUMENT=tenth
npm_ "versions compare as versions, not as text" 0 "with dist-tag release-0.3"
reset; export PACKUMENT=prerelease
npm_ "a prerelease does not count as higher" 0 "with dist-tag latest"
reset; export PACKUMENT=busy
npm_ "a registry that does not answer is refused" 1 "::error::refused: npm did not say what it holds of @gnomes/scxml (503)"
logged_ "and nothing is published" "node npm publish" 0
reset; export PACKUMENT=garbage
npm_ "a registry answer that is not a package document is refused" 1 "is not a package document"

# ── npm: a version already there, and what npm holds ──────────────
reset; export PACKUMENT=held
npm_ "a version npm holds is compared, not published" 0 "::notice::@gnomes/scxml 0.3.0 is on npm already; it is compared, not published"
logged_ "nothing is published" "node npm publish" 0
printed_ "and the comparison passes" "OK: npm holds the attested @gnomes/scxml 0.3.0"
reset; export PACKUMENT=held LISTED=other
npm_ "a version npm holds that is not the attested file stops the job by name" 1 \
  "::error::refused: npm holds @gnomes/scxml 0.3.0 with integrity sha512-AAAA, and the attested file has sha512-"
reset; export LISTED=other
npm_ "a published version that is not the attested file stops the job by name" 1 "They are not the same file"
reset; export NPM=over
npm_ "a publish npm refuses as already there is compared" 0 "::notice::@gnomes/scxml 0.3.0 was published meanwhile; it is compared"
reset; export NPM=over LISTED=other
npm_ "and stops by name when it is not the attested file" 1 "They are not the same file"
reset; export NPM=auth
npm_ "a publish that fails stops the job by name" 1 "::error::npm publish of @gnomes/scxml 0.3.0 failed (exit 1)"
logged_ "and nothing is compared" "curl GET https://registry.npmjs.org/@gnomes%2fscxml/0.3.0" 0
reset; export LISTED=late
npm_ "a version npm lists a moment later is waited for" 0 "OK: npm holds the attested"
logged_ "30 seconds apart" "sleep 30" 2
reset; export LISTED=never
npm_ "a version npm never lists stops the job by name" 1 "::error::refused: npm did not list @gnomes/scxml 0.3.0 in 10 reads (404)"
reset; export NPM=interrupted
npm_ "a run stopped in the middle of a publish leaves with the signal's status" 143 ""
if kill -0 "$(cat "$WORK/child.pid")" 2>/dev/null; then
  failed=$((failed + 1)); echo "FAIL: npm is stopped with the step: it is still running" >&2
  kill "$(cat "$WORK/child.pid")"
else passed=$((passed + 1)); fi
logged_ "and the step did not wait for npm to end by itself" "npm outlived the step" 0

# ── verify: the rules of a release line are asked for by its encoded name ──
# A recorded gh answers the rules of main and of release/0.3.x only under
# the encoded path; a recorded git puts the commit on ON_BRANCH alone.
mkdir -p "$WORK/branch-bin"
cat >"$WORK/branch-bin/gh" <<'GH'
#!/usr/bin/env bash
echo "gh $*" >>"$LOG"
case "$3" in
  repos/GnomesOfZurich/scxml/rules/branches/main|repos/GnomesOfZurich/scxml/rules/branches/release%2F0.3.x)
    printf 'pull_request\nnon_fast_forward\ndeletion\n' ;;
  *) echo "gh: Not Found (HTTP 404)" >&2; exit 1 ;;
esac
GH
cat >"$WORK/branch-bin/git" <<'GIT'
#!/usr/bin/env bash
echo "git $*" >>"$LOG"
case "$1" in
  fetch) exit 0 ;;
  merge-base) [ "$4" = "$ON_BRANCH" ] ;;
  for-each-ref) echo origin/release/0.3.x ;;
  *) exit 2 ;;
esac
GIT
chmod +x "$WORK/branch-bin/gh" "$WORK/branch-bin/git"
# branch_ NAME EXPECTED_EXIT FRAGMENT: the branch step, the commit on ON_BRANCH.
branch_() {
  local status
  : >"$LOG"; : >"$WORK/branch-output"
  (cd "$WORK/checkout" && PATH="$WORK/branch-bin:$PATH" GITHUB_REPOSITORY=GnomesOfZurich/scxml \
    GITHUB_SHA=0123456789abcdef0123456789abcdef01234567 TAG=v0.3.1 GITHUB_OUTPUT="$WORK/branch-output" \
    bash -e "$WORK/branch-step.sh") >"$WORK/out" 2>&1
  status=$?
  if [ "$status" -ne "$2" ] || ! grep -qF -- "$3" "$WORK/out"; then
    failed=$((failed + 1)); echo "FAIL: $1: wanted exit $2 with '$3', got exit $status:" >&2; sed 's/^/    /' "$WORK/out" >&2
  else passed=$((passed + 1)); fi
}
reset; export ON_BRANCH=origin/release/0.3.x
branch_ "a commit on a protected release line is admitted" 0 "is on release/0.3.x"
logged_ "release/0.3.x is asked for as release%2F0.3.x" "rules/branches/release%2F0.3.x" 1
logged_ "and never with a bare slash in the path" "rules/branches/release/0.3.x" 0
reset; export ON_BRANCH=origin/main
branch_ "a commit on a protected main is admitted" 0 "is on main"
logged_ "main is asked for by its name" "rules/branches/main" 1
unset ON_BRANCH

# ── package: one SBOM per crate, the same bytes on every run ─────────
# A recorded cargo writes each crate's SBOM with the time of the run and a
# random serial, as cargo-cyclonedx does; a recorded git gives the commit's time.
mkdir -p "$WORK/sbom-bin"
cat >"$WORK/sbom-bin/cargo" <<'CARGO'
#!/usr/bin/env bash
case "$1" in
  fetch) exit 0 ;;
  cyclonedx)
    for f in scxml.cdx.json wasm/scxml-wasm.cdx.json; do
      printf '{"bomFormat":"CycloneDX","serialNumber":"urn:uuid:%s","metadata":{"timestamp":"%s","component":{"name":"%s"}}}\n' \
        "$(od -An -N16 -tx1 /dev/urandom | tr -d ' \n')" "$(date -u +%Y-%m-%dT%H:%M:%S.%NZ)-$RANDOM" "${f##*/}" >"$f"
    done ;;
  *) exit 2 ;;
esac
CARGO
cat >"$WORK/sbom-bin/git" <<'GIT'
#!/usr/bin/env bash
[ "$*" = "log -1 --format=%ct" ] && { echo 1767225600; exit 0; }
exit 2
GIT
chmod +x "$WORK/sbom-bin/cargo" "$WORK/sbom-bin/git"
# sbom_run N: the SBOM step once, in a fresh checkout; its files kept as run-N.
sbom_run() {
  rm -rf "$WORK/sbom-checkout"; mkdir -p "$WORK/sbom-checkout/wasm" "$WORK/sbom-checkout/release-files" "$WORK/sbom-runner"
  printf '# lock\n' >"$WORK/sbom-checkout/Cargo.lock"
  (cd "$WORK/sbom-checkout" && PATH="$WORK/sbom-bin:$PATH" RUNNER_TEMP="$WORK/sbom-runner" \
    GITHUB_SHA=0123456789abcdef0123456789abcdef01234567 bash -e "$WORK/sbom-step.sh") >"$WORK/out" 2>&1 || return 1
  rm -rf "$WORK/sbom-run-$1"; cp -R "$WORK/sbom-checkout/release-files" "$WORK/sbom-run-$1"
}
if sbom_run 1 && sbom_run 2; then
  if [ -f "$WORK/sbom-run-1/sbom.cdx.json" ] && [ -f "$WORK/sbom-run-1/sbom-wasm.cdx.json" ]; then
    passed=$((passed + 1))
  else
    failed=$((failed + 1)); echo "FAIL: one SBOM for each crate: $(ls "$WORK/sbom-run-1")" >&2
  fi
  if cmp -s "$WORK/sbom-run-1/sbom.cdx.json" "$WORK/sbom-run-2/sbom.cdx.json" \
    && cmp -s "$WORK/sbom-run-1/sbom-wasm.cdx.json" "$WORK/sbom-run-2/sbom-wasm.cdx.json"; then
    passed=$((passed + 1))
  else
    failed=$((failed + 1)); echo "FAIL: a second run gives the same bytes: the SBOMs of two runs differ" >&2
  fi
  if [ "$(jq -r '.metadata.timestamp' "$WORK/sbom-run-1/sbom.cdx.json")" = "2026-01-01T00:00:00Z" ] \
    && jq -re '.serialNumber | test("^urn:uuid:[0-9a-f]{8}-[0-9a-f]{4}-5[0-9a-f]{3}-8[0-9a-f]{3}-[0-9a-f]{12}$")' "$WORK/sbom-run-1/sbom.cdx.json" > /dev/null \
    && [ "$(jq -r '.serialNumber' "$WORK/sbom-run-1/sbom.cdx.json")" != "$(jq -r '.serialNumber' "$WORK/sbom-run-1/sbom-wasm.cdx.json")" ]; then
    passed=$((passed + 1))
  else
    failed=$((failed + 1)); echo "FAIL: the timestamp is the commit's time and each file has a serial of its own: $(cat "$WORK/sbom-run-1/sbom.cdx.json")" >&2
  fi
  if [ -z "$(ls -A "$WORK/sbom-runner")" ] && [ ! -e "$WORK/sbom-checkout/scxml.cdx.json" ]; then
    passed=$((passed + 1))
  else
    failed=$((failed + 1)); echo "FAIL: the SBOM step leaves no file behind: $(ls -A "$WORK/sbom-runner" "$WORK/sbom-checkout")" >&2
  fi
else
  failed=$((failed + 1)); echo "FAIL: the SBOM step ran: $(cat "$WORK/out")" >&2
fi

echo "release-publish tests: $passed passed, $failed failed"
[ "$failed" -eq 0 ]
