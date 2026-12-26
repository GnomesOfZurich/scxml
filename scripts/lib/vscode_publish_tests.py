"""The cases of scripts/ci/vscode-publish-tests.sh, which says what they
prove. Run with `python3 -I -B`, the folder of the workflows as argument.
"""

import base64
import hashlib
import http.server
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import zipfile
from concurrent.futures import ThreadPoolExecutor

if __name__ == "__main__":
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import workflow_yaml as Y

TAG = "v0.5.0"
VERSION = TAG[1:]
SHA = "a" * 40
TOKEN = "ovsxp_not-a-real-token"
REPO = "GnomesOfZurich/scxml"
TARGETS = ["alpine-x64", "darwin-arm64", "darwin-x64", "linux-arm64", "linux-x64", "win32-arm64", "win32-x64", "universal"]

# The recorded gh. HELD is the folder of the release's files, ATTESTED the
# sums of the files an attestation names, ENVIRONMENT and POLICIES the
# answers about the environment. Any other call fails.
GH = r"""#!/usr/bin/env bash
echo "gh $*" >>"$LOG"
case "$1 $2" in
  "api repos/$GITHUB_REPOSITORY/git/ref/tags/$TAG") echo "commit ${TAG_AT:-$SHA}" ;;
  "api repos/$GITHUB_REPOSITORY/environments/open-vsx")
    [ -n "${ENVIRONMENT:-}" ] || { echo "gh: Not Found (HTTP 404)" >&2; exit 1; }
    echo "$ENVIRONMENT" ;;
  "api --paginate") printf '%s' "${POLICIES:-}" ;;
  "release download")
    [ -z "${DOWNLOAD_ERROR:-}" ] || { echo "$DOWNLOAD_ERROR" >&2; exit 1; }
    while [ $# -gt 0 ]; do [ "$1" = --dir ] && dir="$2"; shift; done
    [ -n "$(ls "$HELD")" ] || { echo "no assets match the file pattern" >&2; exit 1; }
    cp "$HELD"/* "$dir"/ ;;
  "release upload") cp "$4" "$HELD"/ ;;
  "attestation verify")
    sum=$(sha256sum <"$3"); sum=${sum%% *}
    case " $* " in *" --repo $GITHUB_REPOSITORY "*) ;; *) exit 2 ;; esac
    case " $* " in *" --source-ref refs/tags/$TAG "*) ;; *) exit 2 ;; esac
    case " $* " in *" --signer-workflow $GITHUB_REPOSITORY/.github/workflows/release.yml "*) ;; *) exit 2 ;; esac
    case " ${ATTESTED:-} " in *" $sum "*) ;; *) echo "no attestation" >&2; exit 1 ;; esac ;;
  *) echo "recorded gh: no answer for $*" >&2; exit 2 ;;
esac
"""
# The real curl, its arguments recorded, and a sleep that does not wait.
CURL = '#!/usr/bin/env bash\necho "curl $*" >>"$LOG"\nexec "%s" "$@"\n'
SLEEP = '#!/usr/bin/env bash\necho "sleep $*" >>"$LOG"\n'


def file_name(target):
    return "scxml-%s.vsix" % VERSION if target == "universal" else "scxml-%s-%s.vsix" % (target, VERSION)


def package(target, version=VERSION, salt=""):
    """A package as far as the steps read one: its manifest."""
    out = io.BytesIO()
    platform = "" if target == "universal" else ' TargetPlatform="%s"' % target
    with zipfile.ZipFile(out, "w") as archive:
        archive.writestr(
            "extension.vsixmanifest",
            '<PackageManifest Version="2.0.0"><Metadata>'
            '<Identity Language="en-US" Id="scxml" Version="%s" Publisher="gnomes"%s/></Metadata></PackageManifest>' % (version, platform),
        )
        archive.writestr("salt", target + salt)
    return out.getvalue()


def identity(body):
    with zipfile.ZipFile(io.BytesIO(body)) as archive:
        tag = re.search("<Identity[^>]*>", archive.read("extension.vsixmanifest").decode()).group()
    target = re.search('TargetPlatform="([^"]*)"', tag)
    return (target.group(1) if target else "universal", re.search(' Version="([^"]*)"', tag).group(1))


class Registry:
    """Open VSX as far as the publish step sees it."""

    def __init__(self, **ways):
        self.version = '{"version":"v1.5.0"}'
        self.activates_after = 2  # lookups that find nothing after an upload
        self.refusal = None  # (status, body) of every upload
        self.alters = False  # serves other bytes than it was given
        self.elsewhere = False  # names a download on another host
        self.falls_back = False  # answers for the universal package when it lacks the target
        self.held = {}  # target: [bytes, lookups until it is active]
        self.requests = []
        for name, value in ways.items():
            assert hasattr(self, name), name
            setattr(self, name, value)
        registry = self

        class Handler(http.server.BaseHTTPRequestHandler):
            def log_message(self, *_):
                pass

            def answer(self, status, body):
                body = body if isinstance(body, bytes) else body.encode()
                self.send_response(status)
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

            def do_GET(self):
                registry.requests.append("GET " + self.path)
                self.answer(*registry.get(self.path))

            def do_POST(self):
                body = self.rfile.read(int(self.headers["Content-Length"]))
                registry.requests.append("POST " + self.path)
                self.answer(*registry.post(self.path, self.headers.get("Authorization"), body))

        self.server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        self.url = "http://127.0.0.1:%d" % self.server.server_port
        threading.Thread(target=self.server.serve_forever, daemon=True).start()

    def close(self):
        self.server.shutdown()
        self.server.server_close()

    def name(self, target):
        return "gnomes.scxml-%s%s.vsix" % (VERSION, "" if target == "universal" else "@" + target)

    def get(self, path):
        if path == "/api/version":
            return (200, self.version) if self.version is not None else (404, "")
        m = re.fullmatch("/api/gnomes/scxml/([^/]+)/([^/]+)(/file/(.+))?", path)
        if m is None or m.group(2) != VERSION:
            return 404, '{"error":"Not found"}'
        target, name = m.group(1), m.group(4)
        entry = self.held.get(target)
        if name is not None:
            if entry is None or name != self.name(target):
                return 404, "File not found"
            return 200, entry[0] + (b"x" if self.alters else b"")
        if entry is not None and entry[1] > 0:
            entry[1] -= 1
            entry = None
        if entry is None:
            if not (self.falls_back and "universal" in self.held):
                return 404, '{"error":"Extension not found"}'
            target = "universal"
        host = "https://elsewhere.example" if self.elsewhere else self.url
        url = "%s/api/gnomes/scxml/%s/%s/file/%s" % (host, target, VERSION, self.name(target))
        return 200, json.dumps({"namespace": "gnomes", "name": "scxml", "version": VERSION, "targetPlatform": target, "files": {"download": url}})

    def post(self, path, authorization, body):
        if path.partition("?")[0] != "/api/-/publish":
            return 404, ""
        if authorization != "Bearer " + TOKEN:
            return 401, '{"error":"Invalid access token."}'
        if self.refusal is not None:
            return self.refusal
        target, version = identity(body)
        if target in self.held:
            state = "." if self.held[target][1] == 0 else ", but currently isn't active and therefore not visible."
            return 400, json.dumps({"error": "Extension gnomes.scxml %s@%s is already published%s" % (version, target, state)})
        self.held[target] = [body, self.activates_after]
        return 201, json.dumps({"namespace": "gnomes", "name": "scxml", "version": version, "targetPlatform": target})

    def posted(self):
        return sum(r.startswith("POST ") for r in self.requests)


class Cases:
    def __init__(self, workflows, work):
        self.workflows, self.work = workflows, work
        self.passed = self.failed = 0
        self.lock = threading.Lock()
        self.bin = os.path.join(work, "bin")
        os.mkdir(self.bin)
        for name, text in {"gh": GH, "curl": CURL % shutil.which("curl"), "sleep": SLEEP}.items():
            with open(os.path.join(self.bin, name), "w", encoding="utf-8") as out:
                out.write(text)
            os.chmod(os.path.join(self.bin, name), 0o755)

    def step(self, workflow, job, prefix):
        """The script of the one step of a job whose name begins with `prefix`; none is a failed case."""
        with open(os.path.join(self.workflows, workflow), encoding="utf-8") as source:
            jobs = Y.read(source.read()).get("jobs")
        steps = [] if jobs.get(job) is None else jobs.get(job).get("steps").items
        found = [s.get("run").value for s in steps if s.get("name") is not None and s.get("name").value.startswith(prefix)]
        self.expect("%s: %s has the step '%s...'" % (workflow, job, prefix), len(found) == 1, "found %d" % len(found))
        return found[0] if len(found) == 1 else None

    def run(self, script, folder, **env):
        """Runs a script in `folder`; gives (status, output, recorded calls)."""
        temp = tempfile.mkdtemp(dir=self.work)
        log = os.path.join(temp, "log")
        open(log, "w").close()
        path = os.path.join(temp, "step.sh")
        with open(path, "w", encoding="utf-8") as out:
            out.write(script)
        base = {
            "PATH": self.bin + os.pathsep + os.environ["PATH"], "HOME": temp, "RUNNER_TEMP": temp, "LOG": log, "NO_PROXY": "127.0.0.1",
            "GITHUB_REPOSITORY": REPO, "GH_TOKEN": "gh-token", "TAG": TAG, "SHA": SHA,
        }
        packages = env.pop("packages", None)
        if packages is not None:
            shutil.copytree(packages, os.path.join(temp, "packages"))
        done = subprocess.run(["bash", "-e", path], cwd=folder, env={**base, **env}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
        with open(log, encoding="utf-8") as recorded:
            return done.returncode, done.stdout.decode("utf-8", "replace"), recorded.read()

    def expect(self, name, held, seen=""):
        with self.lock:
            if held:
                self.passed += 1
            else:
                self.failed += 1
                print("FAIL: %s: %s" % (name, seen), file=sys.stderr)

    def folder(self, files, sums=True):
        """A new folder with these files and, unless told otherwise, their sums."""
        home = tempfile.mkdtemp(dir=self.work)
        for name, data in files.items():
            with open(os.path.join(home, name), "wb") as out:
                out.write(data)
        if sums:
            with open(os.path.join(home, "SHA256SUMS-vscode"), "w", encoding="utf-8") as out:
                out.writelines("%s  %s\n" % (hashlib.sha256(files[n]).hexdigest(), n) for n in sorted(files))
        return home


def packages(salt=""):
    return {file_name(t): package(t, salt=salt) for t in TARGETS}


def sums(files):
    return " ".join(hashlib.sha256(data).hexdigest() for data in files.values())


def attest(cases):
    script = cases.step("release.yml", "attest-extension", "The subjects")
    if script is None:
        return
    ours = packages()
    checkout = tempfile.mkdtemp(dir=cases.work)
    shutil.copytree(cases.folder(ours, sums=False), os.path.join(checkout, "vscode"))
    for name, status, signed in [
        ("an attestation of the eight packages", 0, sums(ours).split()),
        ("an attestation of seven", 1, sums(ours).split()[1:]),
        ("an attestation of another file", 1, sums(ours).split()[1:] + ["b" * 64]),
    ]:
        statement = json.dumps({"subject": [{"name": "x", "digest": {"sha256": s}} for s in signed]})
        bundle = os.path.join(checkout, "bundle.json")
        with open(bundle, "w", encoding="utf-8") as out:
            json.dump({"dsseEnvelope": {"payload": base64.b64encode(statement.encode()).decode()}}, out)
        code, out, _ = cases.run(script, checkout, BUNDLE=bundle)
        cases.expect(name, code == status, "exit %d: %s" % (code, out))


def attach(cases):
    script = cases.step("release.yml", "attach-extension", "Add the packages")
    if script is None:
        return
    ours, theirs = packages(), packages("of an earlier run")

    def case(name, status, fragment, held, release_after, **env):
        checkout = tempfile.mkdtemp(dir=cases.work)
        shutil.copytree(cases.folder(ours), os.path.join(checkout, "vscode"))
        before = {n: open(os.path.join(held, n), "rb").read() for n in os.listdir(held)}
        code, out, _ = cases.run(script, checkout, HELD=held, **env)
        cases.expect(name, code == status and fragment in out, "exit %d: %s" % (code, out))
        cases.expect(name + ": the files of the release", len(os.listdir(held)) == release_after, os.listdir(held))
        kept = all(open(os.path.join(held, n), "rb").read() == data for n, data in before.items())
        cases.expect(name + ": nothing is replaced", kept)

    some = dict(list(ours.items())[:3])
    case("a release without packages gets all nine files", 0, "SHA256SUMS-vscode added", cases.folder({}, sums=False), 9)
    case("a release with some of this run's gets the rest", 0, "the same bytes", cases.folder(some, sums=False), 9)
    case("a release with all of this run's stays", 0, "the same bytes", cases.folder(ours), 9)
    case("an earlier run's complete attested set stays", 0, "of an earlier run", cases.folder(theirs), 9, ATTESTED=sums(theirs))
    case("an earlier run's set without an attestation is refused", 1, "--failed", cases.folder(theirs), 9)
    part = dict(list(theirs.items())[:7])
    case("an earlier run's incomplete set is refused", 1, "re-run the failed job of the run", cases.folder(part), 8, ATTESTED=sums(theirs))
    mixed = {**theirs, file_name("linux-x64"): ours[file_name("linux-x64")]}
    wrong = cases.folder(mixed, sums=False)
    shutil.copy(os.path.join(cases.folder(theirs), "SHA256SUMS-vscode"), wrong)
    case("a set whose sums do not agree is refused", 1, "Nothing was replaced", wrong, 9, ATTESTED=sums(theirs) + " " + sums(ours))
    case("a tag that moved is refused", 1, "no package is attached", cases.folder({}, sums=False), 0, TAG_AT="b" * 40)
    case("a release that cannot be read is refused", 1, "could not be read", cases.folder({}, sums=False), 0, DOWNLOAD_ERROR="HTTP 502")


def settings(cases):
    script = cases.step("vscode-publish.yml", "settings", "The environment")
    tag = cases.step("vscode-publish.yml", "settings", "The input is a release tag")
    if script is None or tag is None:
        return
    reviewer = {"type": "required_reviewers", "reviewers": [{"type": "User"}]}
    chosen = {"protected_branches": False, "custom_branch_policies": True}

    def case(name, status, fragment, policies="branch main\n", rules=(reviewer,), policy=chosen, there=True):
        environment = json.dumps({"protection_rules": list(rules), "deployment_branch_policy": policy}) if there else ""
        code, out, _ = cases.run(script, cases.work, ENVIRONMENT=environment, POLICIES=policies)
        cases.expect(name, code == status and fragment in out, "exit %d: %s" % (code, out))

    case("a reviewer and main", 0, "OK: ")
    case("a reviewer, main and release tags", 0, "OK: ", policies="branch main\ntag v*\n")
    case("no environment", 1, "does not exist", there=False)
    case("no reviewer", 1, "no required reviewer", rules=())
    case("a reviewer rule that names nobody", 1, "no required reviewer", rules=({"type": "required_reviewers", "reviewers": []},))
    case("every branch", 1, "admits", policy=None)
    case("a pattern for every branch", 1, "admits", policies="branch main\nbranch *\n")
    case("no branch at all", 1, "admits", policies="")
    for value, status in {"v0.5.0": 0, "main": 1, "v0.5": 1, "v0.5.0 x": 1, "v0.5.0-rc.1": 1, "": 1}.items():
        code, out, _ = cases.run(tag, cases.work, TAG=value)
        cases.expect("the tag '%s'" % value, code == status, "exit %d: %s" % (code, out))


def checks(cases):
    download = cases.step("vscode-publish.yml", "publish", "Download the release's packages")
    attested = cases.step("vscode-publish.yml", "publish", "Each package is attested")
    if download is None or attested is None:
        return
    ours = packages()
    for name, status, held in [
        ("eight packages with their sums", 0, cases.folder(ours)),
        ("seven packages", 1, cases.folder(dict(list(ours.items())[1:]))),
        ("a package without a sum", 1, cases.folder({**ours, "scxml-other-0.5.0.vsix": b"x"})),
    ]:
        code, out, _ = cases.run(download, cases.work, HELD=held)
        cases.expect(name, code == status, "exit %d: %s" % (code, out))
    for name, status, sums_attested in [
        ("each package attested", 0, sums(ours)),
        ("one package not attested", 1, sums(dict(list(ours.items())[1:]))),
    ]:
        code, out, log = cases.run(attested, cases.work, packages=cases.folder(ours), ATTESTED=sums_attested)
        cases.expect(name, code == status, "exit %d: %s" % (code, out))
        cases.expect(name + ": the token is not there yet", "TOKEN" not in out + log)


def publish(cases):
    """The cases of the publish step, each with a registry of its own, four at a time."""
    script = cases.step("vscode-publish.yml", "publish", "Publish each package")
    if script is None:
        return
    ours = packages()
    pool, begun = ThreadPoolExecutor(4), []

    def case(*args, **ways):
        begun.append(pool.submit(one, *args, **ways))
        return begun[-1]

    def one(name, status, fragment, posted, files=None, token=TOKEN, **ways):
        registry = Registry(**ways)
        try:
            code, out, log = cases.run(script, cases.work, packages=cases.folder(files or ours), REGISTRY=registry.url, OPEN_VSX_TOKEN=token)
        finally:
            registry.close()
        cases.expect(name, code == status and fragment in out, "exit %d: %s" % (code, out[-900:]))
        cases.expect(name + ": the uploads", registry.posted() == posted, "%d uploads" % registry.posted())
        cases.expect(name + ": no token in an argument, a URL or the log", TOKEN not in log + out + "".join(registry.requests))
        return registry, out

    def held(files, waits=0):
        return {identity(data)[0]: [data, waits] for data in files.values()}

    case("a version that never gets active", 1, "after 15 minutes", 8, activates_after=10**6)
    registry, _ = case("a first publish", 0, "OK: Open VSX serves the eight packages", 8).result()
    cases.expect("the universal package is posted last", list(registry.held)[-1:] == ["universal"], list(registry.held))
    first_look = next((i for i, r in enumerate(registry.requests) if "/file/" in r), 0)
    cases.expect("every package is posted before one is read back", all(r.startswith("GET") for r in registry.requests[first_look:]) and first_look > 0, registry.requests)
    case("a second run posts nothing", 0, "OK: Open VSX serves the eight packages", 0, held=held(ours))
    part = dict(list(ours.items())[:5])
    case("a run that stopped part-way is completed", 0, "OK: Open VSX serves the eight packages", 3, held=held(part))
    case("a version that is there and not active yet", 0, "already published", 8, held=held(ours, waits=3))
    case("a registry that answers for the universal package instead", 0, "OK: Open VSX serves the eight packages", 7,
         held=held({"u": ours[file_name("universal")]}), falls_back=True)
    case("other bytes than the release's", 1, "not the release's file", 8, alters=True)
    case("a download on another host", 1, "elsewhere.example", 8, elsewhere=True)
    body = '{"error":"\x1b[31mThe publisher agreement is not signed.\\n' + "z" * 400 + 'END"}'
    _, out = case("a refused upload", 1, "The publisher agreement is not signed.", 1, refusal=(403, body)).result()
    cases.expect("a refused upload: the first 300 printable bytes", "zzz" in out and "END" not in out and "\x1b" not in out, out)
    removed = '{"error":"Extension gnomes.scxml 0.5.0 is already published and was removed. Extension versions are immutable."}'
    case("a version that was removed", 1, "was removed", 1, refusal=(400, removed))
    case("a registry whose version is not JSON", 1, "version", 0, version="<html>busy</html>")
    case("a registry that names no version", 1, "version", 0, version=None)
    case("a registry that reads no header", 1, "1.2.9", 0, version='{"version":"1.2.9"}')
    case("no token", 1, "OPEN_VSX_TOKEN", 0, token="")
    case("a token that would end its line", 1, "OPEN_VSX_TOKEN", 0, token='a"\nurl = "https://elsewhere.example')
    case("a package of another version", 1, "0.4.0", 0, files={**ours, file_name("linux-x64"): package("linux-x64", "0.4.0")})
    case("a package for another target than its name says", 1, "darwin-x64", 0, files={**ours, file_name("linux-x64"): package("darwin-x64")})
    for future in begun:
        future.result()


def main():
    with tempfile.TemporaryDirectory(prefix="scxml-vscode-publish.") as work:
        cases = Cases(sys.argv[1], work)
        for group in (attest, attach, settings, checks, publish):
            group(cases)
    print("vscode-publish tests: %d passed, %d failed" % (cases.passed, cases.failed))
    return 0 if cases.failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
