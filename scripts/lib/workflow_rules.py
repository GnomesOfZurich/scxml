"""The rules of scripts/ci/check-workflows.sh, judged on the YAML of each
workflow as the runner reads it (scripts/lib/workflow_yaml.py), not on its
lines. Run with `python3 -I -B scripts/lib/workflow_rules.py <root>`; prints
"<file>:<line>: <rule broken>" for every finding and exits 1 when there is
one, 2 when there is nothing to read.

A rule judges a value, so how a line is spelled changes nothing: a quoted
key, a flow mapping, a block scalar with a comment on its header, an anchor,
a folded value and a `uses:` behind extra spaces all read as the same
mapping. A form the YAML reader does not take is refused by name with its
line. A shell command the shell reader cannot read (an unterminated quote, a
command word that is a variable, `eval`) is refused too.

What the shell reader reads: each `run:` value is split into commands the way
the shell splits it (quotes, backslash and continued lines, comments,
`;`, `&`, `|`, newlines, parentheses, here-document bodies skipped), and the
text inside `$( )`, backticks and `sh -c` is read as commands again. The
scripts a command runs are not followed: the files under scripts/ have
checks of their own.
"""

import os
import posixpath
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import workflow_yaml as Y  # noqa: E402

SHELLS = {"sh", "bash", "zsh", "dash", "ksh", "fish"}
WRAPPERS = {"sudo", "env", "command", "exec", "nohup", "time", "xargs", "timeout", "nice", "stdbuf"}
# The options of a wrapper that take the next word as their value, so the
# command it runs starts after that word (`env -u NAME cargo build`).
WRAPPER_VALUE_OPTIONS = {
    "env": {"-u", "--unset", "-C", "--chdir", "-S", "--split-string"},
    "sudo": {"-u", "--user", "-g", "--group", "-C", "--close-from", "-D", "--chdir", "-h", "--host", "-p", "--prompt", "-r", "--role", "-t", "--type", "-U", "--other-user"},
    "timeout": {"-s", "--signal", "-k", "--kill-after"},
    "nice": {"-n", "--adjustment"},
    "xargs": {"-I", "-L", "-n", "-P", "-s", "-d", "-E", "-a"},
    "exec": {"-a"},
}
CARGO_ALIASES = {"b": "build", "c": "check", "d": "doc", "r": "run", "t": "test", "rm": "remove"}
# Subcommands that read or write the lockfile and build: --locked is required.
LOCKED = {
    "build", "test", "check", "clippy", "doc", "bench", "run", "package", "publish", "fetch",
    "rustdoc", "metadata", "tree", "fix", "rustc", "vendor", "verify-project",
}
# Subcommands of a repository that CI runs only through a script under scripts/gates/.
GATED = {"build", "test", "check", "clippy", "doc", "bench", "run", "rustdoc", "fmt"}
# Subcommands that need no --locked: they build nothing from the lockfile or are tools
# that take their own flags. A subcommand not listed anywhere is refused.
OTHER = {
    "fmt", "deny", "machete", "audit", "semver-checks", "mutants", "fuzz", "cyclonedx",
    "update", "install", "llvm-cov", "login", "owner", "yank",
}
GLOBAL_WITH_VALUE = {"--color", "-C", "--config", "-Z", "--manifest-path"}
RUSTFLAG_KEYS = {"RUSTFLAGS", "RUSTDOCFLAGS", "CARGO_ENCODED_RUSTFLAGS"}
EXPRESSION = re.compile(r"\$\{\{")
SECRET = re.compile(r"\$\{\{[^}]*\bsecrets\b")
VERSION_COMMENT = re.compile(r"^v?[0-9]+(\.[0-9A-Za-z-]+)*(\s|$)")
EXACT_CRATE = re.compile(r"^[A-Za-z0-9_-]+@[0-9]+\.[0-9]+\.[0-9]+([-+][0-9A-Za-z.-]+)?$")
EXACT_NPM = re.compile(r"^(@[a-z0-9_.-]+/)?[a-z0-9_.-]+@[0-9]+\.[0-9]+\.[0-9]+$")
SUPPRESS_FLAG = re.compile(r"(^|\s)(-A|--allow|--cap-lints)([=\s]|$|[A-Za-z])")


class Unreadable(Exception):
    pass


# The shell reader -----------------------------------------------------------


def split_commands(text, depth=0):
    """The commands of a shell script as (words, separator-after) pairs."""
    if depth > 6:
        raise Unreadable("command substitutions nested too deep to read")
    commands = []
    words = []
    word = None
    i = 0
    n = len(text)
    heredocs = []

    def end_word():
        nonlocal word
        if word is not None:
            words.append(word)
            word = None

    def end_command(sep):
        nonlocal words
        end_word()
        if words or sep in ("|", "&&", "||"):
            commands.append((words, sep))
        words = []

    while i < n:
        ch = text[i]
        if ch == "\\":
            if i + 1 < n and text[i + 1] == "\n":
                i += 2
                continue
            if i + 1 >= n:
                raise Unreadable("a backslash at the end of the script")
            word = (word or "") + text[i + 1]
            i += 2
        elif ch == "'":
            j = text.find("'", i + 1)
            if j < 0:
                raise Unreadable("a single quote that does not close")
            word = (word or "") + text[i + 1:j]
            i = j + 1
        elif ch == '"':
            j = i + 1
            buf = ""
            while j < n and text[j] != '"':
                if text[j] == "\\" and j + 1 < n:
                    if text[j + 1] == "\n":
                        j += 2
                        continue
                    buf += text[j + 1] if text[j + 1] in '"\\$`' else text[j:j + 2]
                    j += 2
                else:
                    buf += text[j]
                    j += 1
            if j >= n:
                raise Unreadable("a double quote that does not close")
            word = (word or "") + buf
            i = j + 1
        elif ch == "#" and word is None:
            while i < n and text[i] != "\n":
                i += 1
        elif ch == "\n":
            end_command(";")
            i += 1
            while heredocs:
                delim, strip = heredocs.pop(0)
                found = False
                while i < n:
                    j = text.find("\n", i)
                    line = text[i:] if j < 0 else text[i:j]
                    i = n if j < 0 else j + 1
                    if (line.lstrip("\t") if strip else line) == delim:
                        found = True
                        break
                if not found:
                    raise Unreadable("a here-document that does not end")
        elif ch in " \t\r":
            end_word()
            i += 1
        elif ch == "<" and text.startswith("<<<", i):
            word = (word or "") + "<<<"
            i += 3
        elif ch == "<" and text.startswith("<<", i):
            j = i + 2
            strip = False
            if j < n and text[j] == "-":
                strip = True
                j += 1
            while j < n and text[j] in " \t":
                j += 1
            m = re.match(r"""(?:'([^']*)'|"([^"]*)"|([A-Za-z0-9_]+))""", text[j:])
            if not m:
                raise Unreadable("a here-document with no delimiter")
            heredocs.append((m.group(1) or m.group(2) or m.group(3), strip))
            end_word()
            i = j + m.end()
        elif ch in ";&|":
            sep = ch
            if i + 1 < n and text[i + 1] == ch and ch in "&|":
                sep = ch * 2
            i += len(sep)
            if sep == "&" and words and words[-1] in ("<", ">"):
                pass
            end_command(sep)
        elif ch in "()":
            end_command(ch)
            i += 1
        elif ch == "`":
            j = text.find("`", i + 1)
            if j < 0:
                raise Unreadable("a backtick that does not close")
            for sub in split_commands(text[i + 1:j], depth + 1):
                commands.append(sub)
            word = (word or "") + "`" + text[i + 1:j] + "`"
            i = j + 1
        else:
            word = (word or "") + ch
            i += 1
    end_command(";")
    if heredocs:
        raise Unreadable("a here-document that does not end")
    # The text inside $( ) of a word is commands too.
    out = []
    for words, sep in commands:
        out.append((words, sep))
        for w in words:
            for sub in substitutions(w, depth):
                out.append(sub)
    return out


def substitutions(word, depth):
    found = []
    i = 0
    while True:
        i = word.find("$(", i)
        if i < 0:
            return found
        level = 0
        j = i + 1
        while j < len(word):
            if word[j] == "(":
                level += 1
            elif word[j] == ")":
                level -= 1
                if level == 0:
                    break
            j += 1
        inner = word[i + 2:j]
        found.extend(split_commands(inner, depth + 1))
        i = j


def base(word):
    return word.rsplit("/", 1)[-1]


def strip_prefix(words):
    """The command words after assignments and wrapper commands, or []."""
    i = 0
    while i < len(words):
        w = words[i]
        if re.match(r"^[A-Za-z_][A-Za-z0-9_]*=", w):
            i += 1
        elif w in ("!", "if", "then", "else", "elif", "do", "while", "until", "{", "time"):
            i += 1
        elif base(w) == "command" and i + 1 < len(words) and words[i + 1] in ("-v", "-V"):
            # `command -v cargo` looks a name up; it runs nothing.
            return []
        elif base(w) in WRAPPERS:
            takes_value = WRAPPER_VALUE_OPTIONS.get(base(w), set())
            i += 1
            while i < len(words) and (words[i].startswith("-") or re.match(r"^[A-Za-z_][A-Za-z0-9_]*=", words[i]) or re.fullmatch(r"[0-9.]+[smhd]?", words[i])):
                i += 2 if words[i] in takes_value else 1
        else:
            break
    return words[i:]


def cargo_subcommand(words):
    """The normalised subcommand of the cargo command at words[0], or None."""
    i = 1
    while i < len(words):
        w = words[i]
        if w.startswith("+"):
            i += 1
        elif w in GLOBAL_WITH_VALUE:
            i += 2
        elif w.startswith("-"):
            i += 1
        else:
            return CARGO_ALIASES.get(w, w)
    return None


# Variables the runner sets to an absolute path.
ABSOLUTE_PATH_VARIABLES = {"RUNNER_TEMP", "GITHUB_WORKSPACE", "RUNNER_TOOL_CACHE", "HOME", "PWD"}


def assigned_values(text, name):
    """The values a script assigns to `name` (`name=value`, quoted or not), quotes removed."""
    values = []
    pattern = r"(?:^|[\s;(&|])(?:local\s+|export\s+|readonly\s+)?" + re.escape(name) + r"=(\"[^\"]*\"|'[^']*'|[^\s;&|)]*)"
    for m in re.finditer(pattern, text or "", re.M):
        value = m.group(1)
        if len(value) >= 2 and value[0] == value[-1] and value[0] in "\"'":
            value = value[1:-1]
        values.append(value)
    return values


class Context:
    """What one job's steps share: the tree, and the facts the job-level rules read.

    The env: maps of the workflow, the job and the step being read, the
    values earlier steps write to $GITHUB_ENV, and the steps that guard a
    variable are what a toolchain held in a variable is followed to."""

    def __init__(self, root, oidc=False, writes=False, workflow_env=None, job_env=None):
        self.root = root
        self.oidc = oidc
        self.writes = writes
        self.publishes = False
        self.packages = False
        self.moving = []
        self.wasm_line = 0
        self.bindgen = ""
        self.semver_line = 0
        self.run_text = ""
        self.workflow_env = workflow_env if workflow_env is not None else {}
        self.job_env = job_env if job_env is not None else {}
        self.step_env = {}
        self.step_index = 0
        self.env_writes = {}
        self.guards = {}


# An env: that is not a mapping of plain values (one expression for the whole
# map): any name may be set there, to a value written at the run.
OPAQUE_ENV = None


def env_map(node):
    """The names and values of an env: node; OPAQUE_ENV when it is not a mapping of text."""
    if node is None:
        return {}
    if not isinstance(node, Y.Mapping):
        return OPAQUE_ENV
    values = {}
    for key, value in node.pairs:
        values[key.value] = value.value if isinstance(value, Y.Scalar) else "${{ }}"
    return values


# A write of NAME=value to $GITHUB_ENV: every NAME= in a run script that
# names $GITHUB_ENV counts, whatever the command that writes it.
ENV_WRITE = re.compile(r"(?<![A-Za-z0-9_$])([A-Za-z_][A-Za-z0-9_]*)=(\"[^\"]*\"|'[^']*'|[^\s\"';&|)]*)")
# A plain value written to $GITHUB_ENV; anything else (a variable, a command,
# a printf format) is written at the run.
PLAIN_VALUE = re.compile(r"^[A-Za-z0-9._+-]*$")


def env_writes(text):
    """The (name, value) pairs a run script writes to $GITHUB_ENV, quotes removed."""
    if "GITHUB_ENV" not in (text or ""):
        return []
    found = []
    for m in ENV_WRITE.finditer(text):
        value = m.group(2)
        if len(value) >= 2 and value[0] == value[-1] and value[0] in "\"'":
            value = value[1:-1]
        found.append((m.group(1), value))
    return found


def guarded_names(text):
    """The variables a run script refuses unless they hold an exact release:
    `! [[ "$NAME" =~ ^[0-9]+[.][0-9]+[.][0-9]+$ ]]` or `[[ ... ]] ||`. The
    check reads the test's text, not what the script does when it fails."""
    names = set()
    pattern = (r"(!\s*)?\[\[\s+\"?\$\{?([A-Za-z_][A-Za-z0-9_]*)(?::-[^}\"\s]*)?\}?\"?\s+=~\s+"
               r"\^\[0-9\]\+(?:\[\.\]|\\\.)\[0-9\]\+(?:\[\.\]|\\\.)\[0-9\]\+\$\s+\]\](\s*\|\|)?")
    for m in re.finditer(pattern, text or ""):
        if m.group(1) or m.group(3):
            names.add(m.group(2))
    return names


# An exact release of Rust: the only toolchain a job that can mint a
# credential or publish may name. A channel (stable, beta, nightly, a dated
# nightly) and a minor release (1.100) move to another compiler over time.
EXACT_RELEASE = re.compile(r"^[0-9]+\.[0-9]+\.[0-9]+$")
TOOLCHAIN_VARIABLE = re.compile(r"^\$(?:([A-Za-z_][A-Za-z0-9_]*)|\{([A-Za-z_][A-Za-z0-9_]*)\})$")


def moving_toolchain(value, ctx):
    """Why a toolchain a command names may move, or None for an exact release."""
    if EXACT_RELEASE.match(value):
        return None
    var = TOOLCHAIN_VARIABLE.match(value)
    if var:
        return moving_variable(var.group(1) or var.group(2), ctx, ())
    return value or "no toolchain"


def moving_variable(name, ctx, seen):
    """Why a toolchain held in the variable `name` may move, or None.

    The variable is followed to every value the workflow can give it at
    this step: an assignment in the step's script, the innermost env: that
    names it (the step's, the job's, the workflow's), and every write of it
    to $GITHUB_ENV in an earlier step. Each value counted together, so an
    env: value counts even where the script assigns the variable before the
    use. A variable nothing sets is refused. A plain value must be an exact
    release. A value written at the run (an expression, another variable, a
    command) is admitted only when a step of the job, at or before this one
    and after the last $GITHUB_ENV write of the variable, refuses anything
    but an exact release (see guarded_names); a variable the script sets
    from another is followed to that one when no such guard stands."""
    if name in seen:
        return None
    seen = seen + (name,)
    sources = [("the script", v) for v in assigned_values(ctx.run_text, name)]
    for where, env in (("the step env:", ctx.step_env), ("the job env:", ctx.job_env), ("the workflow env:", ctx.workflow_env)):
        if env is OPAQUE_ENV:
            sources.append((where, "${{ }}"))
            break
        if name in env:
            sources.append((where, env[name]))
            break
    last_write = -1
    for index, value in ctx.env_writes.get(name, []):
        if index < ctx.step_index:
            sources.append(("$GITHUB_ENV", value if PLAIN_VALUE.match(value) else "$" + value.lstrip("$")))
            last_write = max(last_write, index)
    if not sources:
        return "a variable the workflow does not set"
    guarded = any(last_write < index <= ctx.step_index for index in ctx.guards.get(name, []))
    for where, value in sources:
        if EXACT_RELEASE.match(value):
            continue
        if "$" not in value:
            return "%s from %s" % (value or "nothing", where)
        if guarded:
            continue
        inner = TOOLCHAIN_VARIABLE.match(value)
        if inner and where == "the script":
            why = moving_variable(inner.group(1) or inner.group(2), ctx, seen)
            if why:
                return why
            continue
        return "%s from %s, with no guard in the job that refuses anything but an exact release X.Y.Z" % (value, where)
    return None


def note_toolchain(words, prog, shown, line, ctx):
    """Record a command that runs a toolchain that may move; the job decides whether that is refused."""
    if prog in ("cargo", "rustc", "rustdoc"):
        named = words[1][1:] if len(words) > 1 and words[1].startswith("+") else None
        if named is None:
            ctx.moving.append((line, "the channel rust-toolchain.toml names", shown))
        else:
            why = moving_toolchain(named, ctx)
            if why:
                ctx.moving.append((line, why, shown))
    elif prog == "rustup" and len(words) > 1:
        args = words[1:]
        if args[:2] == ["toolchain", "install"] or args[:1] == ["install"]:
            rest = args[2:] if args[0] == "toolchain" else args[1:]
            named = []
            skip = False
            for w in rest:
                if skip:
                    skip = False
                elif w in ("--profile", "-c", "--component", "-t", "--target"):
                    skip = True
                elif not w.startswith("-"):
                    named.append(w)
            if not named:
                ctx.moving.append((line, "the channel rust-toolchain.toml names", shown))
            for w in named:
                why = moving_toolchain(w, ctx)
                if why:
                    ctx.moving.append((line, why, shown))
        elif args[0] == "run" and len(args) > 1:
            why = moving_toolchain(args[1], ctx)
            if why:
                ctx.moving.append((line, why, shown))
    elif prog == "wasm-pack" or any("build-wasm-package" in w for w in words[:3]):
        ctx.moving.append((line, "the channel rust-toolchain.toml names", shown))


def lock_bindgen(root):
    """The version Cargo.lock locks for the wasm-bindgen crate, or ''."""
    try:
        lines = open(os.path.join(root, "Cargo.lock"), encoding="utf-8").read().split("\n")
    except OSError:
        return ""
    for k, line in enumerate(lines):
        if line == 'name = "wasm-bindgen"' and k + 1 < len(lines):
            m = re.match(r'version = "([^"]+)"', lines[k + 1])
            return m.group(1) if m else ""
    return ""


BUILD_SUBCOMMANDS = {"build", "test", "check", "run", "clippy", "doc", "bench", "install", "rustdoc"}


def check_job_rules(words, prog, shown, line, f, ctx):
    """The rules of the tree and of a job: scripts the tree holds, no build beside an OIDC grant, npm publish paths, wasm-bindgen."""
    # A script a run line names is in the tree.
    script = None
    if prog in ("bash", "sh"):
        args = [w for w in words[1:] if not w.startswith("-")]
        script = args[0] if args else None
    elif words[0].startswith("./scripts/"):
        script = words[0]
    if script and "$" not in script:
        rel = script[2:] if script.startswith("./") else script
        if rel.startswith("scripts/") and not os.path.isfile(os.path.join(ctx.root, rel)):
            f.add(line, "a run line names %s, which the tree does not hold" % rel)
    # npm publishes a path, never a bare dir/file.tgz (npm reads that as a
    # GitHub repository), whether npm runs as `npm` or as `node <npm-cli.js>`.
    # An argument that is a variable is followed to its assignments in the
    # same script: each must be such a path, and a variable the script does
    # not assign is refused, since the check cannot see its value.
    publish_at = None
    if prog == "npm" and len(words) > 1 and words[1] == "publish":
        publish_at = 2
    elif prog == "node" and len(words) > 2 and words[2] == "publish":
        script = re.fullmatch(r"\$\{?([A-Za-z_][A-Za-z0-9_]*)\}?", words[1])
        names = assigned_values(ctx.run_text, script.group(1)) if script else [words[1]]
        if any(base(n).endswith("npm-cli.js") for n in names):
            publish_at = 3
    if publish_at is not None:
        args = []
        skip = False
        for w in words[publish_at:]:
            if skip:
                skip = False
            elif w in ("--access", "--tag", "--otp", "--registry", "--workspace", "-w"):
                skip = True
            elif not w.startswith("-"):
                args.append(w)
        if args:
            var = re.fullmatch(r"\$\{?([A-Za-z_][A-Za-z0-9_]*)\}?(/.*)?", args[0])
            if var and var.group(1) in ABSOLUTE_PATH_VARIABLES:
                pass
            elif var:
                values = assigned_values(ctx.run_text, var.group(1))
                if not values:
                    f.add(line, "npm publish of a variable the script does not assign, whose value the check cannot see: %s" % shown)
                for value in values:
                    if not re.match(r"^(\./|/)", value):
                        f.add(line, "npm publish of an argument that is not a path starting with ./ or /: %s (%s=%s)" % (shown, var.group(1), value))
            elif not re.match(r"^(\./|/)", args[0]):
                f.add(line, "npm publish of an argument that is not a path starting with ./ or /: %s" % shown)
    if publish_at is not None:
        ctx.publishes = True
    note_toolchain(words, prog, shown, line, ctx)
    builds = False
    if prog == "cargo":
        sub = cargo_subcommand(words)
        if sub == "publish":
            ctx.publishes = True
        if sub in ("package", "publish"):
            ctx.packages = True
        if sub in BUILD_SUBCOMMANDS or (sub in ("package", "publish") and "--no-verify" not in words):
            builds = True
        if sub == "install":
            for w in words:
                m = re.match(r"^wasm-bindgen-cli@(.+)$", w)
                if m:
                    ctx.bindgen = m.group(1)
                if w.startswith("cargo-semver-checks@") and not ctx.semver_line:
                    ctx.semver_line = line
    elif prog in ("npm", "pnpm", "yarn") and len(words) > 1 and words[1] in ("install", "i", "ci", "add"):
        builds = True
    elif prog in ("npx", "wasm-pack") or (prog in ("pip", "pip3") and len(words) > 1 and words[1] == "install"):
        builds = True
    if prog == "wasm-pack" or any("build-wasm-package" in w for w in words[:3]):
        builds = True
        if not ctx.wasm_line:
            ctx.wasm_line = line
    if ctx.oidc and builds:
        f.add(line, "a job that may ask for an OIDC token builds or installs: %s" % shown)


class Findings:
    def __init__(self, rel):
        self.rel = rel
        self.items = []

    def add(self, line, message):
        self.items.append("%s:%d: %s" % (self.rel, line, message))


def check_cargo(words, text, line, f, is_ci, deny_commands):
    """The cargo command that starts at words[0]."""
    i = 1
    toolchain = None
    locked = any(w in ("--locked", "--frozen") for w in words)
    sub = None
    while i < len(words):
        w = words[i]
        if w.startswith("+"):
            toolchain = w
            i += 1
        elif w in GLOBAL_WITH_VALUE:
            i += 2
        elif w.startswith("-"):
            i += 1
        else:
            sub = w
            break
    if sub is None and any(w in ("-V", "--version", "-vV", "--help", "-h", "--list") for w in words):
        return
    if sub is None:
        f.add(line, "a cargo command with no subcommand the check can read: %s" % text)
        return
    sub = CARGO_ALIASES.get(sub, sub)
    shown = " ".join(words)
    if sub == "install":
        if not any(w == "--locked" for w in words):
            f.add(line, "cargo install without --locked: %s" % shown)
        args = words[i + 1:]
        j = 0
        while j < len(args):
            a = args[j]
            if a in ("--version", "--vers"):
                j += 2
                continue
            if a.startswith("--version=") or (a.startswith("-") and a not in ("--git", "--path")):
                j += 1
                continue
            if a in ("--git", "--path", "--registry", "--index"):
                f.add(line, "cargo install from a source other than the pinned registry: %s" % shown)
                j += 2
                continue
            if not EXACT_CRATE.match(a):
                f.add(line, "cargo install of a tool without an exact version: %s" % a)
            j += 1
    elif sub == "deny":
        deny_commands.append((line, " ".join(words[:1] + [w for w in words[1:] if not w.startswith("+")])))
    elif sub in GATED and is_ci:
        f.add(line, "ci.yml runs cargo directly; call a script under scripts/gates/: %s" % shown)
    elif sub in LOCKED:
        if not any(w == "--locked" for w in words):
            f.add(line, "a cargo call without --locked: %s" % shown)
    elif sub not in OTHER:
        f.add(line, "a cargo subcommand the check does not know (%s): add it to the check deliberately: %s" % (sub, shown))
    del locked, toolchain


def check_run_text(value, line_of, f, is_ci, deny_commands, ctx):
    """One run script: expressions, then every command."""
    for m in EXPRESSION.finditer(value):
        f.add(line_of(m.start()), "an expression pasted into run text (pass it through env:): %s" % value[m.start():m.start() + 40].split("\n")[0])
    try:
        commands = split_commands(value)
    except Unreadable as err:
        f.add(line_of(0), "a run script the check cannot read (%s)" % err)
        return
    ctx.run_text = value
    check_commands(commands, value, line_of, f, is_ci, deny_commands, ctx)


def check_commands(commands, text, line_of, f, is_ci, deny_commands, ctx, depth=0):
    line = line_of(0)
    for idx, (original, sep) in enumerate(commands):
        for w in original:
            m = re.match(r"^(RUSTUP_TOOLCHAIN)=", w)
            if m:
                f.add(line, "a step sets RUSTUP_TOOLCHAIN (CI must build with the toolchain rust-toolchain.toml names)")
            m = re.match(r"^(RUSTFLAGS|RUSTDOCFLAGS|CARGO_ENCODED_RUSTFLAGS)=(.*)$", w)
            if m and SUPPRESS_FLAG.search(m.group(2)):
                f.add(line, "a step suppresses lints through %s" % m.group(1))
        words = strip_prefix(original)
        if not words:
            continue
        prog = base(words[0])
        shown = " ".join(words)[:120]
        if prog == "eval" or words[0].startswith("$") or words[0].startswith("`"):
            f.add(line, "a command word the check cannot read (%s)" % shown)
            continue
        if prog in SHELLS and "-c" in words:
            k = words.index("-c")
            if k + 1 < len(words):
                if re.search(r"\b(curl|wget)\b", words[k + 1]):
                    f.add(line, "a script fetched and run by a shell: %s" % shown)
                try:
                    inner = split_commands(words[k + 1])
                except Unreadable as err:
                    f.add(line, "a shell -c script the check cannot read (%s)" % err)
                    inner = []
                if depth < 4:
                    check_commands(inner, words[k + 1], line_of, f, is_ci, deny_commands, ctx, depth + 1)
        if prog in ("curl", "wget") and sep == "|" and idx + 1 < len(commands):
            nxt = strip_prefix(commands[idx + 1][0])
            if nxt and base(nxt[0]) in SHELLS | {"python", "python3", "perl", "ruby", "node"}:
                f.add(line, "a script piped into a shell: %s" % shown)
        if prog in SHELLS and idx > 0 and words[-1] in ("<",):
            f.add(line, "a shell reading a process substitution: %s" % shown)
        check_job_rules(words, prog, shown, line, f, ctx)
        if prog == "cargo":
            check_cargo(words, shown, line, f, is_ci, deny_commands)
        elif prog == "rustup" and len(words) > 1 and words[1] in ("default", "override"):
            f.add(line, "rustup sets the toolchain (CI must build with the toolchain rust-toolchain.toml names): %s" % shown)
        elif prog in ("npm", "pnpm", "yarn") and len(words) > 1 and words[1] in ("install", "i", "add"):
            if any(w in ("-g", "--global") for w in words):
                for w in words[2:]:
                    if w.startswith("-"):
                        continue
                    if not EXACT_NPM.match(w):
                        f.add(line, "npm install of a tool without an exact version: %s" % w)
        elif prog == "npx":
            f.add(line, "npx runs a package that is not pinned by the lockfile: %s" % shown)


# The workflow reader --------------------------------------------------------


def scalar(node):
    return node.value if isinstance(node, Y.Scalar) else None


def trigger_names(doc):
    node = doc.get("on")
    names = set()
    if isinstance(node, Y.Scalar):
        names.add(node.value)
    elif isinstance(node, Y.Sequence):
        for item in node.items:
            if isinstance(item, Y.Scalar):
                names.add(item.value)
    elif isinstance(node, Y.Mapping):
        for key, _ in node.pairs:
            names.add(key.value)
    return names


def line_fn(node):
    if isinstance(node, Y.Scalar):
        return node.line_at
    return lambda offset: getattr(node, "line", 1)


# A uses: of an action or workflow in this repository: the workspace-relative
# form (`./path`), read from the runner's checkout, and GitHub's
# self-repository form (`$/path`), read from the repository itself. Both name
# the same path, so the check reads the same file for either.
LOCAL_USE = ("./", "$/")


def local_use(value):
    """The repository path a local uses: names, or None for any other uses:."""
    return value[2:] if value.startswith(LOCAL_USE) else None


def check_action_use(mapping, root, f, is_release):
    node = mapping.get("uses")
    key = mapping.key("uses")
    line = key.line if key is not None else mapping.line
    if not isinstance(node, Y.Scalar):
        f.add(line, "a uses: that is not a plain text value")
        return None
    value = node.value
    if local_use(value) is not None:
        path = os.path.normpath(os.path.join(root, local_use(value).split("@")[0]))
        if not os.path.exists(path):
            f.add(line, "a local action or workflow the repository does not hold: %s" % value)
        return value
    if value.startswith("docker://"):
        if not re.search(r"@sha256:[0-9a-f]{64}$", value):
            f.add(line, "a container image without an @sha256 digest: %s" % value)
        return value
    if mapping.flow:
        f.add(line, "a uses: in a flow mapping (its version comment cannot be read): write the step as a block mapping")
    pin = value.split("@", 1)[1] if "@" in value else ""
    if not re.fullmatch(r"[0-9a-f]{40}", pin):
        f.add(line, "an action not pinned to a full commit: %s" % value)
    elif node.comment is None or not VERSION_COMMENT.match(node.comment.strip()):
        f.add(line, "an action pinned without its version in a comment (# v1.2.3): %s" % value)
    return value


def is_cache_action(value):
    name = value.split("@", 1)[0].lower()
    return bool(re.search(r"(^|/)(rust-cache|cache)(/|$)", name))


# A path written as the runner's temporary directory, or the workspace, in an
# expression of a with: input.
RUNNER_TEMP_EXPR = re.compile(r"^\$\{\{\s*runner\.temp\s*\}\}(/|$)")
WORKSPACE_EXPR = re.compile(r"^\$\{\{\s*github\.workspace\s*\}\}(/|$)")


def ignored_by_tree(root, rel):
    """Whether the .gitignore files of the tree at root ignore the file rel.

    git answers from the tree's .gitignore files alone: it runs against a
    repository of its own, made empty here, with no global or system
    configuration, so the answer is the one a fresh checkout of the tree
    gets. Returns True, False, or the reason git gave no answer."""
    env = dict(os.environ, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1")
    for name in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_CONFIG"):
        env.pop(name, None)
    try:
        with tempfile.TemporaryDirectory() as scratch:
            made = subprocess.run(["git", "init", "-q", scratch], env=env, capture_output=True, text=True)
            if made.returncode != 0:
                return "git init failed: %s" % made.stderr.strip()
            asked = subprocess.run(
                ["git", "--git-dir", os.path.join(scratch, ".git"), "--work-tree", root,
                 "check-ignore", "--no-index", "-q", "--", rel],
                env=env, capture_output=True, text=True)
    except OSError as err:
        return "git did not run: %s" % err
    if asked.returncode in (0, 1):
        return asked.returncode == 0
    return "git check-ignore failed: %s" % asked.stderr.strip()


def check_downloads(steps, root, f):
    """In a job that runs cargo package or cargo publish, every artifact is
    downloaded outside the checkout or into a folder the tree's .gitignore
    ignores.

    Cargo lists every file under the package root that git does not ignore,
    tracked or not, and refuses to package while one of them is not
    committed. A download into the checkout that .gitignore does not cover
    stops cargo package and cargo publish with "files in the working
    directory contain changes that were not yet committed"; --allow-dirty
    would pack the downloaded files into the crate. The checkout is taken to
    be the workspace, or the folder its path: input names."""
    if not isinstance(steps, Y.Sequence):
        return
    checkout = ""
    for step in steps.items:
        if not isinstance(step, Y.Mapping):
            continue
        uses = scalar(step.get("uses")) or ""
        with_ = step.get("with")
        if re.match(r"(?i)actions/checkout@", uses) and isinstance(with_, Y.Mapping):
            checkout = posixpath.normpath(scalar(with_.get("path")) or ".").strip("/")
            checkout = "" if checkout == "." else checkout
    for step in steps.items:
        if not isinstance(step, Y.Mapping):
            continue
        uses = scalar(step.get("uses")) or ""
        if not re.match(r"(?i)actions/download-artifact@", uses):
            continue
        line = step.key("uses").line
        with_ = step.get("with")
        node = with_.get("path") if isinstance(with_, Y.Mapping) else None
        path = scalar(node) if node is not None else "."
        if path is None:
            f.add(line, "a download-artifact path: that is not a plain text value, in a job that runs cargo package or publish")
            continue
        path = path.strip()
        if RUNNER_TEMP_EXPR.match(path) or path.startswith("/") or path.startswith("~"):
            continue
        path = WORKSPACE_EXPR.sub("", path)
        if EXPRESSION.search(path) or "\n" in path or "*" in path:
            f.add(line, "a download-artifact path the check cannot read, in a job that runs cargo package or publish (download to ${{ runner.temp }} or to a folder .gitignore ignores): %s" % path)
            continue
        rel = posixpath.normpath(path)
        if rel == ".." or rel.startswith("../"):
            continue
        if checkout:
            if rel == checkout or rel.startswith(checkout + "/"):
                rel = posixpath.normpath(rel[len(checkout):].lstrip("/") or ".")
            else:
                continue
        if rel == ".":
            f.add(line, "a download into the checkout's root in a job that runs cargo package or publish: cargo refuses the downloaded files as uncommitted changes (download to ${{ runner.temp }} or to a folder .gitignore ignores)")
            continue
        answer = ignored_by_tree(root, rel + "/downloaded")
        if answer is True:
            continue
        if answer is False:
            f.add(line, "a download into %s/, which .gitignore does not ignore, in a job that runs cargo package or publish: cargo refuses the downloaded files as uncommitted changes (ignore the folder in .gitignore, or download to ${{ runner.temp }})" % rel)
        else:
            f.add(line, "a download into %s/ in a job that runs cargo package or publish, and the check could not ask git whether .gitignore ignores it (%s)" % (rel, answer))


SEMVER_TOOLCHAIN = "scripts/gates/semver-toolchain"


def names_semver_toolchain(steps):
    """Whether a run script of the steps names scripts/gates/semver-toolchain."""
    if not isinstance(steps, Y.Sequence):
        return False
    for step in steps.items:
        run = step.get("run") if isinstance(step, Y.Mapping) else None
        if isinstance(run, Y.Scalar) and SEMVER_TOOLCHAIN in run.value:
            return True
    return False


def check_steps(steps, ctx, f, is_ci, is_release, deny_commands):
    if not isinstance(steps, Y.Sequence):
        f.add(getattr(steps, "line", 1), "steps that are not a list")
        return
    # The $GITHUB_ENV writes and the guards of every step, by its index, so a
    # toolchain variable is followed to the steps before its use.
    for index, step in enumerate(steps.items):
        run = step.get("run") if isinstance(step, Y.Mapping) else None
        if isinstance(run, Y.Scalar):
            for name, value in env_writes(run.value):
                ctx.env_writes.setdefault(name, []).append((index, value))
            for name in guarded_names(run.value):
                ctx.guards.setdefault(name, []).append(index)
    for index, step in enumerate(steps.items):
        if not isinstance(step, Y.Mapping):
            f.add(getattr(step, "line", 1), "a step that is not a mapping")
            continue
        ctx.step_index = index
        ctx.step_env = env_map(step.get("env"))
        run = step.get("run")
        if run is not None:
            if not isinstance(run, Y.Scalar):
                f.add(run.line, "a run: that is not text")
            else:
                check_run_text(run.value, run.line_at, f, is_ci, deny_commands, ctx)
        with_ = step.get("with")
        if isinstance(with_, Y.Mapping):
            script = with_.get("script")
            if isinstance(script, Y.Scalar) and EXPRESSION.search(script.value):
                f.add(script.line_at(EXPRESSION.search(script.value).start()), "an expression pasted into a script input (pass it through env:)")


def needs_of(job):
    """The job names a job's `needs:` lists, as a set; a scalar names one."""
    needs = job.get("needs") if isinstance(job, Y.Mapping) else None
    if isinstance(needs, Y.Scalar):
        return {needs.value}
    if isinstance(needs, Y.Sequence):
        return {item.value for item in needs.items if isinstance(item, Y.Scalar)}
    return set()


# The order the release keeps, where the jobs exist: the job, and a job it
# must wait for, with the reason.
RELEASE_ORDER = (
    ("publish-npm", "publish-crate",
     "publish-npm does not wait for publish-crate (needs: publish-crate): the npm package names the crate's version, so the crate is published first"),
    ("attest", "rebuild-npm",
     "attest does not wait for the independent npm build (needs: rebuild-npm): nothing is signed before a second build gives the same bytes"),
)


def check_release_order(jobs, f):
    for job, first, message in RELEASE_ORDER:
        node = jobs.get(job)
        if isinstance(node, Y.Mapping) and first not in needs_of(node):
            f.add(jobs.key(job).line, message)


def check_workflow(path, root, rel, is_ci, is_release, release_calls=False):
    f = Findings(rel)
    deny_commands = []
    try:
        text = open(path, encoding="utf-8").read()
    except (OSError, UnicodeDecodeError) as err:
        f.add(1, "unreadable: %s" % err)
        return f, deny_commands
    try:
        doc = Y.read(text)
    except Y.Refusal as err:
        f.add(err.line, "YAML the check does not take: %s" % err.message)
        return f, deny_commands
    if not isinstance(doc, Y.Mapping):
        f.add(1, "a workflow that is not a mapping")
        return f, deny_commands

    triggers = trigger_names(doc)
    if "pull_request_target" in triggers:
        f.add(doc.key("on").line, "a pull_request_target trigger")
    if "on" not in {k.value for k, _ in doc.pairs}:
        f.add(1, "the workflow names no trigger (on:)")

    top = doc.get("permissions")
    if top is None:
        f.add(1, "the workflow has no top-level permissions: {}")
    elif not (isinstance(top, Y.Mapping) and not top.pairs):
        f.add(top.line, "the workflow grants permissions at its top; grant them per job")
    if is_ci and doc.get("concurrency") is None:
        f.add(1, "ci.yml has no concurrency group")

    jobs = doc.get("jobs")
    if not isinstance(jobs, Y.Mapping) or not jobs.pairs:
        f.add(1, "the workflow has no jobs")
        jobs = Y.Mapping(1)
    if is_release:
        check_release_order(jobs, f)
    for key, job in jobs.pairs:
        name = key.value
        if not isinstance(job, Y.Mapping):
            f.add(key.line, "job '%s' is not a mapping" % name)
            continue
        perms = job.get("permissions")
        if perms is None:
            f.add(key.line, "job '%s' names no permissions:" % name)
        elif not isinstance(perms, Y.Mapping):
            f.add(perms.line, "job '%s' sets permissions as one word (write-all, read-all): name each scope" % name)
        else:
            for pkey, pval in perms.pairs:
                if not isinstance(pval, Y.Scalar) or pval.value not in ("read", "write", "none"):
                    f.add(pkey.line, "a permission that is not read, write or none: %s" % pkey.value)
                elif pval.value == "write" and not (pval.comment and pval.comment.strip()):
                    f.add(pkey.line, "a write grant without a comment saying why (block style, comment after the value): %s" % pkey.value)
        if job.get("timeout-minutes") is None and job.get("uses") is None:
            f.add(key.line, "job '%s' has no timeout-minutes:" % name)
        oidc = False
        writes = False
        if isinstance(perms, Y.Mapping):
            grant = perms.get("id-token")
            oidc = isinstance(grant, Y.Scalar) and grant.value == "write"
            writes = any(isinstance(pval, Y.Scalar) and pval.value == "write" for _, pval in perms.pairs)
        ctx = Context(root, oidc, writes, env_map(doc.get("env")), env_map(job.get("env")))
        if job.get("steps") is not None:
            check_steps(job.get("steps"), ctx, f, is_ci, is_release, deny_commands)
            if ctx.packages:
                check_downloads(job.get("steps"), root, f)
        # A job that holds a write grant (an OIDC token, a signature, a push)
        # or publishes runs no toolchain that may move: it names an exact
        # release, which the workflow writes at that run.
        if ctx.writes or ctx.publishes:
            what = "holds a write grant" if ctx.writes else "publishes"
            for line, why, shown in ctx.moving:
                f.add(line, "a job that %s runs a toolchain that names no exact release (%s); name the release X.Y.Z the workflow resolved at that run: %s" % (what, why, shown))
        want = lock_bindgen(root)
        if ctx.wasm_line and ctx.bindgen != want:
            f.add(ctx.wasm_line, "a job that runs wasm-pack without cargo install --locked wasm-bindgen-cli@%s (the version Cargo.lock locks; found '%s')" % (want, ctx.bindgen))
        # cargo-semver-checks reads the rustdoc JSON of the compiler it runs
        # with, and a new stable may write a format the pinned version does
        # not read: a job that installs it runs on the exact release
        # scripts/gates/semver-toolchain names.
        if ctx.semver_line and not names_semver_toolchain(job.get("steps")):
            f.add(ctx.semver_line, "a job that installs cargo-semver-checks and names no %s: it runs on the stable channel, whose rustdoc JSON the pinned version may not read (install the release that file names in place of stable)" % SEMVER_TOOLCHAIN)
        container = job.get("container")
        if isinstance(container, Y.Scalar) and not re.search(r"@sha256:[0-9a-f]{64}$", container.value):
            f.add(container.line, "a container image without an @sha256 digest: %s" % container.value)

    for node in Y.walk(doc):
        if isinstance(node, Y.Mapping):
            if node.get("uses") is not None or node.key("uses") is not None:
                value = check_action_use(node, root, f, is_release)
                if value is not None:
                    if re.match(r"(?i)actions/checkout(/|@|$)", value):
                        with_ = node.get("with")
                        pc = with_.get("persist-credentials") if isinstance(with_, Y.Mapping) else None
                        if not (isinstance(pc, Y.Scalar) and pc.value == "false"):
                            f.add(node.key("uses").line, "a checkout without persist-credentials: false")
                    if is_release and is_cache_action(value):
                        f.add(node.key("uses").line, "a cache restored in the release workflow: %s" % value)
                    elif release_calls and is_cache_action(value):
                        f.add(node.key("uses").line, "a cache restored in a workflow the release workflow calls: %s" % value)
                    if local_use(value) is not None:
                        read_local(value, root, f, is_ci, is_release, deny_commands)
            if (is_release or release_calls) and node.key("cache") is not None and isinstance(node.get("cache"), Y.Scalar) and node.get("cache").value not in ("", "false"):
                f.add(node.key("cache").line, "a cache input in the release workflow" if is_release else "a cache input in a workflow the release workflow calls")
            for pkey, pval in node.pairs:
                if pkey.value == "shell" and isinstance(pval, Y.Scalar) and not re.fullmatch(r"(bash|sh)( -[a-z]+( [a-z]+)?)*( \{0\})?", pval.value):
                    f.add(pkey.line, "a shell: the check does not read (%s)" % pval.value)
                if pkey.value in RUSTFLAG_KEYS and isinstance(pval, Y.Scalar) and SUPPRESS_FLAG.search(pval.value):
                    f.add(pkey.line, "a workflow env suppresses lints through %s" % pkey.value)
                if pkey.value == "RUSTUP_TOOLCHAIN":
                    f.add(pkey.line, "a workflow sets RUSTUP_TOOLCHAIN (CI must build with the toolchain rust-toolchain.toml names)")
                if pkey.value == "secrets" and isinstance(pval, Y.Scalar) and pval.value == "inherit":
                    secret_line(f, pkey.line, "secrets: inherit", triggers)
        if isinstance(node, (Y.Scalar,)) and node.style != "null":
            m = SECRET.search(node.value)
            if m:
                secret_line(f, node.line_at(m.start()), "a secret", triggers)
    return f, deny_commands


def secret_line(f, line, what, triggers):
    if "pull_request" in triggers:
        f.add(line, "a workflow a pull request triggers names a secret (%s)" % what)


def read_local(value, root, f, is_ci, is_release, deny_commands):
    """A local composite action: its steps are read as a workflow's are."""
    path = os.path.normpath(os.path.join(root, local_use(value)))
    if os.path.isdir(path):
        for name in ("action.yml", "action.yaml"):
            if os.path.isfile(os.path.join(path, name)):
                path = os.path.join(path, name)
                break
        else:
            return
    if not os.path.isfile(path) or path.endswith("/action.yml") is False and path.endswith("/action.yaml") is False:
        return
    try:
        doc = Y.read(open(path, encoding="utf-8").read())
    except (OSError, Y.Refusal) as err:
        f.add(1, "a local action the check cannot read: %s (%s)" % (value, err))
        return
    runs = doc.get("runs") if isinstance(doc, Y.Mapping) else None
    using = runs.get("using") if isinstance(runs, Y.Mapping) else None
    if not (isinstance(using, Y.Scalar) and using.value == "composite"):
        f.add(1, "a local action that is not composite is not read by this check: %s" % value)
        return
    check_steps(runs.get("steps"), Context(root), f, is_ci, is_release, deny_commands)


def check_dependabot(path, rel):
    f = Findings(rel)
    try:
        doc = Y.read(open(path, encoding="utf-8").read())
    except (OSError, Y.Refusal) as err:
        f.add(getattr(err, "line", 1), "dependabot.yml cannot be read: %s" % getattr(err, "message", err))
        return f
    updates = doc.get("updates") if isinstance(doc, Y.Mapping) else None
    if not isinstance(updates, Y.Sequence):
        f.add(1, "dependabot.yml has no updates list")
        return f
    ecosystems = []
    for entry in updates.items:
        if not isinstance(entry, Y.Mapping):
            f.add(getattr(entry, "line", 1), "an update entry that is not a mapping")
            continue
        eco = scalar(entry.get("package-ecosystem"))
        ecosystems.append(eco)
        if eco == "cargo" and scalar(entry.get("versioning-strategy")) != "lockfile-only":
            f.add(entry.line, "a dependabot cargo entry without versioning-strategy: lockfile-only")
    if "github-actions" not in ecosystems:
        f.add(1, "dependabot.yml does not cover github-actions")
    return f


def called_workflows(path):
    """The local workflows a workflow's jobs call (`uses: ./.github/workflows/x.yml`
    or `uses: $/.github/workflows/x.yml`),
    by file name. A workflow the check cannot read calls none here; its own
    check reports it."""
    try:
        doc = Y.read(open(path, encoding="utf-8").read())
    except (OSError, UnicodeDecodeError, Y.Refusal):
        return set()
    jobs = doc.get("jobs") if isinstance(doc, Y.Mapping) else None
    out = set()
    if isinstance(jobs, Y.Mapping):
        for _, job in jobs.pairs:
            uses = job.get("uses") if isinstance(job, Y.Mapping) else None
            if isinstance(uses, Y.Scalar):
                m = re.fullmatch(r"[.$]/\.github/workflows/([^/@]+\.ya?ml)", uses.value.strip())
                if m:
                    out.add(m.group(1))
    return out


def release_called(wf_dir):
    """Every workflow release.yml reaches through its calls, at any depth. A
    run the release starts restores no cache in any of them: a cache a pull
    request wrote could change what the release's own checks build and run."""
    seen, todo = set(), ["release.yml"]
    while todo:
        name = todo.pop()
        for callee in called_workflows(os.path.join(wf_dir, name)):
            if callee not in seen and callee != "release.yml":
                seen.add(callee)
                todo.append(callee)
    return seen


# The tests ci.yml runs in parts, one job of parts per system, each part a
# row of the job's matrix whose `gates` the job passes to
# scripts/gates/matrix.sh. What each job must run, in names matrix.sh --list
# knows: every step of @tests on Linux, the all-features tests, the bindings'
# and the language server's on macOS and Windows. A step that has parts
# (test-all-features.<part>) is expected as its parts.
SYSTEM_STEPS = ("test-all-features", "doctest-all-features", "test-wasm-crate-xstate", "test-lsp-crate")
TEST_PARTS = (
    ("test-parts-ubuntu", ("@tests",)),
    ("test-parts-macos", SYSTEM_STEPS),
    ("test-parts-windows", SYSTEM_STEPS),
)
GATES_ENV = re.compile(r"\$\{\{\s*matrix\.gates\s*\}\}")
GATES_RUN = re.compile(r"scripts/gates/matrix\.sh\b.*\$(GATES\b|\{GATES\})")


def matrix_listing(root):
    """The (group, step) pairs scripts/gates/matrix.sh --list prints, or an error text."""
    script = os.path.join(root, "scripts", "gates", "matrix.sh")
    if not os.path.isfile(script):
        return [], None
    try:
        out = subprocess.run(["bash", script, "--list"], cwd=root, capture_output=True, text=True, timeout=120)
    except (OSError, subprocess.SubprocessError) as err:
        return [], "scripts/gates/matrix.sh --list did not run: %s" % err
    if out.returncode != 0:
        return [], "scripts/gates/matrix.sh --list exits %d: %s" % (out.returncode, (out.stderr or out.stdout).strip()[:300])
    pairs = []
    for line in out.stdout.splitlines():
        words = line.split()
        if len(words) == 2:
            pairs.append((words[0], words[1]))
    return pairs, None


def check_test_parts(root, path):
    """Each job of test parts in ci.yml runs, over its rows, every step it must
    run once: no step left out, none run twice, none it need not run. Holds
    when matrix.sh lists parts of @tests; prints the findings, returns 1 on one."""
    listing, err = matrix_listing(root)
    if err:
        print("ci.yml: the test parts cannot be checked: %s" % err)
        return 1
    if not any(group.startswith("@tests/") for group, _ in listing):
        return 0
    steps = {step for _, step in listing}
    members = {}
    for group, step in listing:
        if group != "named":
            members.setdefault(group, []).append(step)

    def expand(token):
        if token.startswith("@"):
            return members.get(token)
        return [token] if token in steps else None

    def parted(names):
        out = []
        for name in names:
            parts = sorted(s for s in steps if s.startswith(name + "."))
            out.extend(parts or [name])
        return out

    try:
        doc = Y.read(open(path, encoding="utf-8").read())
    except (OSError, UnicodeDecodeError, Y.Refusal):
        return 0  # check_workflow has refused the file already
    jobs = doc.get("jobs") if isinstance(doc, Y.Mapping) else None
    jobs = jobs if isinstance(jobs, Y.Mapping) else Y.Mapping(1)
    found = []
    known = {name for name, _ in TEST_PARTS}
    for key, _ in jobs.pairs:
        if key.value.startswith("test-parts-") and key.value not in known:
            found.append("ci.yml:%d: job '%s' is a job of test parts the check does not know (it knows %s)" % (key.line, key.value, ", ".join(sorted(known))))
    for name, must in TEST_PARTS:
        job = jobs.get(name)
        if not isinstance(job, Y.Mapping):
            found.append("ci.yml: there is no job '%s', though scripts/gates/matrix.sh lists parts of @tests" % name)
            continue
        line = jobs.key(name).line
        tied = False
        for step in job.get("steps").items if isinstance(job.get("steps"), Y.Sequence) else []:
            env = step.get("env") if isinstance(step, Y.Mapping) else None
            gates = env.get("GATES") if isinstance(env, Y.Mapping) else None
            run = step.get("run") if isinstance(step, Y.Mapping) else None
            if isinstance(gates, Y.Scalar) and GATES_ENV.fullmatch(gates.value.strip()) and isinstance(run, Y.Scalar) and GATES_RUN.search(run.value):
                tied = True
        if not tied:
            found.append("ci.yml:%d: job '%s' has no step that runs scripts/gates/matrix.sh with $GATES set to ${{ matrix.gates }}" % (line, name))
        strategy = job.get("strategy")
        matrix = strategy.get("matrix") if isinstance(strategy, Y.Mapping) else None
        rows = matrix.get("include") if isinstance(matrix, Y.Mapping) else None
        if not isinstance(rows, Y.Sequence) or not rows.items:
            found.append("ci.yml:%d: job '%s' has no strategy.matrix.include rows" % (line, name))
            continue
        ran = []
        for row in rows.items:
            gates = row.get("gates") if isinstance(row, Y.Mapping) else None
            row_line = getattr(row, "line", line)
            if not isinstance(gates, Y.Scalar) or not gates.value.split():
                found.append("ci.yml:%d: a row of job '%s' names no gates" % (row_line, name))
                continue
            for token in gates.value.split():
                got = expand(token)
                if got is None:
                    found.append("ci.yml:%d: job '%s' runs '%s', which scripts/gates/matrix.sh --list does not name" % (gates.line, name, token))
                else:
                    ran.extend(got)
        want = parted(sum((expand(t) or [] for t in must), []))
        for step in sorted(set(ran)):
            if ran.count(step) > 1:
                found.append("ci.yml:%d: job '%s' runs %s in %d rows; each step runs once" % (line, name, step, ran.count(step)))
        for step in sorted(set(want) - set(ran)):
            found.append("ci.yml:%d: job '%s' does not run %s, one of its steps (%s, a step with parts as its parts)" % (line, name, step, " ".join(must)))
        for step in sorted(set(ran) - set(want)):
            found.append("ci.yml:%d: job '%s' runs %s, which is not one of its steps (%s, a step with parts as its parts)" % (line, name, step, " ".join(must)))
    if found:
        print("\n".join(found))
        return 1
    print("ok   the test parts of ci.yml run each step they must once (%s)" % ", ".join(name for name, _ in TEST_PARTS))
    return 0


# The coverage of ci.yml, measured in parts: a job of parts whose matrix rows
# pass their `part` to scripts/ci/coverage.sh --part, together measuring each
# part `coverage.sh --parts` names once, and the job named "Coverage" (the
# required check) that waits for that job even when a part fails, refuses
# unless its result is success and merges the parts.
COVERAGE_SCRIPT = "scripts/ci/coverage.sh"
COVERAGE_NAME = "Coverage"
PART_ENV = re.compile(r"\$\{\{\s*matrix\.part\s*\}\}")
PART_RUN = re.compile(r"scripts/ci/coverage\.sh\s+--part\s+\"?\$(PART\b|\{PART\})")
MERGE_RUN = re.compile(r"scripts/ci/coverage\.sh\s+--merge\b")


def coverage_parts(root):
    """The parts scripts/ci/coverage.sh --parts names (None when the tree has
    no such script), and an error text."""
    script = os.path.join(root, COVERAGE_SCRIPT)
    if not os.path.isfile(script):
        return None, None
    try:
        out = subprocess.run(["bash", script, "--parts"], cwd=root, capture_output=True, text=True, timeout=60)
    except (OSError, subprocess.SubprocessError) as err:
        return None, "%s --parts did not run: %s" % (COVERAGE_SCRIPT, err)
    if out.returncode != 0:
        return None, "%s --parts exits %d: %s" % (COVERAGE_SCRIPT, out.returncode, (out.stderr or out.stdout).strip()[:300])
    parts = out.stdout.split()
    if not parts:
        return None, "%s --parts names no part" % COVERAGE_SCRIPT
    return parts, None


def steps_of(job):
    steps = job.get("steps") if isinstance(job, Y.Mapping) else None
    return [s for s in steps.items if isinstance(s, Y.Mapping)] if isinstance(steps, Y.Sequence) else []


def step_env(step, name):
    env = step.get("env")
    value = env.get(name) if isinstance(env, Y.Mapping) else None
    return value.value.strip() if isinstance(value, Y.Scalar) else None


def step_run(step):
    run = step.get("run")
    return run.value if isinstance(run, Y.Scalar) else ""


def matrix_parts(job):
    """The `part` of each row of a job's matrix, as (value, line) pairs: a
    `part:` list, and the `part` of each `include:` row."""
    strategy = job.get("strategy")
    matrix = strategy.get("matrix") if isinstance(strategy, Y.Mapping) else None
    if not isinstance(matrix, Y.Mapping):
        return []
    rows = []
    listed = matrix.get("part")
    if isinstance(listed, Y.Sequence):
        rows.extend((item.value, item.line) for item in listed.items if isinstance(item, Y.Scalar))
    elif isinstance(listed, Y.Scalar):
        rows.append((listed.value, listed.line))
    include = matrix.get("include")
    if isinstance(include, Y.Sequence):
        for row in include.items:
            value = row.get("part") if isinstance(row, Y.Mapping) else None
            if isinstance(value, Y.Scalar):
                rows.append((value.value, value.line))
    return rows


def check_coverage_parts(root, path):
    """The coverage parts of ci.yml measure each part coverage.sh names once,
    and the job named Coverage merges them; prints the findings, returns 1 on
    one. Holds when the tree has scripts/ci/coverage.sh."""
    parts, err = coverage_parts(root)
    if err:
        print("ci.yml: the coverage parts cannot be checked: %s" % err)
        return 1
    if parts is None:
        return 0
    try:
        doc = Y.read(open(path, encoding="utf-8").read())
    except (OSError, UnicodeDecodeError, Y.Refusal):
        return 0  # check_workflow has refused the file already
    jobs = doc.get("jobs") if isinstance(doc, Y.Mapping) else None
    jobs = jobs if isinstance(jobs, Y.Mapping) else Y.Mapping(1)
    found = []
    named = [key for key, job in jobs.pairs
             if isinstance(job, Y.Mapping) and isinstance(job.get("name"), Y.Scalar) and job.get("name").value == COVERAGE_NAME]
    if len(named) != 1:
        print("ci.yml: %s, the required check that merges the coverage parts" % (
            "no job is named '%s'" % COVERAGE_NAME if not named else
            "%d jobs are named '%s' (%s)" % (len(named), COVERAGE_NAME, ", ".join(k.value for k in named))))
        return 1
    key = named[0]
    merger = jobs.get(key.value)
    label = "job '%s' (%s)" % (key.value, COVERAGE_NAME)
    if not any(MERGE_RUN.search(step_run(s)) for s in steps_of(merger)):
        found.append("ci.yml:%d: %s does not run %s --merge" % (key.line, label, COVERAGE_SCRIPT))
    measuring = [name for name, job in jobs.pairs
                 if any(PART_RUN.search(step_run(s)) and PART_ENV.fullmatch(step_env(s, "PART") or "") for s in steps_of(job))]
    if not measuring:
        found.append("ci.yml:%d: no job has a step that runs %s --part with $PART set to ${{ matrix.part }}" % (key.line, COVERAGE_SCRIPT))
    for name, job in jobs.pairs:
        if name.value in [m.value for m in measuring] or not isinstance(job, Y.Mapping):
            continue
        if any("coverage.sh --part" in step_run(s) for s in steps_of(job)):
            found.append("ci.yml:%d: job '%s' has no step that runs %s --part with $PART set to ${{ matrix.part }}" % (name.line, name.value, COVERAGE_SCRIPT))
    if len(measuring) > 1:
        found.append("ci.yml: %d jobs measure coverage parts (%s); one job of parts measures them all" % (len(measuring), ", ".join(m.value for m in measuring)))
    if len(measuring) == 1:
        pname = measuring[0].value
        pjob = jobs.get(pname)
        if pname not in needs_of(merger):
            found.append("ci.yml:%d: %s does not wait for the parts (needs: %s)" % (key.line, label, pname))
        cond = merger.get("if")
        if not (isinstance(cond, Y.Scalar) and re.search(r"\balways\(\)", cond.value)):
            found.append("ci.yml:%d: %s has no if: always(), so it is skipped, and the required check reads as passed, when a part fails" % (key.line, label))
        result = re.compile(r"\$\{\{\s*needs\.%s\.result\s*\}\}" % re.escape(pname))
        if not any(result.fullmatch(step_env(s, "RESULT") or "") and "success" in step_run(s) for s in steps_of(merger)):
            found.append("ci.yml:%d: %s has no step that reads ${{ needs.%s.result }} as RESULT and refuses unless it is success" % (key.line, label, pname))
        rows = matrix_parts(pjob)
        ran = [value for value, _ in rows]
        for value in sorted(set(ran)):
            if ran.count(value) > 1:
                found.append("ci.yml:%d: job '%s' measures the part '%s' in %d rows; each part runs once" % (measuring[0].line, pname, value, ran.count(value)))
            if value not in parts:
                found.append("ci.yml:%d: job '%s' measures the part '%s', which %s --parts does not name (it names %s)" % (measuring[0].line, pname, value, COVERAGE_SCRIPT, " ".join(parts)))
        for value in parts:
            if value not in ran:
                found.append("ci.yml:%d: job '%s' does not measure the part '%s', one %s --parts names" % (measuring[0].line, pname, value, COVERAGE_SCRIPT))
    if found:
        print("\n".join(found))
        return 1
    print("ok   the coverage parts of ci.yml measure each part once (%s) and %s merges them" % (" ".join(parts), label))
    return 0


# tombi, the TOML linter, comes from scripts/ci/install-tombi.sh alone: the
# script pins one exact release and the SHA-256 of its archive and checks the
# archive before it extracts anything. A job runs tombi only after a step of
# its own ran the script; nothing else installs or fetches tombi (cargo, pip,
# pipx, uv, uvx, npm, npx, brew, a download). ci.yml runs `tombi lint`.
TOMBI_INSTALLER = "scripts/ci/install-tombi.sh"
TOMBI_INSTALLERS = {"cargo", "cargo-binstall", "pip", "pip3", "pipx", "uv", "uvx", "npm", "pnpm", "yarn", "npx", "brew", "curl", "wget", "gh"}
TOMBI_VERSION_PIN = re.compile(r"^TOMBI_VERSION=[0-9]+\.[0-9]+\.[0-9]+$", re.M)
TOMBI_SHA_PIN = re.compile(r"^TOMBI_SHA256=[0-9a-f]{64}$", re.M)
TOMBI_SHA_CHECK = re.compile(r"\bsha256sum\s+--check\b")


def check_tombi(root, files):
    """tombi in the workflows comes from the pinned installer; prints the
    findings, returns 1 on one. Holds when the tree has the installer."""
    script = os.path.join(root, TOMBI_INSTALLER)
    if not os.path.isfile(script):
        return 0
    found = []
    try:
        text = open(script, encoding="utf-8").read()
    except (OSError, UnicodeDecodeError) as err:
        print("%s: unreadable (%s)" % (TOMBI_INSTALLER, err))
        return 1
    if not TOMBI_VERSION_PIN.search(text):
        found.append("%s pins no exact tombi version (a line TOMBI_VERSION=X.Y.Z)" % TOMBI_INSTALLER)
    if not TOMBI_SHA_PIN.search(text):
        found.append("%s pins no SHA-256 of the archive (a line TOMBI_SHA256=<64 hex digits>)" % TOMBI_INSTALLER)
    if not TOMBI_SHA_CHECK.search(text):
        found.append("%s does not check the archive with sha256sum --check" % TOMBI_INSTALLER)
    linted = False
    for path in files:
        rel = os.path.relpath(path, root)
        try:
            doc = Y.read(open(path, encoding="utf-8").read())
        except (OSError, UnicodeDecodeError, Y.Refusal):
            continue  # check_workflow has refused the file already
        jobs = doc.get("jobs") if isinstance(doc, Y.Mapping) else None
        if not isinstance(jobs, Y.Mapping):
            continue
        for name, job in jobs.pairs:
            installed = False
            for step in steps_of(job):
                uses = step.get("uses")
                if isinstance(uses, Y.Scalar) and "tombi" in uses.value.lower():
                    found.append("%s:%d: job '%s' installs tombi other than with %s, which pins the release and its SHA-256: uses: %s" % (rel, step.key("uses").line, name.value, TOMBI_INSTALLER, uses.value.strip()[:120]))
                run = step.get("run")
                if not isinstance(run, Y.Scalar):
                    continue
                try:
                    commands = split_commands(run.value)
                except Unreadable:
                    continue  # check_workflow has refused the script already
                runs_installer = False
                for original, _ in commands:
                    words = strip_prefix(original)
                    if not words:
                        continue
                    prog = base(words[0])
                    if prog in SHELLS and len(words) > 1 and words[1] == TOMBI_INSTALLER:
                        runs_installer = True
                    elif prog == "tombi":
                        if not installed:
                            found.append("%s:%d: job '%s' runs tombi without installing it with %s in an earlier step: %s" % (rel, run.line, name.value, TOMBI_INSTALLER, " ".join(words)[:120]))
                        if len(words) > 1 and words[1] == "lint" and os.path.basename(path) == "ci.yml":
                            linted = True
                    elif prog in TOMBI_INSTALLERS and any("tombi" in w for w in words[1:]):
                        found.append("%s:%d: job '%s' installs tombi other than with %s, which pins the release and its SHA-256: %s" % (rel, run.line, name.value, TOMBI_INSTALLER, " ".join(words)[:120]))
                installed = installed or runs_installer
    if not linted:
        found.append("ci.yml runs no tombi lint, though the tree has %s" % TOMBI_INSTALLER)
    if found:
        print("\n".join(found))
        return 1
    print("ok   tombi comes from %s alone, and ci.yml runs tombi lint" % TOMBI_INSTALLER)
    return 0


def main(argv):
    root = os.path.abspath(argv[1])
    wf_dir = os.path.join(root, ".github", "workflows")
    files = sorted(
        os.path.join(wf_dir, n) for n in (os.listdir(wf_dir) if os.path.isdir(wf_dir) else [])
        if n.endswith((".yml", ".yaml"))
    )
    if not files:
        print("no workflow under %s" % wf_dir)
        return 2
    failed = False
    deny_ci = []
    called = release_called(wf_dir)
    for path in files:
        name = os.path.basename(path)
        rel = os.path.relpath(path, root)
        f, deny = check_workflow(path, root, rel, name == "ci.yml", name == "release.yml", name in called)
        if name == "ci.yml":
            deny_ci = deny
        if f.items:
            print("\n".join(f.items))
            failed = True
        else:
            print("ok   %s" % rel)

    ci = os.path.join(wf_dir, "ci.yml")
    if os.path.isfile(ci):
        # deny.toml's header lists, one `# CI:  <command>` line each, the
        # cargo deny commands ci.yml runs; the two sets must be equal.
        headers = []
        try:
            for line in open(os.path.join(root, "deny.toml"), encoding="utf-8"):
                if line.startswith("# CI:"):
                    headers.append(" ".join(line[5:].split()))
        except OSError:
            pass
        ran = {" ".join(c.split()): ln for ln, c in deny_ci}
        if not deny_ci:
            print("ci.yml runs no cargo deny")
            failed = True
        elif not headers:
            print("deny.toml's header names no command (a line `# CI:  <command>` for each)")
            failed = True
        else:
            for command, ln in sorted(ran.items(), key=lambda kv: kv[1]):
                if command not in headers:
                    print("ci.yml:%d: ci.yml runs '%s', which deny.toml's header does not name (it names: %s)" % (ln, command, "; ".join(headers)))
                    failed = True
            for command in headers:
                if command not in ran:
                    print("deny.toml's header says '%s', ci.yml does not run it" % command)
                    failed = True
            if not failed:
                print("ok   deny.toml's header names the commands ci.yml runs: %s" % "; ".join(headers))
        if check_test_parts(root, ci):
            failed = True
        if check_coverage_parts(root, ci):
            failed = True

    if check_tombi(root, files):
        failed = True

    dep = os.path.join(root, ".github", "dependabot.yml")
    if not os.path.isfile(dep):
        print(".github/dependabot.yml does not exist")
        failed = True
    else:
        f = check_dependabot(dep, ".github/dependabot.yml")
        if f.items:
            print("\n".join(f.items))
            failed = True
        else:
            print("ok   .github/dependabot.yml")

    # The release the semver check runs on is exact, when the tree has the file.
    pin = os.path.join(root, SEMVER_TOOLCHAIN)
    if os.path.isfile(pin):
        try:
            value = open(pin, encoding="utf-8").read()
        except (OSError, UnicodeDecodeError) as err:
            value = "unreadable (%s)" % err
        if not re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+\n?", value):
            print("%s holds '%s', not one exact release (X.Y.Z)" % (SEMVER_TOOLCHAIN, value.strip()))
            failed = True
        else:
            print("ok   %s names %s" % (SEMVER_TOOLCHAIN, value.strip()))

    # No script under scripts/ chooses the toolchain.
    var = "RUSTUP_" + "TOOLCHAIN"
    hits = []
    scripts = os.path.join(root, "scripts")
    pattern = re.compile(r"^[^#]*(^|[\s;(&|])(export\s+)?" + var + r"=")
    pattern2 = re.compile(r"^[^#]*\brustup\s+(default|override\s+set)\b")
    for dirpath, _, names in os.walk(scripts):
        for n in sorted(names):
            p = os.path.join(dirpath, n)
            try:
                lines = open(p, encoding="utf-8", errors="replace").read().split("\n")
            except OSError as err:
                hits.append("%s:1: unreadable (%s)" % (os.path.relpath(p, root), err))
                continue
            for k, ln in enumerate(lines, 1):
                if pattern.search(ln) or pattern2.search(ln):
                    hits.append("%s:%d: %s" % (os.path.relpath(p, root), k, ln.strip()))
    if hits:
        print("a script under scripts/ sets the toolchain (CI must build with the toolchain rust-toolchain.toml names):")
        print("\n".join(hits))
        failed = True
    else:
        print("ok   no script under scripts/ sets the toolchain")
    return 1 if failed else 0


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print("usage: workflow_rules.py <root>", file=sys.stderr)
        sys.exit(2)
    sys.exit(main(sys.argv))
