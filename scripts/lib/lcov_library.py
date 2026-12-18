"""Library line coverage from an lcov file: the lines of src/ that a build
without cfg(test) compiles.

Used by scripts/ci/coverage.sh. llvm-cov counts every instrumented line of
a source file, including the unit-test modules written inside it
(`#[cfg(test)] mod tests { ... }`), which hold no library code and are
covered almost entirely by construction. This reads the lcov export and the
source files, drops the lines of every item behind `#[cfg(test)]` (a module,
a function, an impl, a use, ...; the item runs to its closing brace or to
its semicolon, found with comments, strings and character literals blanked),
and writes the totals of what is left as the JSON shape llvm-cov's own
summary has (`data[0].totals.lines`), so the judge reads one format. It
also writes the same totals for each directory directly under src/ (src/
resolve, src/interpret, src/codegen, ...) as `data[0].directories`, keyed
by the directory's path, and the files directly in src/ under "src", and
prints one line for each; these are reported, not judged.

An attribute `#[cfg(<predicate>)]` that names `test` is read as a predicate
(`test`, `feature = "x"`, `all`, `any`, `not`): the item is left out when the
predicate holds in no build without cfg(test) (`test`, `all(test, feature =
"x")`), and kept when it holds in some (`not(test)`, `any(test, ..)`). A file
with `#![cfg(test)]` is dropped whole.

Refused, with a message and exit status 1: an lcov record for a file under
src/ that is not on disk; a cfg predicate this reader does not take; no
library line at all.

Usage: python3 -I -B lcov_library.py <lcov file> <repository root> <summary.json>
"""

import json
import os
import re
import sys

BLANK = re.compile(
    r"""\br(\#*)".*?"\1|"(?:\\.|[^"\\])*"|b?'(?:\\.|[^'\\])'|//[^\n]*|/\*.*?\*/""",
    re.S,
)
CFG_ATTR = re.compile(r"#\s*(!?)\s*\[\s*cfg\s*\(")
TOKEN = re.compile(r"\s*([A-Za-z_][A-Za-z0-9_]*|[(),=])")


class Refusal(Exception):
    pass


def blank(text):
    """The text with every comment, string and character literal blanked, line breaks kept."""
    return BLANK.sub(lambda m: re.sub(r"[^\n]", " ", m.group(0)), text)


def parse_predicate(text, i):
    """The cfg predicate that starts at text[i], as a tree, and the index after it."""
    m = TOKEN.match(text, i)
    if not m or m.group(1) in "(),=":
        raise Refusal("a cfg predicate this reader does not take near: %s" % text[i:i + 40].strip())
    name = m.group(1)
    i = m.end()
    if name in ("all", "any", "not"):
        m = TOKEN.match(text, i)
        if not m or m.group(1) != "(":
            raise Refusal("%s( expected in a cfg predicate" % name)
        i = m.end()
        args = []
        while True:
            node, i = parse_predicate(text, i)
            args.append(node)
            m = TOKEN.match(text, i)
            if m and m.group(1) == ",":
                i = m.end()
                nxt = TOKEN.match(text, i)
                if nxt and nxt.group(1) == ")":
                    continue
                continue
            if m and m.group(1) == ")":
                i = m.end()
                break
            raise Refusal("an unclosed %s( in a cfg predicate" % name)
        if name == "not" and len(args) != 1:
            raise Refusal("not() takes one predicate")
        return (name, args), i
    # An atom, or name = "value" (the value is blanked text).
    m = TOKEN.match(text, i)
    if m and m.group(1) == "=":
        i = m.end()
        while i < len(text) and text[i] in " \t\n":
            i += 1
        return ("atom", name + "=" + str(i)), i
    return ("atom", name), i


def atoms(node, found):
    if node[0] == "atom":
        found.add(node[1])
    else:
        for arg in node[1]:
            atoms(arg, found)
    return found


def evaluate(node, env):
    kind = node[0]
    if kind == "atom":
        return env[node[1]]
    values = [evaluate(arg, env) for arg in node[1]]
    if kind == "all":
        return all(values)
    if kind == "any":
        return any(values)
    return not values[0]


def test_only(node):
    """True when the predicate holds in no build without cfg(test); None when it does not name test."""
    names = atoms(node, set())
    if "test" not in names:
        return None
    others = sorted(names - {"test"})
    if len(others) > 12:
        raise Refusal("a cfg predicate with too many atoms to read")
    for bits in range(1 << len(others)):
        env = {name: bool(bits >> k & 1) for k, name in enumerate(others)}
        env["test"] = False
        if evaluate(node, env):
            return False
    return True


def test_lines(path):
    """The 1-based line numbers of the file that sit behind a cfg that needs test, or None for the whole file."""
    text = blank(open(path, encoding="utf-8").read())
    lines = set()
    for m in CFG_ATTR.finditer(text):
        try:
            tree, end = parse_predicate(text, m.end())
        except Refusal as err:
            raise Refusal("%s: %s" % (path, err))
        close = TOKEN.match(text, end)
        if not close or close.group(1) != ")":
            raise Refusal("%s: an unclosed cfg( near line %d" % (path, text.count("\n", 0, m.start()) + 1))
        if not test_only(tree):
            continue
        if m.group(1) == "!":
            return None
        i = close.end()
        depth = 0
        while i < len(text):
            ch = text[i]
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth <= 0:
                    break
            elif ch == ";" and depth == 0:
                break
            i += 1
        first = text.count("\n", 0, m.start()) + 1
        last = text.count("\n", 0, i) + 1
        lines.update(range(first, last + 1))
    return lines


def read_lcov(path):
    """file -> {line: count}, from the SF and DA records."""
    files = {}
    current = None
    for raw in open(path, encoding="utf-8"):
        raw = raw.rstrip("\n")
        if raw.startswith("SF:"):
            current = files.setdefault(raw[3:], {})
        elif raw.startswith("DA:") and current is not None:
            fields = raw[3:].split(",")
            line, count = int(fields[0]), int(fields[1])
            current[line] = max(count, current.get(line, 0))
        elif raw == "end_of_record":
            current = None
    return files


def main(argv):
    lcov, root, out = argv[1], os.path.realpath(argv[2]), argv[3]
    src = os.path.join(root, "src") + os.sep
    count = covered = excluded = 0
    files_read = 0
    dirs = {}
    for name, lines in sorted(read_lcov(lcov).items()):
        path = os.path.realpath(name)
        if not path.startswith(src):
            continue
        if not os.path.isfile(path):
            raise Refusal("%s: the lcov names a file that is not on disk" % name)
        files_read += 1
        skip = test_lines(path)
        parts = os.path.relpath(path, root).split(os.sep)
        key = "/".join(parts[:2]) if len(parts) > 2 else "src"
        tally = dirs.setdefault(key, [0, 0])
        for line, hits in lines.items():
            if skip is None or line in skip:
                excluded += 1
                continue
            count += 1
            tally[0] += 1
            if hits > 0:
                covered += 1
                tally[1] += 1
    if count == 0:
        raise Refusal("no library line under %s in %s (%d source files read)" % (src, lcov, files_read))
    percent = 100.0 * covered / count
    directories = {
        key: {"count": n, "covered": c, "percent": 100.0 * c / n}
        for key, (n, c) in sorted(dirs.items()) if n > 0
    }
    with open(out, "w", encoding="utf-8") as f:
        json.dump({"data": [{"totals": {"lines": {"count": count, "covered": covered, "percent": percent, "excluded_test_lines": excluded}},
                             "directories": directories}]}, f)
        f.write("\n")
    print("library lines: %d of %d covered (%.2f%%); %d lines of test code left out; %d source files" % (covered, count, percent, excluded, files_read))
    for key, d in directories.items():
        print("  %s: %d of %d covered (%.2f%%)" % (key, d["covered"], d["count"], d["percent"]))


if __name__ == "__main__":
    if len(sys.argv) != 4:
        print(__doc__.strip().splitlines()[-1], file=sys.stderr)
        sys.exit(2)
    try:
        main(sys.argv)
    except Refusal as err:
        print("refused: %s" % err)
        sys.exit(1)
