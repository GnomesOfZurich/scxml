#!/usr/bin/env python3
"""Check the DOT export against Graphviz itself.

The test `dot_oracle_charts` (tests/export_escaping.rs) writes, for a few
hundred hand-made and generated charts, the DOT text the export gives and
the chart as JSON. This script runs Graphviz over every DOT file and
compares what Graphviz reads and draws with what the chart holds. It is the
check behind the label rules of `write_dot` that no test of the tree can
make: what Graphviz does with a backslash, an entity, a run of spaces or an
empty label is not in the DOT text.

Run:
    SCXML_DOT_ORACLE_DIR=/tmp/scxml-dot-oracle \\
        cargo test --all-features --test export_escaping dot_oracle_charts
    python3 scripts/dot_oracle.py /tmp/scxml-dot-oracle [path to dot]

It prints one line per violation and a summary line, and exits with status 1
when a chart fails. It is not one of the repository's gates, because the
gates do not install Graphviz. Last run against Graphviz 15.1.0 (`dot -V`:
"graphviz version 15.1.0 (20260618.0150)"): no violation.

Drawn text is read from the <text> elements of `-Tsvg` (the JSON writer
changes backslashes); structure (names, clusters, styles, lhead and ltail,
arrowheads, spline points) from `-Tjson`. SVG nodes and clusters are matched
to JSON objects by Graphviz's sequence ids, edges by the two ends of their
spline. Reading text from the SVG compares code points: what a font draws
for them is outside this check.

What is checked, the documented forms of `write_dot`:
- Graphviz reads the DOT text without an error or a warning, and its SVG is
  well-formed XML;
- a drawn text shows a backslash as two backslashes, a control character as
  \\x and two upper-case hex digits, white space other than one space
  between two other characters, a character of the ignorable set and a
  noncharacter as \\u{...}, the empty text as \\(empty), and every other
  character as itself;
- a leaf state is one visible node whose drawn lines are its id in that
  form, a line `entry/ ...` and a line `exit/ ...` with the summaries of
  its actions (a send and a cancel summarised by the value arm of their
  event and send id), a line `invoke/ ...` with one `invoke(src)` per
  invocation (the value arm of its src, or nothing), and for a history
  state a last line H or H*; a compound or
  parallel state is the cluster "cluster_<name>" whose one drawn line is its
  id in that form, and no visible labelled node;
- no two states of different ids draw the same first line; a later state
  of a repeated id is the node or cluster named by its id, \\@ and its
  pre-order position, and a name a transition or the initial gives ends
  at the first;
- a transition with one target is one edge; its one drawn line is the event,
  " [guard]", " ⏱delay" and " ⚡quorum" in that form, and it draws no text
  when it has none of them;
- a transition with several targets is a visible point "<name>\\f<place>"
  that draws no text, one edge from the source to it with the label, and
  one edge without text from it to each target;
- an end of an edge at a compound or parallel state is clipped to its
  cluster (lhead or ltail naming an existing cluster) or is a visible node;
  the two ends of every drawn spline differ; an internal transition, and
  only it, has the arrowhead onormal on every edge it draws, and a
  transition with a delay, and only it, is dashed;
- a compound state whose default entry names states drawn inside it has a
  visible point "<name>\\i" with one edge to each of them;
- no visible node draws text that is no state's id, except a name that only
  a transition or the initial mentions, which draws that name in the form
  above; no anchor, fork or point draws text;
- the start node has one edge to each id the chart enters first, and there
  is no edge that no transition and no default entry has.

A drawing under the folder's folded/ is drawn with the compound and
parallel states of the id its .fold file holds folded, and is checked
against the chart of the same name in the folder: such a state is a
node that draws the lines of a leaf state and has no cluster; no state
inside it is drawn; an edge to or from a state inside it ends at its
node; a transition both of whose ends lie in it draws no edge, but for
the folded state's own transition to itself; and an edge to or from it
is drawn once.
"""
import json
import os
import subprocess
import sys
import xml.etree.ElementTree as ET

SVG = "{http://www.w3.org/2000/svg}"

# Default_Ignorable_Code_Point and Bidi_Control at Unicode 18.0.0, merged.
IGNORABLE = [
    (0xAD, 0xAD), (0x34F, 0x34F), (0x61C, 0x61C), (0x115F, 0x1160),
    (0x17B4, 0x17B5), (0x180B, 0x180F), (0x200B, 0x200F), (0x202A, 0x202E),
    (0x2060, 0x206F), (0x3164, 0x3164), (0xFE00, 0xFE0F), (0xFEFF, 0xFEFF),
    (0xFFA0, 0xFFA0), (0xFFF0, 0xFFF8), (0x1BCA0, 0x1BCA3), (0x1D173, 0x1D17A),
    (0xE0000, 0xE0FFF),
]
# White_Space at Unicode 18.0.0, without the control characters.
WHITE_SPACE = [0x20, 0xA0, 0x1680, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000] + list(range(0x2000, 0x200B))
EDGE_JOINERS = "[]⏱⚡"
SUMMARY_JOINERS = "(),"


def is_control(c):
    return ord(c) < 0x20 or 0x7F <= ord(c) <= 0x9F


def is_space(c):
    return ord(c) in WHITE_SPACE or c in "\t\n\x0b\x0c\r\x85"


def is_ignorable(c):
    return any(a <= ord(c) <= b for a, b in IGNORABLE)


def is_noncharacter(c):
    return 0xFDD0 <= ord(c) <= 0xFDEF or ord(c) & 0xFFFE == 0xFFFE


def display(text, reserved=""):
    """The form a label shows a text in."""
    if text == "":
        return "\\(empty)"
    out = []
    for i, c in enumerate(text):
        inner_space = (
            c == " " and 0 < i < len(text) - 1
            and not is_space(text[i - 1]) and not is_space(text[i + 1])
        )
        if c == "\\":
            out.append("\\\\")
        elif is_control(c):
            out.append("\\x%02X" % ord(c))
        elif c in reserved or is_ignorable(c) or is_noncharacter(c) or (is_space(c) and not inner_space):
            out.append("\\u{%X}" % ord(c))
        else:
            out.append(c)
    return "".join(out)


def name(text):
    """A node name as Graphviz reads it."""
    out = []
    for i, c in enumerate(text):
        if c == "%" and i == 0:
            out.append("\\%")
        elif c == "\\":
            out.append("\\\\")
        elif is_control(c):
            out.append("\\x%02X" % ord(c))
        elif is_noncharacter(c):
            out.append("\\u{%X}" % ord(c))
        else:
            out.append(c)
    return "".join(out)


def kind_of(state):
    k = state.get("kind")
    return next(iter(k)) if isinstance(k, dict) else k


def chart_entries(chart):
    """The ids the chart enters first, as the DOT exporter draws them: its
    initial list, or its first top-level state's id when the list is empty
    (or absent); none for a chart with neither."""
    declared = chart.get("initial") or []
    if declared:
        return list(declared)
    return [s["id"] for s in chart.get("states", [])[:1]]


def start_node(chart):
    """The name of the start node: __start, with underscores appended while
    a state id, a target or the initial has that name."""
    taken = set(chart_entries(chart))
    todo = list(chart["states"])
    while todo:
        s = todo.pop()
        taken.add(s["id"])
        for t in s.get("transitions", []):
            taken.update(t.get("targets", []))
        todo.extend(s.get("children", []))
    start = "__start"
    while start in taken:
        start += "_"
    return start


def edge_label(t, reserved=EDGE_JOINERS):
    parts = []
    if t.get("event") is not None:
        parts.append(display(t["event"], reserved))
    if t.get("guard") is not None:
        parts.append("[" + display(t["guard"], reserved) + "]")
    if t.get("delay") is not None:
        parts.append("⏱" + display(t["delay"], reserved))
    if t.get("quorum") is not None:
        parts.append("⚡" + str(t["quorum"]))
    return " ".join(parts) if parts else None


LINE_JOINERS = EDGE_JOINERS + "/"


def targetless_lines(state):
    """The line of each transition of the state without a target: its edge
    text with / reserved, then "/ " and the summaries of its actions, or "/"
    for one with neither."""
    lines = []
    for t in state.get("transitions", []):
        if t.get("targets"):
            continue
        text = edge_label(t, LINE_JOINERS) or ""
        actions = t.get("actions", [])
        if actions:
            lines.append((text + " " if text else "") + "/ " + ", ".join(summary(a) for a in actions))
        else:
            lines.append(text or "/")
    return lines


def value_arm(pair):
    """The value arm of an attribute pair ({"value": ..} or {"expr": ..}),
    or None for the expression arm or no pair."""
    return pair.get("value") if isinstance(pair, dict) else None


def summary(action):
    k = action["kind"]
    kind = k["type"]
    if kind == "custom":
        return display(k["name"], SUMMARY_JOINERS)
    if kind == "if":
        return "if(...)"
    if kind == "send":
        message = k.get("message") or {}
        argument = value_arm((message.get("event") or {}).get("event"))
    else:
        argument = {
            "raise": k.get("event"), "assign": k.get("location"), "log": k.get("label"),
            "cancel": value_arm(k.get("sendid")), "foreach": k.get("array"), "script": None,
        }[kind]
    return "%s(%s)" % (kind, "" if argument is None else display(argument, SUMMARY_JOINERS))


def invoke_summary(invoke):
    source = invoke.get("source") or {}
    argument = value_arm(source.get("src"))
    return "invoke(%s)" % ("" if argument is None else display(argument, SUMMARY_JOINERS))


def leaf_lines(state):
    lines = [display(state["id"])]
    for prefix, actions in (("entry/ ", state.get("on_entry", [])), ("exit/ ", state.get("on_exit", []))):
        if actions:
            lines.append(prefix + ", ".join(summary(a) for a in actions))
    invokes = state.get("invokes", [])
    if invokes:
        lines.append("invoke/ " + ", ".join(invoke_summary(i) for i in invokes))
    lines.extend(targetless_lines(state))
    k = state.get("kind")
    if isinstance(k, dict) and "history" in k:
        lines.append("H*" if k["history"] == "deep" else "H")
    return lines


def placed_states(chart):
    """Every state the export draws or folds, in document order: the states
    of the top level and, below a compound or parallel state, its children.
    Each comes with its depth, the position of the state that holds it and
    its own pre-order position, which counts every state of the chart (the
    children of other states, left out here, too). The walk keeps its own
    stack, so a deep chart does not reach Python's recursion limit."""
    out = []
    position = 0
    todo = [(s, 0, None, True) for s in reversed(chart["states"])]
    while todo:
        s, d, p, shown = todo.pop()
        at = position
        position += 1
        if shown:
            out.append((s, d, p, at))
        inner = shown and kind_of(s) in ("compound", "parallel")
        todo.extend((c, d + 1, at, inner) for c in reversed(s.get("children", [])))
    return out


def check(base, dot, fold=None):
    v = []
    chart = json.load(open(base + ".json", encoding="utf-8"))
    dot_path = base + ".dot"
    run_j = subprocess.run([dot, "-Tjson", dot_path], capture_output=True)
    run_s = subprocess.run([dot, "-Tsvg", dot_path], capture_output=True)
    if run_j.returncode != 0 or run_s.returncode != 0:
        return ["graphviz failed: " + (run_j.stderr or run_s.stderr).decode("utf-8", "replace").strip()]
    warn = "\n".join(
        l for l in run_j.stderr.decode("utf-8", "replace").splitlines()
        if l.strip() and "no value for width of non-ASCII character" not in l
    ).strip()
    if warn:
        v.append("graphviz warning: " + warn.replace("\n", " | "))
    g = json.loads(run_j.stdout.decode("utf-8", "replace"))
    try:
        svg = ET.fromstring(run_s.stdout)
    except ET.ParseError as exc:
        return v + ["the SVG is not well-formed XML: %s" % exc]

    svg_nodes, svg_clusters, svg_edges = {}, {}, []
    for el in svg.iter(SVG + "g"):
        cls, gid = el.get("class"), el.get("id") or ""
        texts = [t.text or "" for t in el.findall(SVG + "text")]
        if cls == "node":
            svg_nodes[int(gid[4:])] = texts
        elif cls == "cluster":
            svg_clusters[int(gid[5:])] = texts
        elif cls == "edge":
            path = el.find(SVG + "path")
            d = path.get("d") if path is not None else ""
            coords = d[1:].replace("C", " ").split()
            x, y = coords[0].split(",")
            lx, ly = coords[-1].split(",")
            svg_edges.append((float(x), -float(y), float(lx), -float(ly), texts))

    objects = g.get("objects", [])
    nsub = g.get("_subgraph_cnt", 0)
    clusters = {o["name"]: i for i, o in enumerate(objects[:nsub])}
    nodes = {o["_gvid"]: o for o in objects[nsub:]}
    by_name = {o["name"]: o for o in nodes.values()}

    def visible(o):
        return "invis" not in (o.get("style") or "")

    def node_texts(o):
        return svg_nodes.get(o["_gvid"] - nsub + 1, [])

    def cluster_texts(cname):
        i = clusters.get(cname)
        return svg_clusters.get(i + 1, []) if i is not None else []

    def edge_texts(e):
        pts = [p for p in e.get("pos", "").split() if not p.startswith(("e,", "s,"))]
        if not pts:
            return None
        x, y = (float(c) for c in pts[0].split(","))
        lx, ly = (float(c) for c in pts[-1].split(","))
        best = None
        for sx, sy, ex, ey, texts in svg_edges:
            dist = abs(sx - x) + abs(sy - y) + abs(ex - lx) + abs(ey - ly)
            if dist < 0.6 and (best is None or dist < best[0]):
                best = (dist, texts)
        return best[1] if best else None

    # The states as the export lays them out: each placed state is drawn as
    # itself, or, inside a folded state, as the outermost folded state.
    placed = placed_states(chart)
    state_at = {at: s for s, _, _, at in placed}
    parent = {at: p for _, _, p, at in placed}
    first = {}
    for s, _, _, at in placed:
        first.setdefault(s["id"], at)
    node = {}
    folded = set()
    for s, _, p, at in placed:
        root = node.get(p) if p is not None else None
        if root is not None and root in folded:
            node[at] = root
        else:
            node[at] = at
            if fold is not None and s["id"] == fold and kind_of(s) in ("compound", "parallel"):
                folded.add(at)
    drawn = [(s, d, p, at) for s, d, p, at in placed if node[at] == at]
    composite = {at for s, _, _, at in drawn if kind_of(s) in ("compound", "parallel") and at not in folded}

    def nm(at):
        """The node name of the drawn state at `at`: its id for the first
        state with it, and the id, \\@ and the position for a later one."""
        sid = state_at[at]["id"]
        return name(sid) if first[sid] == at else name(sid) + "\\@%d" % at

    def resolve(x):
        """("state", position) of the node a name stands for, or ("name",
        x) for a name that no drawn state has."""
        at = first.get(x)
        return ("name", x) if at is None else ("state", node[at])

    def endpoint(end):
        kind, x = end
        if kind == "name":
            return name(x)
        return nm(x) + "\\@" if x in composite else nm(x)

    def inside(at, c):
        """Whether the state at `at` lies strictly inside the one at `c`,
        by a walk up the parents (the export answers it otherwise)."""
        cur = parent.get(at)
        while cur is not None:
            if cur == c:
                return True
            cur = parent.get(cur)
        return False

    def is_folded(end):
        return end[0] == "state" and end[1] in folded

    first_lines = {}
    for s, _, _, at in drawn:
        sid = s["id"]
        if at in composite:
            cname = "cluster_" + nm(at)
            if cname not in clusters:
                v.append("no cluster for %r at %d" % (sid, at))
                continue
            t = cluster_texts(cname)
            want = [display(sid)] + targetless_lines(s)
            if t != want:
                v.append("cluster of %r draws %r, expected %r" % (sid, t, want))
            else:
                first_lines.setdefault(t[0], set()).add(sid)
            o = by_name.get(nm(at))
            if o is not None and visible(o) and node_texts(o):
                v.append("compound %r is also a labelled node" % sid)
        else:
            o = by_name.get(nm(at))
            if o is None:
                v.append("no node for %r at %d" % (sid, at))
                continue
            if not visible(o):
                v.append("node of %r is invisible" % sid)
            if at in folded and "cluster_" + nm(at) in clusters:
                v.append("the folded %r has a cluster" % sid)
            t = node_texts(o)
            if t != leaf_lines(s):
                v.append("node of %r draws %r, expected %r" % (sid, t, leaf_lines(s)))
            else:
                first_lines.setdefault(t[0], set()).add(sid)
    for line, ids in first_lines.items():
        if len(ids) > 1:
            v.append("ids %r draw the same label %r" % (sorted(ids), line))

    # Default entries.
    for s, _, _, at in drawn:
        if kind_of(s) != "compound" or at not in composite:
            continue
        declared = list(s.get("initial") or [])
        if not declared:
            kids = [c for c in s.get("children", []) if kind_of(c) != "history"]
            declared = [kids[0]["id"]] if kids else []
        marker = nm(at) + "\\i"
        ends = []
        for e in declared:
            end = resolve(e)
            if end[0] != "state" or end[1] == at or not inside(end[1], at):
                continue
            if is_folded(end) and end in ends:
                continue
            ends.append(end)
        if ends:
            m = by_name.get(marker)
            if m is None or not visible(m):
                v.append("no default-entry point for %r" % s["id"])
            else:
                for end in set(ends):
                    want_h = endpoint(end)
                    edges = [
                        e for e in g.get("edges", [])
                        if nodes[e["tail"]]["name"] == marker and nodes[e["head"]]["name"] == want_h
                    ]
                    if len(edges) != ends.count(end):
                        v.append("%d default-entry edges of %r to %r" % (len(edges), s["id"], want_h))
        elif marker in by_name:
            v.append("a default-entry point for %r, whose default state is not drawn inside it" % s["id"])

    # Edges.
    drawn_edges = [(nodes[e["tail"]], nodes[e["head"]], e) for e in g.get("edges", [])]

    def take(want_t, want_h, what):
        cands = [d for d in drawn_edges if d[0]["name"] == want_t and d[1]["name"] == want_h]
        if not cands:
            v.append("no edge %s" % what)
            return None
        drawn_edges.remove(cands[0])
        return cands[0]

    def check_edge(found, t, label, clips, what):
        tail, head, e = found
        got = edge_texts(e)
        if got is None:
            v.append("edge %s: its drawing was not found" % what)
        elif got != ([] if label is None else [label]):
            v.append("edge %s draws %r, expected %r" % (what, got, label))
        internal = t.get("transition_type") == "internal"
        if internal != (e.get("arrowhead") == "onormal"):
            v.append("edge %s: internal=%s, arrowhead %r" % (what, internal, e.get("arrowhead")))
        dashed = "dashed" in (e.get("style") or "")
        if dashed != (t.get("delay") is not None):
            v.append("edge %s: delay=%s, style %r" % (what, t.get("delay") is not None, e.get("style")))
        for end, o, attr, at, must_clip in clips:
            clip = e.get(attr)
            if at is None or at not in composite:
                if clip:
                    v.append("edge %s: %s %r at an end that is no cluster" % (what, attr, clip))
                continue
            if clip:
                if clip != "cluster_" + nm(at) or clip not in clusters:
                    v.append("edge %s: %s %r names no cluster of %r" % (what, attr, clip, nm(at)))
            elif must_clip:
                v.append("edge %s: the %s is not clipped to the cluster of %r" % (what, end, nm(at)))
            elif not visible(o):
                v.append("edge %s: the %s ends at the invisible anchor of %r" % (what, end, nm(at)))
        pos = e.get("pos", "").split()
        pts = [p for p in pos if not p.startswith(("e,", "s,"))]
        starts = [p[2:] for p in pos if p.startswith("s,")]
        ends = [p[2:] for p in pos if p.startswith("e,")]
        first_point = starts[0] if starts else (pts[0] if pts else None)
        last_point = ends[0] if ends else (pts[-1] if pts else None)
        if first_point is not None and first_point == last_point:
            v.append("edge %s has one point for both ends" % what)

    def state_of(end):
        return end[1] if end[0] == "state" else None

    members = {}
    for m, _, _, mat in placed:
        members.setdefault(node[mat], []).append((m, mat))
    forks = set()
    once = set()
    mentioned = [resolve(x) for x in chart_entries(chart)]
    for s, _, _, at in drawn:
        for member, member_at in members.get(at, []):
            for index, t in enumerate(member.get("transitions", [])):
                ends = []
                for tgt in t.get("targets", []):
                    end = resolve(tgt)
                    if at in folded and end == ("state", at):
                        if not (member_at == at and first.get(tgt) == at):
                            continue
                    if (at in folded or is_folded(end)) and end in ends:
                        continue
                    ends.append(end)
                mentioned.extend(ends)
                source = ("state", at)
                if len(ends) > 1:
                    fork = nm(member_at) + "\\f%d" % index
                    forks.add(fork)
                    f = by_name.get(fork)
                    if f is None or not visible(f):
                        v.append("no fork %r for transition %d of %r" % (fork, index, member["id"]))
                        continue
                    what = "%r -> its fork %d" % (member["id"], index)
                    found = take(endpoint(source), fork, what)
                    if found:
                        # The fork stands outside the cluster of its source.
                        check_edge(found, t, edge_label(t), [("tail", found[0], "ltail", at, True), ("head", found[1], "lhead", None, False)], what)
                    for end in ends:
                        what = "fork %d of %r -> %r" % (index, member["id"], endpoint(end))
                        key = (fork, endpoint(end))
                        if is_folded(end) and key in once:
                            continue
                        once.add(key)
                        found = take(fork, endpoint(end), what)
                        if found:
                            # A fork is inside every cluster its source is inside.
                            target = state_of(end)
                            fork_inside = target is not None and target != at and inside(at, target)
                            check_edge(found, t, None, [("tail", found[0], "ltail", None, False), ("head", found[1], "lhead", target, not fork_inside)], what)
                else:
                    for end in ends:
                        what = "%r -> %r" % (member["id"], endpoint(end))
                        key = (endpoint(source), endpoint(end), edge_label(t), t.get("transition_type"), t.get("delay") is not None)
                        if (at in folded or is_folded(end)) and key in once:
                            continue
                        once.add(key)
                        found = take(endpoint(source), endpoint(end), what)
                        if found:
                            check_edge(found, t, edge_label(t), [("tail", found[0], "ltail", at, False), ("head", found[1], "lhead", state_of(end), False)], what)
    start = [d for d in drawn_edges if d[0]["name"] == start_node(chart)]
    markers = [d for d in drawn_edges if d[0]["name"].endswith("\\i")]
    extra = [d for d in drawn_edges if d not in start and d not in markers]
    entries = []
    for x in chart_entries(chart):
        end = resolve(x)
        if not (is_folded(end) and end in entries):
            entries.append(end)
    if sorted(d[1]["name"] for d in start) != sorted(endpoint(x) for x in entries):
        v.append("the start node has edges to %r, expected one to each of %r"
                 % ([d[1]["name"] for d in start], [endpoint(x) for x in entries]))
    for tail, head, _ in extra:
        v.append("an edge %r -> %r that no transition has" % (tail["name"], head["name"]))

    names_only = {x for kind, x in mentioned if kind == "name"}
    expected_labelled = {nm(at) for _, _, _, at in drawn if at not in composite} | {name(x) for x in names_only}
    silent = {nm(c) + "\\@" for c in composite} | {nm(c) + "\\i" for c in composite} | forks
    for o in nodes.values():
        n = o["name"]
        t = node_texts(o)
        if visible(o) and any(x.strip() for x in t) and n not in expected_labelled:
            v.append("node %r that is no state draws %r" % (n, t))
        if n in silent and any(x for x in t):
            v.append("node %r draws %r" % (n, t))
    for x in names_only:
        o = by_name.get(name(x))
        if o is None or node_texts(o) != [display(x)]:
            v.append("the name %r draws %r, expected %r" % (x, node_texts(o) if o else None, [display(x)]))
    return v


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    folder = sys.argv[1]
    dot = sys.argv[2] if len(sys.argv) > 2 else "dot"
    runs = [(folder, stem, None) for stem in sorted(f[:-4] for f in os.listdir(folder) if f.endswith(".dot"))]
    # The folded drawings: each with the id it folds beside it.
    folded_dir = os.path.join(folder, "folded")
    if os.path.isdir(folded_dir):
        for stem in sorted(f[:-4] for f in os.listdir(folded_dir) if f.endswith(".dot")):
            fold = open(os.path.join(folded_dir, stem + ".fold"), encoding="utf-8", newline="").read()
            runs.append((folded_dir, stem, fold))
    bad = 0
    for where, stem, fold in runs:
        try:
            violations = check(os.path.join(where, stem), dot, fold)
        except Exception as exc:  # report, do not stop
            violations = ["oracle error: %r" % exc]
        label = stem if fold is None else "folded/" + stem
        for x in violations:
            print("%s: %s" % (label, x))
        if violations:
            bad += 1
    print("SUMMARY charts=%d failing=%d" % (len(runs), bad))
    sys.exit(1 if bad else 0)


main()
