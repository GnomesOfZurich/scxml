import ScxmlOracle.Read
import ScxmlCore.Closure
import ScxmlCore.Legal
import ScxmlCore.Compose
import ScxmlCore.Exact
import ScxmlCore.Equivalent
import ScxmlCore.Refusal

/-!
# The oracle

`scxml-oracle [--bound N] CHART SCRIPT` reads the chart in the IR's JSON
envelope from the file `CHART` and the event script from the file `SCRIPT`,
runs the model, and writes to standard output one JSON object:

```
{"unreachable": [<state ids, in document order>],
 "out_of_fuel": <bool>,
 "separated": <bool>,
 "entries_separated": <bool>,
 "steps": [<one object per step of the script>]}
```

`unreachable` is `Chart.unreachable`, the states the validator's
reachability closure leaves out; `out_of_fuel` is `Chart.fuelShort`, whether
the fuel of the effective targets or of the test for final states may run
short on the chart; `separated` is `Chart.historySeparated`, the condition
under which `Chart.reaches_legal` holds; `entries_separated` is
`Chart.entrySeparated`, the part of it that is about entries by default,
which `Chart.accepts_iff_rowsApart` asks. Each step is

```
{"configuration": [<state ids, sorted>],
 "history": {<history state id>: [<state ids, in document order>]},
 "microsteps": <microsteps of the macrostep>,
 "halted": <bool>, "livelock": <bool>, "out_of_fuel": <bool>,
 "accepted": <bool>}
```

where `out_of_fuel` says that an entry or the macrostep of the step ran out
of the fuel the model passes it, so that the step is not the algorithm's
answer. A caller compares nothing of a run that reports it. `accepted` says
that the crate takes every microstep of the step: the start's first entry is
legal, and each microstep is one `Chart.Accepts`. The crate refuses a step
that is not accepted.

The first step is `Chart.start`, the chart's first entry and its macrostep,
which counts no microstep for the entry. A step with an event is
`Chart.step` from the pair the step before ended in; a step without one is
the macrostep alone from that pair. The run stops after a step that hits the
bound on microsteps (`--bound`, 1000 by default) or runs out of fuel, so the
list of steps may be shorter than the script.

`scxml-oracle --compose ID COMPOSED (NAME CHART)...` runs nothing. It reads
the charts of the parts and the chart the crate's `compose` made of them,
composes the parts with the model's `Chart.composeNamed`, and writes

```
{"difference": <null, or the first place where the two charts differ>,
 "separated": <bool>, "parts_separated": <bool>}
```

with whether the composed chart, and every part, is
`Chart.historySeparated`.

`scxml-oracle --graph BOUND CHART` runs nothing either. It writes
`Chart.legalGraph BOUND` of the chart, every state and transition by its
position, and what `Chart.graph BOUND`, the search that also takes the moves
the crate refuses, says of it:

```
{"separated": <bool>, "separated_by_exits": <bool>, "proved_accepted": <bool>,
 "refuses_none": <bool>,
 "ever_active": [<states>], "complete": <bool>,
 "nodes": [{"active": [<states>], "history": [[<history state>, [<states>]]],
            "halted": <bool>}],
 "edges": [[<node left>, <node reached>, <transition>]]}
```

`ever_active` is `Chart.everActive`, the states of the nodes.
`proved_accepted` says that `Chart.graph` is complete, holds legal nodes only
and has no move by a row with a target below another one, which is what
`Chart.accepts_of_graph` asks; `refuses_none` that the two graphs are the
same.

`scxml-oracle --flatten CHART LISTS [REBUILT]` runs nothing. It compares the
lists the crate's `flatten` gave of the chart, in the file `LISTS`, with
`Chart.flatten`, and the chart in the file `REBUILT`, which the caller made
from the lists, with `Flat.read` of them:

```
{"difference": <null, or the first place where the lists differ>,
 "lossless": <bool>,
 "rebuilt_difference": <null, or the first place where the two charts differ>}
```

`lossless` is `Chart.Lossless`, under which `Chart.flatten_runs` says that the
chart read back runs as the chart does.

`scxml-oracle --equivalent CHART OTHER` runs nothing. It answers whether the
two charts are `Chart.equivalent`, whether they are `Chart.alike`, that is,
equivalent but for the order of the lists that name states, whether both
are `Chart.HistorySeparated`, and whether the entries by default of both are
`Chart.EntrySeparated`, under which `Chart.alike_steps` says that charts that
are alike take and refuse the same steps:

```
{"equivalent": <bool>, "alike": <bool>, "separated": <bool>,
 "entries_separated": <bool>}
```

`scxml-oracle --runs BOUND CHART...` runs nothing. For each chart it answers
null when the chart fails `Chart.wf`, else what the search
`Chart.runGraph BOUND` finds:

```
{"separated": <bool>, "entries_separated": <bool>, "complete": <bool>,
 "pairs": <number>,
 "refused": <null, or [{"event": <null or name>, "guards": [<names>]}, ...]>}
```

`refused` gives the microsteps, each by an event and the guards that hold,
that lead from the first entry to the first one found that the crate does not
accept, that one included, and is empty when the crate refuses the first
entry. When `complete` holds, the entries by default are separated and
`refused` is null, `Chart.accepts_of_complete` says that the crate refuses no
microstep of any run.

Exit status: 0 when the run was written; 1 when an argument or a file cannot
be read; 2 when the chart holds what the model leaves out or the script is
malformed; 3 when the chart fails `Chart.wf`.
-/

namespace ScxmlOracle

open Lean ScxmlCore

/-- The ids of `l`, sorted. -/
def sortedIds (c : Chart) (l : List Nat) : List String :=
  (c.ids l).mergeSort (fun a b => !decide (b < a))

/-- Whether the crate accepts each of the microsteps `trace` from `p`. -/
def acceptedThrough (c : Chart) (p : Pair) : List Micro → Bool
  | [] => true
  | m :: rest => c.accepts p m.transitions && acceptedThrough c (c.taken p m.transitions) rest

/-- The answer for one step: whether the crate accepts it, and the run it
ends in. -/
structure Answer where
  accepted : Bool
  run : Run

/-- The answer for the microsteps the run `r` took from `p`. -/
def answerOf (c : Chart) (p : Pair) (r : Run) : Answer :=
  { accepted := c.legal p.config && acceptedThrough c p r.trace, run := r }

def stepJson (c : Chart) (a : Answer) : Json :=
  let r := a.run
  Json.mkObj [
    ("configuration", Json.arr ((sortedIds c r.config).map Json.str).toArray),
    ("history", Json.mkObj (r.history.map fun (h, held) =>
      ((c.st h).id, Json.arr ((c.ids held).map Json.str).toArray))),
    ("microsteps", toJson r.microsteps),
    ("halted", Json.bool r.halted),
    ("livelock", Json.bool r.livelock),
    ("out_of_fuel", Json.bool r.outOfFuel),
    ("accepted", Json.bool a.accepted)]

/-- The answers for `steps`, each run from the pair the one before ended in,
up to and including a step that hits the bound or runs out of fuel. -/
def runAll (c : Chart) (bound : Nat) : List Step → List Answer
  | [] => []
  | first :: rest =>
    let r := c.start first.guards bound
    answerOf c c.firstEntry.pair r :: go r rest
where
  go (prev : Run) : List Step → List Answer
    | [] => []
    | s :: rest =>
      if prev.livelock || prev.outOfFuel then []
      else
        let r := match s.event with
          | some e => c.step s.guards bound prev.pair e
          | none =>
            if c.halted prev.pair.config then { Run.ofPair prev.pair with running := false }
            else c.macrostep s.guards bound (Run.ofPair prev.pair)
        answerOf c prev.pair r :: go r rest

def usage : String :=
  "usage: scxml-oracle [--bound N] CHART SCRIPT\n" ++
  "       scxml-oracle --compose ID COMPOSED (NAME CHART)...\n" ++
  "       scxml-oracle --graph BOUND CHART\n" ++
  "       scxml-oracle --runs BOUND CHART...\n" ++
  "       scxml-oracle --flatten CHART LISTS [REBUILT]\n" ++
  "       scxml-oracle --equivalent CHART OTHER"

def parseArgs : List String → Option (Nat × String × String)
  | ["--bound", n, chart, script] => n.toNat?.map (·, chart, script)
  | [chart, script] => some (1000, chart, script)
  | _ => none

/-- The first place where the two charts differ. -/
def difference (a b : Chart) : Option String :=
  if a.initial ≠ b.initial then some s!"initial: {a.initial} and {b.initial}"
  else if a.size ≠ b.size then some s!"{a.size} and {b.size} states"
  else if a.tsize ≠ b.tsize then some s!"{a.tsize} and {b.tsize} transitions"
  else
    ((List.range a.size).findSome? fun s =>
      if a.st s = b.st s then none else some s!"state {s}: {repr (a.st s)} and {repr (b.st s)}") <|>
    ((List.range a.tsize).findSome? fun t =>
      if a.tr t = b.tr t then none
      else some s!"transition {t}: {repr (a.tr t)} and {repr (b.tr t)}")

/-- Whether some row holds a pair of targets that only a `Chart.exitPair`
admits. -/
def separatedByExits (c : Chart) : Bool :=
  c.transitions.any fun t =>
    !allPairs (fun a b => c.separatedPair (c.leaves t a) (c.leaves t b) a b) t.targets

/-- The chart in the file `path`, or the exit status. -/
def readChart (path : String) : ExceptT UInt32 IO Chart := do
  let text ← try IO.FS.readFile path catch e =>
    IO.eprintln s!"cannot read {path}: {e}"; throw 1
  match chart text with
  | .error m => IO.eprintln s!"{path}: {m}"; throw 2
  | .ok c =>
    unless c.wf do IO.eprintln s!"{path}: the chart fails Chart.wf"; throw 3
    return c

def readParts : List String → ExceptT UInt32 IO (List (String × Chart))
  | [] => return []
  | name :: path :: rest => return (name, ← readChart path) :: (← readParts rest)
  | [_] => do IO.eprintln usage; throw 1

def compareComposed (id composed : String) (parts : List String) : ExceptT UInt32 IO Unit := do
  let theirs ← readChart composed
  let parts ← readParts parts
  let ours := Chart.composeNamed id parts
  IO.println (Json.mkObj [
    ("difference", ((difference ours theirs).map Json.str).getD Json.null),
    ("separated", Json.bool theirs.historySeparated),
    ("parts_separated", Json.bool (parts.all (·.2.historySeparated)))]).compress

def writeGraph (bound : Nat) (path : String) : ExceptT UInt32 IO Unit := do
  let c ← readChart path
  let g := c.legalGraph bound
  let all := c.graph bound
  IO.println (Json.mkObj [
    ("separated", Json.bool c.historySeparated),
    ("separated_by_exits", Json.bool (c.historySeparated && separatedByExits c)),
    ("proved_accepted", Json.bool (all.complete && all.nodes.all fun p => c.legal p.config &&
      (c.moves p).all fun m => !c.nests m.2.history (c.tr m.1).targets)),
    ("refuses_none", Json.bool (decide (all = g))),
    ("ever_active", toJson (c.everActive bound)),
    ("complete", Json.bool g.complete),
    ("nodes", Json.arr (g.nodes.map fun p => Json.mkObj [
      ("active", toJson p.config),
      ("history", toJson p.history),
      ("halted", Json.bool (c.halted p.config))]).toArray),
    ("edges", toJson (g.edges.map fun e => [e.source, e.target, e.transition]))]).compress

/-- The choices that lead from the first node of `g` to the node `i`, by the
edge that found each node on the way. An edge to a new node leaves a node
found before it, so the walk back ends. -/
def choicesTo (c : Chart) (g : Graph) : Nat → Nat → List (Guards × Option String)
  | 0, _ | _, 0 => []
  | fuel + 1, i =>
    match g.edges.find? (·.target == i) with
    | none => []
    | some e => choicesTo c g fuel e.source ++ (c.choices[e.transition]?).toList

/-- What `Chart.runGraph bound` answers for the chart in the file `path`. -/
def runsOf (bound : Nat) (path : String) : ExceptT UInt32 IO Json := do
  let text ← try IO.FS.readFile path catch e =>
    IO.eprintln s!"cannot read {path}: {e}"; throw 1
  let c ← match chart text with
    | .error m => IO.eprintln s!"{path}: {m}"; throw 2
    | .ok c => pure c
  unless c.wf do return Json.null
  let g := c.runGraph bound
  let step (x : Guards × Option String) := Json.mkObj [
    ("event", (x.2.map Json.str).getD Json.null), ("guards", toJson x.1)]
  -- The first microstep the crate refuses, by the edge that takes it. The edges
  -- stand in the order the search found them, so the crate accepts those that
  -- lead to it.
  let accepted (e : Edge) : Bool := ((do
    let p ← g.nodes[e.source]?
    let (guards, ev) ← c.choices[e.transition]?
    return c.accepts p (c.select guards p.config p.history ev)) : Option Bool).getD true
  let refused : Json :=
    if !c.legal c.firstEntry.config then Json.arr #[]
    else match g.edges.find? fun e => !accepted e with
      | none => Json.null
      | some e => Json.arr ((choicesTo c g g.nodes.length e.source ++
          (c.choices[e.transition]?).toList).map step).toArray
  return Json.mkObj [
    ("separated", Json.bool c.historySeparated),
    ("entries_separated", Json.bool c.entrySeparated),
    ("complete", Json.bool g.complete),
    ("pairs", toJson g.nodes.length),
    ("refused", refused)]

/-- The first row at which two lists differ. -/
def rowDifference {α : Type} [DecidableEq α] [Repr α] (what : String) (a b : List α) :
    Option String :=
  if a.length ≠ b.length then some s!"{a.length} and {b.length} rows of {what}s"
  else (a.zip b).findSome? fun (x, y) =>
    if x = y then none else some s!"{what}: {repr x} and {repr y}"

def compareFlat (path lists : String) (rebuilt : Option String) : ExceptT UInt32 IO Unit := do
  let c ← readChart path
  let text ← try IO.FS.readFile lists catch e =>
    IO.eprintln s!"cannot read {lists}: {e}"; throw 1
  let theirs ← match flat text with
    | .ok f => pure f
    | .error m => IO.eprintln s!"{lists}: {m}"; throw 2
  let ours := c.flatten
  let rebuilt ← match rebuilt with
    | some path => do pure (difference ours.read (← readChart path))
    | none => pure none
  let json (d : Option String) : Json := (d.map Json.str).getD Json.null
  IO.println (Json.mkObj [
    ("difference", json (rowDifference "state" ours.states theirs.states <|>
      rowDifference "transition" ours.transitions theirs.transitions)),
    ("lossless", Json.bool c.lossless),
    ("rebuilt_difference", json rebuilt)]).compress

def compareEquivalent (path other : String) : ExceptT UInt32 IO Unit := do
  let c ← readChart path
  let d ← readChart other
  IO.println (Json.mkObj [
    ("equivalent", Json.bool (c.equivalent d)),
    ("alike", Json.bool (c.alike d)),
    ("separated", Json.bool (c.historySeparated && d.historySeparated)),
    ("entries_separated", Json.bool (c.entrySeparated && d.entrySeparated))]).compress

def main (args : List String) : IO UInt32 := do
  if let ["--equivalent", path, other] := args then
    return match ← (compareEquivalent path other).run with
      | .ok () => 0
      | .error status => status
  if let "--flatten" :: path :: lists :: rebuilt := args then
    if rebuilt.length > 1 then IO.eprintln usage; return 1
    return match ← (compareFlat path lists rebuilt.head?).run with
      | .ok () => 0
      | .error status => status
  if let "--compose" :: id :: composed :: parts := args then
    return match ← (compareComposed id composed parts).run with
      | .ok () => 0
      | .error status => status
  if let "--runs" :: bound :: paths := args then
    let some bound := bound.toNat? | IO.eprintln usage; return 1
    match ← (paths.mapM (runsOf bound)).run with
      | .ok answers => IO.println (Json.arr answers.toArray).compress; return 0
      | .error status => return status
  if let ["--graph", bound, path] := args then
    let some bound := bound.toNat? | IO.eprintln usage; return 1
    return match ← (writeGraph bound path).run with
      | .ok () => 0
      | .error status => status
  let some (bound, chartPath, scriptPath) := parseArgs args
    | IO.eprintln usage; return 1
  let chartText ← try IO.FS.readFile chartPath catch e =>
    IO.eprintln s!"cannot read {chartPath}: {e}"; return 1
  let scriptText ← try IO.FS.readFile scriptPath catch e =>
    IO.eprintln s!"cannot read {scriptPath}: {e}"; return 1
  let c ← match chart chartText with
    | .ok c => pure c
    | .error m => IO.eprintln s!"the chart: {m}"; return 2
  let steps ← match script scriptText with
    | .ok s => pure s
    | .error m => IO.eprintln s!"the script: {m}"; return 2
  unless c.wf do
    IO.eprintln "the chart fails Chart.wf"; return 3
  let runs := runAll c bound steps
  IO.println (Json.mkObj [
    ("unreachable", Json.arr ((c.ids c.unreachable).map Json.str).toArray),
    ("out_of_fuel", Json.bool c.fuelShort),
    ("separated", Json.bool c.historySeparated),
    ("entries_separated", Json.bool c.entrySeparated),
    ("steps", Json.arr (runs.map (stepJson c)).toArray)]).compress
  return 0

end ScxmlOracle

def main (args : List String) : IO UInt32 := ScxmlOracle.main args
