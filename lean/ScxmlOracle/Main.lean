import ScxmlOracle.Read
import ScxmlCore.Closure

/-!
# The oracle

`scxml-oracle [--bound N] CHART SCRIPT` reads the chart in the IR's JSON
envelope from the file `CHART` and the event script from the file `SCRIPT`,
runs the model, and writes to standard output one JSON object:

```
{"unreachable": [<state ids, in document order>],
 "out_of_fuel": <bool>,
 "steps": [<one object per step of the script>]}
```

`unreachable` is `Chart.unreachable`, the states the validator's
reachability closure leaves out; `out_of_fuel` is `Chart.fuelShort`, whether
the fuel of the effective targets or of the test for final states may run
short on the chart. Each step is

```
{"configuration": [<state ids, sorted>],
 "history": {<history state id>: [<state ids, in document order>]},
 "microsteps": <microsteps of the macrostep>,
 "halted": <bool>, "livelock": <bool>, "out_of_fuel": <bool>}
```

where `out_of_fuel` says that an entry or the macrostep of the step ran out
of the fuel the model passes it, so that the step is not the algorithm's
answer. A caller compares nothing of a run that reports it.

The first step is `Chart.start`, the chart's first entry and its macrostep,
which counts no microstep for the entry. A step with an event is
`Chart.step` from the pair the step before ended in; a step without one is
the macrostep alone from that pair. The run stops after a step that hits the
bound on microsteps (`--bound`, 1000 by default) or runs out of fuel, so the
list of steps may be shorter than the script.

Exit status: 0 when the run was written; 1 when an argument or a file cannot
be read; 2 when the chart holds what the model leaves out or the script is
malformed; 3 when the chart fails `Chart.wf`.
-/

namespace ScxmlOracle

open Lean ScxmlCore

/-- The ids of `l`, sorted. -/
def sortedIds (c : Chart) (l : List Nat) : List String :=
  (c.ids l).mergeSort (fun a b => !decide (b < a))

def stepJson (c : Chart) (r : Run) : Json :=
  Json.mkObj [
    ("configuration", Json.arr ((sortedIds c r.config).map Json.str).toArray),
    ("history", Json.mkObj (r.history.map fun (h, held) =>
      ((c.st h).id, Json.arr ((c.ids held).map Json.str).toArray))),
    ("microsteps", toJson r.microsteps),
    ("halted", Json.bool r.halted),
    ("livelock", Json.bool r.livelock),
    ("out_of_fuel", Json.bool r.outOfFuel)]

/-- The runs of `steps`, each from the pair the one before ended in, up to
and including a step that hits the bound or runs out of fuel. -/
def runAll (c : Chart) (bound : Nat) : List Step → List Run
  | [] => []
  | first :: rest =>
    let r := c.start first.guards bound
    r :: go r rest
where
  go (prev : Run) : List Step → List Run
    | [] => []
    | s :: rest =>
      if prev.livelock || prev.outOfFuel then []
      else
        let r := match s.event with
          | some e => c.step s.guards bound prev.pair e
          | none =>
            if c.halted prev.pair.config then { Run.ofPair prev.pair with running := false }
            else c.macrostep s.guards bound (Run.ofPair prev.pair)
        r :: go r rest

def usage : String :=
  "usage: scxml-oracle [--bound N] CHART SCRIPT"

def parseArgs : List String → Option (Nat × String × String)
  | ["--bound", n, chart, script] => n.toNat?.map (·, chart, script)
  | [chart, script] => some (1000, chart, script)
  | _ => none

def main (args : List String) : IO UInt32 := do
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
    ("steps", Json.arr (runs.map (stepJson c)).toArray)]).compress
  return 0

end ScxmlOracle

def main (args : List String) : IO UInt32 := ScxmlOracle.main args
