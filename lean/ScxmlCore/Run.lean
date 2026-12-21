import ScxmlCore.Algorithm

/-!
# Microsteps, macrosteps and runs

Appendix D's `exitStates`, `executeTransitionContent`, `enterStates`,
`microstep` and the macrostep of `mainEventLoop`, over a `Run`: the
configuration, the history record and the internal queue, which are the
global variables of Appendix D a run changes, with the count of microsteps
and whether the run halted or hit the bound.

`start` is the chart's first entry and its macrostep; `step` one external
event and its macrostep. Both take the guards that hold for the whole
macrostep and a bound on its microsteps (reading "The bound on microsteps").

`Reaches` is the set of pairs (configuration and record) some run reaches,
microstep by microstep, whatever the events and the guards; `Enters` the
states some run enters.
-/

namespace ScxmlCore

/-- What persists between macrosteps: the configuration, in document order,
and the history record. -/
structure Pair where
  config : List Nat
  history : Record
  deriving Repr, Inhabited, DecidableEq

/-- What one microstep did. -/
structure Micro where
  event : Option String
  transitions : List Nat
  exited : List Nat
  entered : List Nat
  deriving Repr, Inhabited, DecidableEq

/-- A run in progress. `running` is false once the run halted, hit the
bound or ran out of fuel; `livelock` says it hit the bound, `outOfFuel` that
an entry or the macrostep ran out of the fuel the model passes it, so that
what the run computed past that point is not the algorithm's answer. -/
structure Run where
  config : List Nat
  history : Record
  queue : List String := []
  running : Bool := true
  livelock : Bool := false
  outOfFuel : Bool := false
  microsteps : Nat := 0
  trace : List Micro := []
  deriving Repr, Inhabited, DecidableEq

def Run.pair (r : Run) : Pair := ⟨r.config, r.history⟩

/-- The run halted at a top-level final state. -/
def Run.halted (r : Run) : Bool := !r.running && !r.livelock && !r.outOfFuel

def Run.ofPair (p : Pair) : Run := { config := p.config, history := p.history }

namespace Chart

variable (c : Chart)

/-- A top-level final state is active (reading "A halted configuration and
the empty configuration"). -/
def halted (cfg : List Nat) : Bool :=
  cfg.any (fun s => (c.parent s).isNone && c.isFinal s)

/-- What the history state `h` of the exited state `s` records: the active
atomic descendants of `s` for a deep history, the active children of `s` for
a shallow one. -/
def recordOf (cfg : List Nat) (s h : Nat) : List Nat :=
  match c.kind h with
  | .history .deep => cfg.filter (fun x => c.isAtomic x && c.isDescendant x s)
  | _ => cfg.filter (fun x => c.parent x == some s)

/-- The record after the exit of `order`: each history child of each exited
state records, before any state leaves. -/
def recordExits (cfg : List Nat) (r : Record) (order : List Nat) : Record :=
  order.foldl (fun r s =>
    ((c.st s).children.filter c.isHistory).foldl (fun r h =>
      Record.set r h (c.recordOf cfg s h)) r) r

/-- Appendix D, exitStates, for the exit set `exit` (in document order): the
records first, then for each state in exit order (reverse document order)
its `onexit` raises and its removal. -/
def exitStates (run : Run) (exit : List Nat) : Run :=
  let order := exit.reverse
  let history := c.recordExits run.config run.history order
  order.foldl (fun run s =>
    { run with queue := run.queue ++ (c.st s).onExit, config := run.config.erase s })
    { run with history := history }

/-- Appendix D, enterStates, for the entry `e`: each state in document order
joins the configuration and runs its `onentry`, then, when entered by
default, its `<initial>` content, then the default content of each history
child whose default the entry took, in document order. Entering a final
state queues the done event of its parent and of each parallel ancestor
that completes with it; entering a top-level final state halts the run.
An entry that ran out of fuel marks the run. -/
def enterStates (run : Run) (e : Entering) : Run :=
  e.states.foldl (fun run s =>
    let st := c.st s
    let cfg := ins s run.config
    let q := run.queue ++ st.onEntry
    let q := if e.defaultEntry.contains s then q ++ st.initialRaises else q
    let q := (e.historyContent.filter (fun h => c.parent h == some s)).foldl
      (fun q h => q ++ (c.historyDefault h).2) q
    let run := { run with config := cfg, queue := q }
    if c.isFinal s then
      (match c.parent s with
        | none => { run with running := false }
        | some p =>
          { run with queue := run.queue ++ (c.doneEvent p :: c.doneWalk cfg (c.ancestors p)) })
    else run) { run with outOfFuel := run.outOfFuel || e.outOfFuel }

/-- The transitions `ts` in document order, the order of their positions in
the table. -/
def documentOrder (ts : List Nat) : List Nat := ts.mergeSort (fun a b => decide (a ≤ b))

/-- Appendix D, executeTransitionContent, in the order section 3.13 gives
(reading "Document order"): appends the raises of the transitions `ts` to
the queue `q` in document order, whatever order the selection gave them. -/
def executeTransitionContent (q : List String) (ts : List Nat) : List String :=
  (documentOrder ts).foldl (fun q t => q ++ (c.tr t).raises) q

/-- Appendix D, microstep, without the bound: the domains of the transitions
taken from the record before the exits (reading "The domain is taken before
the exits"), then exitStates, the transitions' raises in document order, and
enterStates. The trace lists the transitions in selection order. -/
def microstepCore (run : Run) (ev : Option String) (ts : List Nat) : Run :=
  let trs := ts.map c.tr
  let doms := trs.filterMap (fun t =>
    if t.targets.isEmpty then none else (c.domain run.history t).map (t, ·))
  let exit := c.exitSet run.config run.history trs
  let run := c.exitStates run exit
  let run := { run with queue := c.executeTransitionContent run.queue ts }
  let e := c.entrySet run.history doms
  let run := c.enterStates run e
  { run with
    microsteps := run.microsteps + 1
    trace := run.trace ++ [{ event := ev, transitions := ts, exited := exit.reverse,
                             entered := e.states }] }

/-- Appendix D, microstep, refused past the bound: the run then stops with
`livelock`. -/
def microstep (bound : Nat) (run : Run) (ev : Option String) (ts : List Nat) : Run :=
  if run.microsteps ≥ bound then { run with running := false, livelock := true }
  else c.microstepCore run ev ts

/-- The internal events in order, each dropped while it enables nothing: the
transitions the first that enables some selects, with that event and the
rest of the queue. -/
def nextInternal (g : Guards) (cfg : List Nat) (r : Record) :
    List String → Option (List Nat × String × List String)
  | [] => none
  | e :: rest =>
    match c.select g cfg r (some e) with
    | [] => nextInternal g cfg r rest
    | ts => some (ts, e, rest)

/-- The macrostep of mainEventLoop: eventless transitions first, else the
next internal event that enables some, until neither remains or the run
stops. Each pass takes a microstep or ends the macrostep, and the bound
refuses a microstep past it, so `macrostep`'s fuel of two more than the
bound suffices; a run that still runs out stops with `outOfFuel`. -/
def macrostepAux (g : Guards) (bound : Nat) : Nat → Run → Run
  | 0, run => { run with running := false, outOfFuel := true }
  | fuel + 1, run =>
    if !run.running then run
    else
      match c.select g run.config run.history none with
      | [] =>
        (match c.nextInternal g run.config run.history run.queue with
          | none => { run with queue := [] }
          | some (ts, e, rest) =>
            macrostepAux g bound fuel (c.microstep bound { run with queue := rest } (some e) ts))
      | ts => macrostepAux g bound fuel (c.microstep bound run none ts)

def macrostep (g : Guards) (bound : Nat) (run : Run) : Run :=
  c.macrostepAux g bound (bound + 2) run

/-- The chart's initial transition entered as enterStates enters it, with
the root as its domain (reading "The initial transition"); no microstep is
counted. -/
def firstEntry : Run :=
  let e := c.entrySet [] [({ source := 0, targets := c.initial }, .root)]
  c.enterStates { config := [], history := [] } e

/-- Appendix D, interpret: the first entry, then the macrostep. -/
def start (g : Guards) (bound : Nat) : Run :=
  c.macrostep g bound c.firstEntry

/-- One external event `ev` from the pair `p`: a halted pair takes no event;
else the transitions the event selects, one microstep, and the macrostep. -/
def step (g : Guards) (bound : Nat) (p : Pair) (ev : String) : Run :=
  let run := Run.ofPair p
  if c.halted p.config then { run with running := false }
  else
    let run := (match c.select g p.config p.history (some ev) with
      | [] => run
      | ts => c.microstep bound run (some ev) ts)
    c.macrostep g bound run

/-- The macrosteps from `run` for a list of external events, each with the
guards that hold for its macrostep: each event is taken from the pair the
macrostep before it ends in. -/
def runsFrom (bound : Nat) (run : Run) : List (Guards × String) → List Run
  | [] => []
  | (g, ev) :: rest =>
    let next := c.step g bound run.pair ev
    next :: runsFrom bound next rest

/-- A run of the chart: the start with the guards `g`, then the macrostep of
each external event in turn. Each macrostep's `trace` lists its microsteps,
with the states each enters. -/
def runs (g : Guards) (bound : Nat) (events : List (Guards × String)) : List Run :=
  c.start g bound :: c.runsFrom bound (c.start g bound) events

/-- The pairs some run reaches: the first entry, then any microstep from a
pair that has not halted, of the transitions the selection gives for some
event, or none, and some guards. Every microstep of every macrostep is one
of these, whatever the internal queue holds. -/
inductive Reaches : Pair → Prop where
  | first : Reaches c.firstEntry.pair
  | micro {p : Pair} (g : Guards) (ev : Option String) :
      Reaches p → c.halted p.config = false →
      c.select g p.config p.history ev ≠ [] →
      Reaches (c.microstepCore (Run.ofPair p) ev (c.select g p.config p.history ev)).pair

/-- The states some run enters: those of every configuration some run
reaches. A state a microstep enters stays in the configuration that
microstep ends in. -/
def Enters (s : Nat) : Prop := ∃ p, c.Reaches p ∧ s ∈ p.config

end Chart
end ScxmlCore
