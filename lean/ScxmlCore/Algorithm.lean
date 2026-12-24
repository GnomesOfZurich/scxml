import ScxmlCore.Chart

/-!
# The procedures of Appendix D

The algorithm for SCXML interpretation of Appendix D of the W3C
Recommendation (1 September 2015), without the data model, executable
content other than `<raise>`, or invocations. Each definition names the
procedure it transcribes. Where the text is unclear or the crate decides a
reading, `READINGS.md` gives the text, the reading and where the crate
agrees; the definitions here name the reading by its heading there.

Sets of states are lists of positions in increasing order, which is
document order. The history record maps a history state to the states it
holds. Every loop the standard writes without a bound takes fuel; where the
fuel the definitions pass runs out, the entry says so (`outOfFuel`), and
`fuelShort` says whether the fuel of the effective targets or of the test
for final states may run out on a chart.
-/

namespace ScxmlCore

/-! ## Sets in document order -/

/-- Insert `x` into an increasing list. -/
def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: ins x ys

/-- The union of an increasing list with any list. -/
def union (a b : List Nat) : List Nat := b.foldl (fun acc x => ins x acc) a

/-- Append `x` to an ordered set kept in insertion order, once. -/
def addOrd (acc : List Nat) (x : Nat) : List Nat :=
  if acc.contains x then acc else acc ++ [x]

/-! ## The history record -/

/-- The history record: for each history state that has recorded, the states
it holds, keyed in increasing order. -/
abbrev Record := List (Nat × List Nat)

/-- The states the record holds for `h`. -/
def Record.get? (r : Record) (h : Nat) : Option (List Nat) :=
  (r.find? (fun e => e.1 == h)).map (·.2)

/-- The record with `v` stored for `h`, replacing what it held. -/
def Record.set : Record → Nat → List Nat → Record
  | [], h, v => [(h, v)]
  | (k, w) :: rest, h, v =>
    if h < k then (h, v) :: (k, w) :: rest
    else if h == k then (h, v) :: rest
    else (k, w) :: Record.set rest h v

/-- The states the record restores for `h`: what it holds when that is not
empty. An empty record counts as none (reading "An empty record"). -/
def Record.restores (r : Record) (h : Nat) : Option (List Nat) :=
  match r.get? h with
  | some (x :: xs) => some (x :: xs)
  | _ => none

namespace Chart

variable (c : Chart)

/-! ## Defaults -/

/-- The states the history state `h` enters by default when it writes no
transition (reading "A history state without a default transition"): its
parent's default entry; for a compound parent whose default entry names a
history state, the parent's first child that is not a history state; every
region of a parallel parent. -/
def parentsDefault (h : Nat) : List Nat :=
  match c.parent h with
  | none => []
  | some p =>
    if c.isParallel p then c.childStates p
    else
      let ini := (c.st p).initial
      if ini.any c.isHistory then (c.childStates p).take 1 else ini

/-- The targets and the raises of the default transition of the history
state `h`. -/
def historyDefault (h : Nat) : List Nat × List String :=
  match (c.st h).historyDefault with
  | some (.written ts rs) => (ts, rs)
  | _ => (c.parentsDefault h, [])

/-! ## Domains and exit sets -/

/-- Fuel for the walks through history defaults: one more than the states. -/
def histFuel : Nat := c.size + 1

/-- Appendix D, getEffectiveTargetStates, over the target list `ts`: each
history state replaced by the states its record restores, else by the
effective targets of its default. `seen` holds the history states replaced
on the way, each replaced once (reading "Each history state is substituted
once"), so a cycle of defaults ends. -/
def effTargetsAux (r : Record) : Nat → List Nat → List Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, seen, ts =>
    ts.foldl (fun acc s =>
      if c.isHistory s then
        if seen.contains s then acc
        else match r.restores s with
          | some held => held.foldl addOrd acc
          | none =>
            (effTargetsAux r fuel (s :: seen) (c.historyDefault s).1).foldl addOrd acc
      else addOrd acc s) []

/-- Appendix D, getEffectiveTargetStates(t). -/
def effTargets (r : Record) (ts : List Nat) : List Nat :=
  effTargetsAux c r c.histFuel [] ts

/-- Whether the list `ts`, each history state replaced under the record `r`,
holds a state and one below it. Section 3.11 calls no such list a legal state
specification, and the crate refuses a microstep that takes a row with one
(reading "A state above another one"). -/
def nests (r : Record) (ts : List Nat) : Bool :=
  (c.effTargets r ts).any fun x => (c.effTargets r ts).any fun y => c.isDescendant y x

/-- The history states whose default `effTargetsAux r fuel seen ts` takes,
in the order met: those it replaces with no record to restore. -/
def effDefaultsAux (r : Record) : Nat → List Nat → List Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, seen, ts =>
    ts.foldl (fun acc s =>
      if c.isHistory s then
        if seen.contains s then acc
        else match r.restores s with
          | some _ => acc
          | none =>
            (s :: effDefaultsAux r fuel (s :: seen) (c.historyDefault s).1).foldl addOrd acc
      else acc) []

/-- The history states whose default the effective targets of `ts` take,
whose content runs when their parent is entered (reading "Each history
state's default content runs"). -/
def effDefaults (r : Record) (ts : List Nat) : List Nat :=
  effDefaultsAux c r c.histFuel [] ts

/-- Appendix D, getTransitionDomain: `none` when the transition has no
effective target; the source for an internal transition of a compound
source whose effective targets all lie below it; else the LCCA of the source
and the effective targets. -/
def domain (r : Record) (t : Transition) : Option Dom :=
  let ts := c.effTargets r t.targets
  if ts.isEmpty then none
  else if t.type == .internal && c.isCompound t.source &&
      ts.all (fun s => c.isDescendant s t.source) then
    some (.state t.source)
  else some (c.findLCCA (t.source :: ts))

/-- Appendix D, computeExitSet: the active proper descendants of the domain
of each transition, in document order. -/
def exitSet (cfg : List Nat) (r : Record) (ts : List Transition) : List Nat :=
  ts.foldl (fun acc t =>
    if t.targets.isEmpty then acc
    else match c.domain r t with
      | none => acc
      | some d => union acc (cfg.filter (fun s => c.inside s d))) []

/-! ## Entry -/

/-- What computeEntrySet fills: statesToEnter, statesForDefaultEntry, and the
history states whose default the entry takes, whose raises run when their
parent is entered (reading "Each history state's default content runs").
`outOfFuel` says whether the fuel ran out. -/
structure Entering where
  states : List Nat := []
  defaultEntry : List Nat := []
  historyContent : List Nat := []
  outOfFuel : Bool := false
  deriving Repr, Inhabited, DecidableEq

/-- The proper ancestors of `s` up to `stop` (getProperAncestors) that lie
below the domain `dom` (reading "History entry stays below the domain"). -/
def ancestorsWithin (s : Nat) (stop dom : Dom) : List Nat :=
  (c.properAncestors s stop).takeWhile (fun a => c.inside a dom)

mutual

/-- Appendix D, addDescendantStatesToEnter, below the domain `dom`, with no
history arm: every history state is replaced before the descent (reading
"History states are replaced before the entry set is built"), so a history
state met here enters nothing. A compound state's initial list is replaced
in the same way, as a whole, before its states are descended into. -/
def addDesc (r : Record) (dom : Dom) : Nat → Nat → Entering → Entering
  | 0, _, e => { e with outOfFuel := true }
  | fuel + 1, s, e =>
    if c.isHistory s then e
    else
      let e := { e with states := ins s e.states }
      if c.isCompound s then
        let e := { e with defaultEntry := ins s e.defaultEntry,
                          historyContent := union e.historyContent
                            (c.effDefaults r (c.st s).initial) }
        let ini := c.effTargets r (c.st s).initial
        let e := ini.foldl (fun e x => addDesc r dom fuel x e) e
        ini.foldl (fun e x => addAnc r dom fuel x (.state s) e) e
      else if c.isParallel s then
        (c.childStates s).foldl (fun e ch =>
          if e.states.any (fun x => c.isDescendant x ch) then e
          else addDesc r dom fuel ch e) e
      else e

/-- Appendix D, addAncestorStatesToEnter(s, stop), below the domain `dom`:
each ancestor is entered, and each region of a parallel one that holds no
state to enter is entered by default. -/
def addAnc (r : Record) (dom : Dom) : Nat → Nat → Dom → Entering → Entering
  | 0, _, _, e => { e with outOfFuel := true }
  | fuel + 1, s, stop, e =>
    (c.ancestorsWithin s stop dom).foldl (fun e a =>
      let e := { e with states := ins a e.states }
      if c.isParallel a then
        (c.childStates a).foldl (fun e ch =>
          if e.states.any (fun x => c.isDescendant x ch) then e
          else addDesc r dom fuel ch e) e
      else e) e

end

/-- Fuel for one entry: the depth of the recursion of `addDesc` and `addAnc`
is bounded by it on a well-formed chart. -/
def entryFuel : Nat := 2 * (c.size + 1) * (c.size + 1)

/-- Appendix D, computeEntrySet, for transitions each given with its domain,
with every history state replaced first (reading "History states are
replaced before the entry set is built"): the effective targets descended
into, then their ancestors up to the domain. The record is the one after
the exits. -/
def entrySet (r : Record) (ts : List (Transition × Dom)) : Entering :=
  ts.foldl (fun e (t, dom) =>
    let eff := c.effTargets r t.targets
    let e := { e with historyContent := union e.historyContent (c.effDefaults r t.targets) }
    let e := eff.foldl (fun e s => c.addDesc r dom c.entryFuel s e) e
    eff.foldl (fun e s => c.addAnc r dom c.entryFuel s dom e) e)
    ({} : Entering)

/-! ## Final states -/

/-- Appendix D, isInFinalState, over the configuration `cfg`. -/
def inFinalAux (cfg : List Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, s =>
    if c.isCompound s then
      (c.childStates s).any (fun x => c.isFinal x && cfg.contains x)
    else if c.isParallel s then
      (c.childStates s).all (fun x => inFinalAux cfg fuel x)
    else false

def inFinal (cfg : List Nat) (s : Nat) : Bool := c.inFinalAux cfg (c.size + 1) s

/-- The event `done.state.<id>` of state `s`. -/
def doneEvent (s : Nat) : String := "done.state." ++ (c.st s).id

/-- The done events of the parallel ancestors above a final state's parent,
walking up `above` (the parent's proper ancestors, nearest first) while each
is a parallel state whose regions are all in final states (reading
"Completion walks up through parallel states"). -/
def doneWalk (cfg : List Nat) : List Nat → List String
  | [] => []
  | a :: rest =>
    if c.isParallel a && (c.childStates a).all (c.inFinal cfg) then
      c.doneEvent a :: doneWalk cfg rest
    else []

/-! ## Fuel that runs short -/

/-- Whether `effTargetsAux r fuel seen ts` runs out of fuel when the record
holds nothing: it reaches fuel 0 with a target it would still add, or a
history state it would still replace. An empty record is the worst case,
since a history state the record restores recurses no further, so on a
chart where this is false for every target list no computation of the
effective targets runs out. -/
def effTargetsShort : Nat → List Nat → List Nat → Bool
  | 0, seen, ts => ts.any (fun s => !(c.isHistory s && seen.contains s))
  | fuel + 1, seen, ts =>
    ts.any (fun s => c.isHistory s && !seen.contains s &&
      effTargetsShort fuel (s :: seen) (c.historyDefault s).1)

/-- Whether `inFinalAux cfg fuel s` runs out of fuel for some configuration:
it reaches fuel 0 below a chain of parallel states. -/
def inFinalShort : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, s =>
    !c.isCompound s && c.isParallel s && (c.childStates s).any (fun x => inFinalShort fuel x)

/-- Whether some fuel of the model that depends on the chart alone may run
short: the effective targets of the chart's initial list or of a
transition, with the fuel `effTargets` passes, or the test for final states
of a state, with the fuel `inFinal` passes. The oracle reports it; the
entry procedures report their own (`Entering.outOfFuel`), and the macrostep
its own (`Run.outOfFuel`). -/
def fuelShort : Bool :=
  c.effTargetsShort c.histFuel [] c.initial ||
  (List.range c.tsize).any (fun t => c.effTargetsShort c.histFuel [] (c.tr t).targets) ||
  (List.range c.size).any (fun s => c.inFinalShort (c.size + 1) s)

/-! ## Selection -/

/-- The guards that hold: a guard holds when its name is listed. A
transition without a guard always holds. -/
abbrev _root_.ScxmlCore.Guards := List String

/-- Appendix D, conditionMatch. -/
def holds (g : Guards) (t : Transition) : Bool :=
  match t.guard with
  | none => true
  | some n => g.contains n

/-- Whether `t` is selected for the event `ev`: with no event, an eventless
transition; with an event, one whose descriptors match its name
(Appendix D, nameMatch). -/
def takes (ev : Option String) (t : Transition) : Bool :=
  match ev with
  | none => t.descriptors.isEmpty
  | some n => t.descriptors.any (fun d => d.matches n)

/-- The first transition, in priority order, of the atomic state `s` and its
proper ancestors that takes `ev` and holds. -/
def firstEnabled (g : Guards) (ev : Option String) (s : Nat) : Option Nat :=
  (s :: c.ancestors s).findSome? (fun a =>
    (c.st a).transitions.find? (fun t => takes ev (c.tr t) && holds g (c.tr t)))

/-- The transitions some atomic state of the configuration enables, in
document order of the atomic states, each once. -/
def enabled (g : Guards) (cfg : List Nat) (ev : Option String) : List Nat :=
  (cfg.filter c.isAtomic).foldl (fun acc s =>
    match c.firstEnabled g ev s with
    | some t => addOrd acc t
    | none => acc) []

/-- Whether two transitions' exit sets meet. -/
def conflict (cfg : List Nat) (r : Record) (t1 t2 : Nat) : Bool :=
  let e1 := c.exitSet cfg r [c.tr t1]
  (c.exitSet cfg r [c.tr t2]).any (fun s => e1.contains s)

/-- The inner loop of removeConflictingTransitions for `t1` over the kept
transitions: `none` when one preempts `t1`, else those `t1` replaces. -/
def preempts (cfg : List Nat) (r : Record) (t1 : Nat) : List Nat → Option (List Nat)
  | [] => some []
  | t2 :: rest =>
    if c.conflict cfg r t1 t2 then
      if c.isDescendant (c.tr t1).source (c.tr t2).source then
        (preempts cfg r t1 rest).map (t2 :: ·)
      else none
    else preempts cfg r t1 rest

/-- Appendix D, removeConflictingTransitions. -/
def removeConflicting (cfg : List Nat) (r : Record) (ts : List Nat) : List Nat :=
  ts.foldl (fun kept t1 =>
    match c.preempts cfg r t1 kept with
    | none => kept
    | some gone => kept.filter (fun t => !gone.contains t) ++ [t1]) []

/-- Appendix D, selectEventlessTransitions (`ev = none`) and selectTransitions. -/
def select (g : Guards) (cfg : List Nat) (r : Record) (ev : Option String) : List Nat :=
  c.removeConflicting cfg r (c.enabled g cfg ev)

end Chart
end ScxmlCore
