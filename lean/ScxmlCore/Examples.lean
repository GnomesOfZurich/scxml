import ScxmlCore.Build
import ScxmlCore.WellFormed
import ScxmlCore.Run
import ScxmlCore.Closure
import ScxmlCore.Configuration
import ScxmlCore.Cut
import ScxmlCore.Exact
import ScxmlCore.Flatten
import ScxmlCore.Equivalent

/-!
# Examples

The charts of the crate's `docs/appendix-d.md` and a few smaller ones, run by
the model and checked at build time. Each `#guard` fails the build when its
answer changes.
-/

namespace ScxmlCore.Examples

open ScxmlCore

/-- The configuration of a run, as ids. -/
def active (c : Chart) (r : Run) : List String := c.ids r.config

/-- A run of external events from the chart's start, every guard holding
as `g` says, with a bound of 64 microsteps per macrostep. -/
def runEvents (c : Chart) (g : Guards) (events : List String) : Run :=
  events.foldl (fun r e => c.step g 64 r.pair e) (c.start g 64)

/-! ## History entry stays below the domain -/

def belowDomain : Chart := build ["s0"] [
  { id := "s0", transitions := [{ event := ["go"], target := ["a1"] }] },
  { id := "P", kind := .compound,
    transitions := [{ event := ["quit"], target := ["end"] }] },
  { id := "h", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["b1"] } },
  { id := "Q", kind := .parallel, parent := some "P" },
  { id := "R1", kind := .compound, parent := some "Q", initial := ["a2"] },
  { id := "a1", parent := some "R1" },
  { id := "a2", parent := some "R1" },
  { id := "R2", kind := .compound, parent := some "Q" },
  { id := "b1", parent := some "R2",
    transitions := [{ event := ["again"], target := ["h"] },
                    { event := ["next"], target := ["b2"] }] },
  { id := "b2", parent := some "R2" },
  { id := "end", kind := .final }]

#guard belowDomain.wf
#guard active belowDomain (runEvents belowDomain [] ["go"]) == ["P", "Q", "R1", "a1", "R2", "b1"]
-- `again` exits and enters `b1` alone: the configuration is legal and the same.
#guard active belowDomain (runEvents belowDomain [] ["go", "again"]) ==
  ["P", "Q", "R1", "a1", "R2", "b1"]
#guard ((runEvents belowDomain [] ["go", "again"]).trace.getLast?.map (·.entered)) ==
  some (belowDomain.find? "b1").toList
#guard active belowDomain (runEvents belowDomain [] ["go", "next", "quit"]) == ["end"]
#guard (runEvents belowDomain [] ["go", "next", "quit"]).halted

/-! ## Each history state's default content runs -/

def twoDefaults : Chart := build ["s0"] [
  { id := "s0", transitions := [{ event := ["go"], target := ["h1", "h2"] }] },
  { id := "P", kind := .parallel },
  { id := "h1", kind := .history .shallow, parent := some "P",
    defaultTransition := some { target := ["A"], raise := ["one"] } },
  { id := "h2", kind := .history .shallow, parent := some "P",
    defaultTransition := some { target := ["B"], raise := ["two"] } },
  { id := "A", parent := some "P",
    transitions := [{ event := ["one"], target := ["A"], raise := ["saw.one"] }] },
  { id := "B", parent := some "P",
    transitions := [{ event := ["two"], target := ["B"], raise := ["saw.two"] }] }]

#guard twoDefaults.wf
-- Both defaults' raises run, in document order of the history states, so
-- `one` and then `two` take a transition each.
#guard ((runEvents twoDefaults [] ["go"]).trace.map (·.event)) ==
  [some "go", some "one", some "two"]

/-! ## The content of a microstep's transitions runs in document order -/

-- `P`'s targetless `go`, written before region `a`, and `a1`'s own `go`:
-- `a1` selects its own first and `b1` selects `P`'s, so the selection order
-- is `a1`'s then `P`'s, and section 3.13 runs `P`'s raise first.
def contentOrder : Chart := build ["P"] [
  { id := "P", kind := .parallel, transitions := [{ event := ["go"], raise := ["p"] }] },
  { id := "a", kind := .compound, parent := some "P" },
  { id := "a1", parent := some "a", transitions := [{ event := ["go"], raise := ["a"] }] },
  { id := "b", kind := .compound, parent := some "P" },
  { id := "b1", parent := some "b" }]

#guard contentOrder.wf
#guard contentOrder.select [] contentOrder.firstEntry.config contentOrder.firstEntry.history
  (some "go") == [1, 0]
#guard (contentOrder.microstepCore contentOrder.firstEntry (some "go") [1, 0]).queue == ["p", "a"]
#guard ((contentOrder.microstepCore contentOrder.firstEntry (some "go") [1, 0]).trace.map
  (·.transitions)) == [[1, 0]]

-- The mirror: `a1` has no `go` and selects `P`'s, which is written after
-- region `b`, so `b1`'s own `go` is row 0 and `P`'s row 1. The selection
-- order is `P`'s then `b1`'s, and section 3.13 runs `b1`'s raise first. The
-- builder writes each state's transitions before its children, so the
-- chart is given position by position.
def contentOrderMirror : Chart := {
  initial := [0]
  states := #[
    { id := "P", kind := .parallel, children := [1, 3], transitions := [1] },
    { id := "a", kind := .compound, parent := some 0, children := [2], initial := [2] },
    { id := "a1", kind := .atomic, parent := some 1 },
    { id := "b", kind := .compound, parent := some 0, children := [4], initial := [4] },
    { id := "b1", kind := .atomic, parent := some 3, transitions := [0] }]
  transitions := #[
    { source := 4, descriptors := [.pfx "go"], raises := ["b"] },
    { source := 0, descriptors := [.pfx "go"], raises := ["p"] }] }

#guard contentOrderMirror.wf
#guard contentOrderMirror.select [] contentOrderMirror.firstEntry.config
  contentOrderMirror.firstEntry.history (some "go") == [1, 0]
#guard (contentOrderMirror.microstepCore contentOrderMirror.firstEntry (some "go") [1, 0]).queue ==
  ["b", "p"]

/-! ## Completion walks up through parallel states -/

def nestedDone : Chart := build ["P"] [
  { id := "P", kind := .parallel,
    transitions := [{ event := ["done.state.P"], target := ["end"] }] },
  { id := "A", kind := .compound, parent := some "P" },
  { id := "a", parent := some "A", transitions := [{ event := ["fa"], target := ["af"] }] },
  { id := "af", kind := .final, parent := some "A" },
  { id := "B", kind := .parallel, parent := some "P" },
  { id := "B1", kind := .compound, parent := some "B" },
  { id := "b1", parent := some "B1", transitions := [{ event := ["f1"], target := ["b1f"] }] },
  { id := "b1f", kind := .final, parent := some "B1" },
  { id := "B2", kind := .compound, parent := some "B" },
  { id := "b2", parent := some "B2", transitions := [{ event := ["f2"], target := ["b2f"] }] },
  { id := "b2f", kind := .final, parent := some "B2" },
  { id := "end", kind := .final }]

#guard nestedDone.wf
-- Each order of finishing completes `P` once, `B` finishing last included.
#guard active nestedDone (runEvents nestedDone [] ["fa", "f1", "f2"]) == ["end"]
#guard active nestedDone (runEvents nestedDone [] ["f1", "f2", "fa"]) == ["end"]
#guard active nestedDone (runEvents nestedDone [] ["f2", "fa", "f1"]) == ["end"]
#guard active nestedDone (runEvents nestedDone [] ["fa", "f1"]) ==
  ["P", "A", "af", "B", "B1", "b1f", "B2", "b2"]

/-! ## Conflicts, guards and internal events -/

def conflicts : Chart := build ["P"] [
  { id := "P", kind := .parallel },
  { id := "R1", kind := .compound, parent := some "P" },
  { id := "x", parent := some "R1",
    transitions := [{ event := ["e"], target := ["out"] }] },
  { id := "R2", kind := .compound, parent := some "P" },
  { id := "y", parent := some "R2",
    transitions := [{ event := ["e"], cond := some "g", target := ["y2"] },
                    { event := ["e.*"], target := ["y3"] }] },
  { id := "y2", parent := some "R2" },
  { id := "y3", parent := some "R2" },
  { id := "out" }]

#guard conflicts.wf
-- The transition of the earlier atomic state exits `P`, which preempts the
-- later one.
#guard active conflicts (runEvents conflicts [] ["e"]) == ["out"]
-- `e.more` is matched by `e` and `e.*` alike.
#guard active conflicts (runEvents conflicts [] ["e.more"]) == ["out"]
#guard (conflicts.select ["g"] (conflicts.start [] 64).config [] (some "e")).length == 1

def internalQueue : Chart := build ["a"] [
  { id := "a", transitions := [{ event := ["go"], target := ["b"], raise := ["x", "y"] }] },
  { id := "b", transitions := [{ event := ["y"], target := ["c"] }] },
  { id := "c", transitions := [{ target := ["d"] }] },
  { id := "d" }]

#guard internalQueue.wf
-- `x` enables nothing and is dropped; `y` is taken, then the eventless one.
#guard active internalQueue (runEvents internalQueue [] ["go"]) == ["d"]
#guard (runEvents internalQueue [] ["go"]).microsteps == 3

def loop : Chart := build ["a"] [
  { id := "a", transitions := [{ target := ["b"] }] },
  { id := "b", transitions := [{ target := ["a"] }] }]

#guard loop.wf
#guard (loop.start [] 64).livelock
#guard (loop.start [] 64).microsteps == 64

/-! ## History records -/

def recordDecls : List StateDecl := [
  { id := "P", kind := .compound,
    transitions := [{ event := ["out"], target := ["o"] }] },
  { id := "hs", kind := .history .shallow, parent := some "P" },
  { id := "hd", kind := .history .deep, parent := some "P" },
  { id := "Q", kind := .compound, parent := some "P" },
  { id := "q1", parent := some "Q", transitions := [{ event := ["n"], target := ["q2"] }] },
  { id := "q2", parent := some "Q" },
  { id := "o", transitions := [{ event := ["s"], target := ["hs"] },
                              { event := ["d"], target := ["hd"] }] }]

def records : Chart := build ["P"] recordDecls

/-- The same chart started outside `P`, so that nothing is recorded. -/
def recordsOutside : Chart := build ["o"] recordDecls

#guard records.wf
#guard recordsOutside.wf
#guard active records (runEvents records [] ["n", "out", "s"]) == ["P", "Q", "q1"]
#guard active records (runEvents records [] ["n", "out", "d"]) == ["P", "Q", "q2"]
-- A history state that writes no default takes its parent's default entry.
#guard active recordsOutside (runEvents recordsOutside [] ["s"]) == ["P", "Q", "q1"]
#guard active recordsOutside (runEvents recordsOutside [] ["d"]) == ["P", "Q", "q1"]

/-! ## The domain is taken before the exits -/

/-- A parallel state of one region with a deep history state whose default
targets the region. -/
def oneRegion : Chart := build ["P"] [
  { id := "P", kind := .parallel },
  { id := "H", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["R"] } },
  { id := "R", kind := .compound, parent := some "P", initial := ["A"] },
  { id := "A", kind := .compound, parent := some "R" },
  { id := "A1", parent := some "A", transitions := [{ event := ["go"], target := ["H"] }] },
  { id := "B", parent := some "A" }]

def at! (c : Chart) (id : String) : Nat := (c.find? id).getD 0

/-- The row of `A1` on `go`. -/
def oneRegionGo : Transition :=
  oneRegion.tr (((oneRegion.st (at! oneRegion "A1")).transitions.head?).getD 0)

#guard oneRegion.wf
-- Before the exits nothing is recorded, so `H` stands for `R` and the domain
-- is the root; the exit records `A1` for `H`, and with that record the
-- domain would be `A`, below `P`, which the entry would then not enter.
#guard oneRegion.domain [] oneRegionGo == some .root
#guard oneRegion.domain [(at! oneRegion "H", [at! oneRegion "A1"])] oneRegionGo ==
  some (.state (at! oneRegion "A"))
-- With the domain taken before the exits the configuration stays legal.
#guard active oneRegion (runEvents oneRegion [] ["go"]) == ["P", "R", "A", "A1"]

/-! ## Fuel -/

-- The charts above need no more fuel than the model passes.
#guard [belowDomain, twoDefaults, nestedDone, conflicts, internalQueue, loop, records,
  recordsOutside, oneRegion].all (fun c => !c.fuelShort)
#guard !(runEvents nestedDone [] ["fa", "f1", "f2"]).outOfFuel
-- A macrostep given no fuel says so, and is neither halted nor a livelock.
#guard (internalQueue.macrostepAux [] 64 0 internalQueue.firstEntry).outOfFuel
#guard !(internalQueue.macrostepAux [] 64 0 internalQueue.firstEntry).halted
#guard !(internalQueue.macrostepAux [] 64 0 internalQueue.firstEntry).livelock
-- An entry given no fuel says so, and the run it enters carries the mark.
#guard (internalQueue.addDesc [] .root 0 0 {}).outOfFuel
#guard (internalQueue.enterStates { config := [], history := [] }
  (internalQueue.addDesc [] .root 0 0 {})).outOfFuel
-- Each history default naming the other needs fuel for one substitution
-- each; with less the computation of the effective targets runs short.
def cycle : Chart := build ["a"] [
  { id := "a", transitions := [{ event := ["go"], target := ["h1"] }] },
  { id := "P", kind := .compound },
  { id := "h1", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["h2"] } },
  { id := "h2", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["h1"] } },
  { id := "p", parent := some "P" }]

#guard !cycle.fuelShort
#guard cycle.effTargetsShort 1 [] [at! cycle "h1"]
#guard !cycle.effTargetsShort 2 [] [at! cycle "h1"]
-- Replacing either never ends, so `resolve` refuses the chart as
-- `HistoryDefaultCycle`, and `Chart.WF` does not hold.
#guard !cycle.wf
#guard !cycle.noDefaultCycle (at! cycle "h1")
#guard !cycle.noDefaultCycle (at! cycle "h2")

-- A cycle reached from a default that also names a state is refused too:
-- the default of `h1` names `h2` and `p`, and `h2`'s names `h1` back.
def openCycle : Chart := build ["a"] [
  { id := "a", transitions := [{ event := ["go"], target := ["h1"] }] },
  { id := "P", kind := .compound },
  { id := "h1", kind := .history .shallow, parent := some "P",
    defaultTransition := some { target := ["h2", "p"] } },
  { id := "h2", kind := .history .shallow, parent := some "P",
    defaultTransition := some { target := ["h1"] } },
  { id := "p", parent := some "P" }]

#guard !openCycle.wf
#guard !openCycle.noDefaultCycle (at! openCycle "h1")
#guard !openCycle.noDefaultCycle (at! openCycle "h2")

-- A default that names a history state of its parent enters a state when
-- that one's default does: here the first names the second, which names
-- `p`, and the third names the fourth, which writes no default and takes
-- its parent's default entry.
def chain : Chart := build ["a"] [
  { id := "a", transitions := [{ event := ["go"], target := ["h1"] },
                               { event := ["back"], target := ["h3"] }] },
  { id := "P", kind := .compound },
  { id := "h1", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["h2"] } },
  { id := "h2", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["p"] } },
  { id := "h3", kind := .history .shallow, parent := some "P",
    defaultTransition := some { target := ["h4"] } },
  { id := "h4", kind := .history .shallow, parent := some "P" },
  { id := "p", parent := some "P" },
  { id := "q", parent := some "P" }]

#guard chain.wf
#guard active chain (runEvents chain [] ["go"]) == ["P", "p"]
#guard active chain (runEvents chain [] ["back"]) == ["P", "p"]

/-! ## History states are replaced before the entry set is built -/

-- `go` names two deep history states of `P` whose defaults enter `x2` in
-- the region `r1` and the region `r2` of the parallel state `a`: both are
-- replaced first, then `a` is completed once, so `r1` holds `x2` alone,
-- in either written order and either order of declaration. With `h2`
-- declared first, the pseudocode would complete `a` with `x1` for `h2`
-- before it entered `x2` for `h1`. Once recorded, the two records restore
-- the configuration left.
def twoRegions (order : List String) (swapped : Bool := false) : Chart :=
  let h1 : StateDecl :=
    { id := "h1", kind := .history .deep, parent := some "P",
      defaultTransition := some { target := ["x2"] } }
  let h2 : StateDecl :=
    { id := "h2", kind := .history .deep, parent := some "P",
      defaultTransition := some { target := ["r2"] } }
  build ["o"] ([
    { id := "o", transitions := [{ event := ["go"], target := order }] },
    { id := "P", kind := .compound,
      transitions := [{ event := ["out"], target := ["o"] }] }] ++
    (if swapped then [h2, h1] else [h1, h2]) ++ [
    { id := "a", kind := .parallel, parent := some "P" },
    { id := "r1", kind := .compound, parent := some "a", initial := ["x1"] },
    { id := "x1", parent := some "r1" },
    { id := "x2", parent := some "r1",
      transitions := [{ event := ["n"], target := ["x1"] }] },
    { id := "r2", parent := some "a" },
    { id := "b", parent := some "P" }])

#guard [false, true].all (fun swapped => (twoRegions ["h1", "h2"] swapped).wf)
#guard [["h1", "h2"], ["h2", "h1"]].all (fun o => [false, true].all (fun swapped =>
  active (twoRegions o swapped) (runEvents (twoRegions o swapped) [] ["go"]) ==
    ["P", "a", "r1", "x2", "r2"]))
#guard [false, true].all (fun swapped =>
  active (twoRegions ["h1", "h2"] swapped) (runEvents (twoRegions ["h1", "h2"] swapped) []
    ["go", "n", "out", "go"]) == ["P", "a", "r1", "x1", "r2"])

-- `P`'s one child is the parallel state `a`; the defaults name `x2` and
-- `y2`, one in each region, which the pseudocode would complete with `y1`
-- before it entered `y2`.
def soleChild : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["go"], target := ["h1", "h2"] }] },
  { id := "P", kind := .compound },
  { id := "h1", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["x2"] } },
  { id := "h2", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["y2"] } },
  { id := "a", kind := .parallel, parent := some "P" },
  { id := "r1", kind := .compound, parent := some "a", initial := ["x1"] },
  { id := "x1", parent := some "r1" },
  { id := "x2", parent := some "r1" },
  { id := "r2", kind := .compound, parent := some "a", initial := ["y1"] },
  { id := "y1", parent := some "r2" },
  { id := "y2", parent := some "r2" }]

#guard soleChild.wf
#guard active soleChild (runEvents soleChild [] ["go"]) == ["P", "a", "r1", "x2", "r2", "y2"]

-- The same two history states named by an initial list, at the first entry:
-- `P`'s (`initial` is `pInitial`, its content raising `raises`, as an
-- `<initial>` element writes it) or the chart's (`chartInitial`). The
-- whole list is replaced before the entry set is built, so each region
-- takes the state its default names.
def soleChildInitial (chartInitial pInitial : List String) (raises : List String := []) :
    Chart := build chartInitial [
  { id := "P", kind := .compound, initial := pInitial, initialRaises := raises },
  { id := "h1", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["x2"] } },
  { id := "h2", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["y2"] } },
  { id := "a", kind := .parallel, parent := some "P" },
  { id := "r1", kind := .compound, parent := some "a", initial := ["x1"] },
  { id := "x1", parent := some "r1" },
  { id := "x2", parent := some "r1" },
  { id := "r2", kind := .compound, parent := some "a", initial := ["y1"] },
  { id := "y1", parent := some "r2" },
  { id := "y2", parent := some "r2" }]

#guard [soleChildInitial ["P"] ["h1", "h2"], soleChildInitial ["P"] ["h1", "h2"] ["i"],
    soleChildInitial ["h1", "h2"] []].all (fun c =>
  c.wf && active c (runEvents c [] []) == ["P", "a", "r1", "x2", "r2", "y2"])

-- A history state beside a region: `go` names `h1`, whose default enters
-- `x2`, and the region `r2`; `r1` takes `x2` and nothing else.
def besideRegion : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["go"], target := ["h1", "r2"] }] },
  { id := "P", kind := .compound },
  { id := "h1", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["x2"] } },
  { id := "a", kind := .parallel, parent := some "P" },
  { id := "r1", kind := .compound, parent := some "a", initial := ["x1"] },
  { id := "x1", parent := some "r1" },
  { id := "x2", parent := some "r1" },
  { id := "r2", parent := some "a" }]

#guard besideRegion.wf
#guard active besideRegion (runEvents besideRegion [] ["go"]) == ["P", "a", "r1", "x2", "r2"]

-- History states of nested parents: `h1` of `P` and `hq` of the region `r2`
-- inside it, named from outside; then left and entered again, from the
-- records. From inside, `x1`'s `w` names the same two.
def nested : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["go"], target := ["h1", "hq"] }] },
  { id := "P", kind := .compound,
    transitions := [{ event := ["out"], target := ["o"] }] },
  { id := "h1", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["x2"] } },
  { id := "a", kind := .parallel, parent := some "P" },
  { id := "r1", kind := .compound, parent := some "a", initial := ["x1"] },
  { id := "x1", parent := some "r1",
    transitions := [{ event := ["w"], target := ["h1", "hq"] }] },
  { id := "x2", parent := some "r1" },
  { id := "r2", kind := .compound, parent := some "a", initial := ["q1"] },
  { id := "hq", kind := .history .shallow, parent := some "r2",
    defaultTransition := some { target := ["q2"] } },
  { id := "q1", parent := some "r2" },
  { id := "q2", parent := some "r2" }]

#guard nested.wf
#guard active nested (runEvents nested [] ["go"]) == ["P", "a", "r1", "x2", "r2", "q2"]
#guard active nested (runEvents nested [] ["go", "out", "go"]) ==
  ["P", "a", "r1", "x2", "r2", "q2"]

-- The same two named by `P`'s initial list, at the first entry.
def nestedInitial : Chart := build ["P"] [
  { id := "P", kind := .compound, initial := ["h1", "hq"] },
  { id := "h1", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["x2"] } },
  { id := "a", kind := .parallel, parent := some "P" },
  { id := "r1", kind := .compound, parent := some "a", initial := ["x1"] },
  { id := "x1", parent := some "r1" },
  { id := "x2", parent := some "r1" },
  { id := "r2", kind := .compound, parent := some "a", initial := ["q1"] },
  { id := "hq", kind := .history .shallow, parent := some "r2",
    defaultTransition := some { target := ["q2"] } },
  { id := "q1", parent := some "r2" },
  { id := "q2", parent := some "r2" }]

#guard nestedInitial.wf
#guard active nestedInitial (runEvents nestedInitial [] []) == ["P", "a", "r1", "x2", "r2", "q2"]

-- From inside `P` the two records can disagree: `u` exits the parallel state
-- `a` and records `q1` for `hq` while `P`, never exited since, keeps the
-- record of its last exit, which holds `q2`. Then `w` restores both, and
-- `r2` holds two children. `resolve` refuses the row `w` for this reason;
-- the model, which reads only `Chart.WF`, runs it.
def nestedInside : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["go"], target := ["h1", "hq"] }] },
  { id := "P", kind := .compound,
    transitions := [{ event := ["out"], target := ["o"] }] },
  { id := "h1", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["x2"] } },
  { id := "a", kind := .parallel, parent := some "P" },
  { id := "r1", kind := .compound, parent := some "a", initial := ["x1"] },
  { id := "x1", parent := some "r1",
    transitions := [{ event := ["w"], target := ["h1", "hq"] }] },
  { id := "x2", parent := some "r1",
    transitions := [{ event := ["n"], target := ["x1"] }] },
  { id := "r2", kind := .compound, parent := some "a", initial := ["q1"] },
  { id := "hq", kind := .history .shallow, parent := some "r2",
    defaultTransition := some { target := ["q2"] } },
  { id := "q1", parent := some "r2",
    transitions := [{ event := ["u"], target := ["x2"] }] },
  { id := "q2", parent := some "r2",
    transitions := [{ event := ["m"], target := ["q1"] }] }]

#guard nestedInside.wf
#guard active nestedInside (runEvents nestedInside [] ["go", "out", "go", "n", "m", "u", "n", "w"]) ==
  ["P", "a", "r1", "x2", "r2", "q1", "q2"]

/-! ## The closure -/

def orphan : Chart := build ["a"] [
  { id := "a", transitions := [{ event := ["go"], target := ["h"] }] },
  { id := "P", kind := .compound, initial := ["h"] },
  { id := "h", kind := .history .shallow, parent := some "P" },
  { id := "p1", parent := some "P" },
  { id := "p2", parent := some "P" },
  { id := "lost" }]

#guard orphan.wf
-- `p1` is the substitution for the bare history state the initial names;
-- `p2` and `lost` are unreachable.
#guard orphan.ids orphan.unreachable == ["p2", "lost"]
#guard orphan.ids (orphan.closure) == ["a", "P", "h", "p1"]
#guard active orphan (runEvents orphan [] ["go"]) == ["P", "p1"]

/-! ## Legal configurations -/

-- `Chart.WF` checks a target list only on its states that are not history
-- states. The chart's initial list names `B` and the history state `H`,
-- whose default enters `A`: the first entry leaves the compound state `P`
-- with two children. `Chart.HistorySeparated` refuses the list, since `H`
-- stands for `P`, which holds `B`.
def besideDefault : Chart := build ["B", "H"] [
  { id := "P", kind := .compound },
  { id := "A", parent := some "P" },
  { id := "B", parent := some "P" },
  { id := "H", kind := .history .shallow, parent := some "P",
    defaultTransition := some { target := ["A"] } }]

#guard besideDefault.wf
#guard !besideDefault.historySeparated
#guard active besideDefault besideDefault.firstEntry == ["P", "A", "B"]
#guard !besideDefault.legal besideDefault.firstEntry.config

-- That configuration is the first `Chart.Reaches` records, so the
-- legal-configuration theorem does not hold under `Chart.WF` alone:
-- `Chart.reaches_legal` needs `Chart.HistorySeparated`.
example : besideDefault.Reaches besideDefault.firstEntry.pair := .first

-- `nestedInside` reaches a configuration in which `r2` holds two children;
-- its row `w` names history states of nested parents from inside the outer
-- one, which `Chart.HistorySeparated` refuses.
#guard !nestedInside.historySeparated
#guard !nestedInside.legal
  (runEvents nestedInside [] ["go", "out", "go", "n", "m", "u", "n", "w"]).config

-- The charts above that are `Chart.HistorySeparated` reach legal
-- configurations, including those that name two history states of one parent
-- together.
#guard [belowDomain, twoDefaults, nestedDone, records, recordsOutside, oneRegion, soleChild,
    twoRegions ["h1", "h2"], twoRegions ["h2", "h1"] true, chain, orphan].all fun c =>
  c.wf && c.historySeparated

-- A history state beside a state each of its records holds
-- (`Chart.beside`): `besideRegion`, a deep history state beside an atomic
-- region below its parent's one child; a shallow history state beside the
-- one child of its compound parent, here a compound state; and a shallow
-- history state beside a region of its parallel parent.
def besideChild : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["go"], target := ["h", "s"] }] },
  { id := "c", kind := .compound, transitions := [{ event := ["out"], target := ["o"] }] },
  { id := "h", kind := .history .shallow, parent := some "c" },
  { id := "s", kind := .compound, parent := some "c" },
  { id := "s1", parent := some "s", transitions := [{ event := ["n"], target := ["s2"] }] },
  { id := "s2", parent := some "s" }]

def besideRegionShallow : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["go"], target := ["hp", "r2"] }] },
  { id := "Q", kind := .parallel, transitions := [{ event := ["out"], target := ["o"] }] },
  { id := "hp", kind := .history .shallow, parent := some "Q" },
  { id := "r1", kind := .compound, parent := some "Q" },
  { id := "x1", parent := some "r1", transitions := [{ event := ["n"], target := ["x2"] }] },
  { id := "x2", parent := some "r1" },
  { id := "r2", parent := some "Q" }]

#guard [besideRegion, besideChild, besideRegionShallow].all fun c =>
  c.wf && c.historySeparated
#guard (runEvents besideRegion [] ["go"]).config |> besideRegion.legal
#guard active besideChild (runEvents besideChild [] ["go", "n", "out", "go"]) == ["c", "s", "s1"]
#guard active besideRegionShallow (runEvents besideRegionShallow [] ["go", "n", "out", "go"]) ==
  ["Q", "r1", "x1", "r2"]

-- Beside a child of a compound parent that has another child, a record can
-- hold the other child: `Chart.beside` refuses the list, and the run leaves
-- `c` with two children.
def besideOther : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["go"], target := ["h", "s"] }] },
  { id := "c", kind := .compound, transitions := [{ event := ["out"], target := ["o"] }] },
  { id := "h", kind := .history .shallow, parent := some "c" },
  { id := "s", parent := some "c", transitions := [{ event := ["n"], target := ["t"] }] },
  { id := "t", parent := some "c" }]

#guard besideOther.wf
#guard !besideOther.historySeparated
#guard !besideOther.legal (runEvents besideOther [] ["go", "n", "out", "go"]).config

-- History states of nested parents (`Chart.nestPair`), named by an initial
-- list (`nestedInitial`) or by a row from outside the outer parent: such a
-- row exits the outer parent whenever it is active, and every exit of it
-- records both from one configuration. `nestedOutside` is `nestedInside`
-- without the row `w` from inside `P`; its run takes the same steps, then
-- leaves `P` and comes back through both records.
def nestedOutside : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["go"], target := ["h1", "hq"] }] },
  { id := "P", kind := .compound,
    transitions := [{ event := ["out"], target := ["o"] }] },
  { id := "h1", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["x2"] } },
  { id := "a", kind := .parallel, parent := some "P" },
  { id := "r1", kind := .compound, parent := some "a", initial := ["x1"] },
  { id := "x1", parent := some "r1" },
  { id := "x2", parent := some "r1",
    transitions := [{ event := ["n"], target := ["x1"] }] },
  { id := "r2", kind := .compound, parent := some "a", initial := ["q1"] },
  { id := "hq", kind := .history .shallow, parent := some "r2",
    defaultTransition := some { target := ["q2"] } },
  { id := "q1", parent := some "r2",
    transitions := [{ event := ["u"], target := ["x2"] }] },
  { id := "q2", parent := some "r2",
    transitions := [{ event := ["m"], target := ["q1"] }] }]

#guard [nestedInitial, nestedOutside].all fun c => c.wf && c.historySeparated
#guard (runEvents nestedInitial [] []).config |> nestedInitial.legal
#guard active nestedOutside
    (runEvents nestedOutside [] ["go", "out", "go", "n", "m", "u", "n", "out", "go"]) ==
  ["P", "a", "r1", "x1", "r2", "q1"]

-- Two history states of one parent of different kinds, where every child of
-- the parent is atomic (`Chart.twins`, `Chart.recordsAtomic`): both record
-- the one active child.
def shallowAndDeep : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["go"], target := ["hs", "hd"] }] },
  { id := "P", kind := .compound, transitions := [{ event := ["out"], target := ["o"] }] },
  { id := "hs", kind := .history .shallow, parent := some "P",
    defaultTransition := some { target := ["x1"] } },
  { id := "hd", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["x1"] } },
  { id := "x1", parent := some "P", transitions := [{ event := ["n"], target := ["x2"] }] },
  { id := "x2", parent := some "P" }]

-- Defaults that name history states. `sharedDefault`: `h1` and `h2` of one
-- parent both default to their sibling `h3`. `besideChained`: `h1`, whose
-- default leads through `hq`, beside the region `r`. Both rows leave `P`, so
-- nothing below `P` holds a record unless `h1` does (`Chart.leaves`,
-- `Chart.Idle`).
def sharedDefault : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["go"], target := ["h1", "h2"] }] },
  { id := "P", kind := .compound, transitions := [{ event := ["out"], target := ["o"] }] },
  { id := "h1", kind := .history .shallow, parent := some "P",
    defaultTransition := some { target := ["h3"] } },
  { id := "h2", kind := .history .shallow, parent := some "P",
    defaultTransition := some { target := ["h3"] } },
  { id := "h3", kind := .history .shallow, parent := some "P",
    defaultTransition := some { target := ["x2"] } },
  { id := "x1", parent := some "P", transitions := [{ event := ["n"], target := ["x2"] }] },
  { id := "x2", parent := some "P", transitions := [{ event := ["n"], target := ["x1"] }] }]

def besideChained : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["go"], target := ["h1", "r"] }] },
  { id := "P", kind := .parallel, transitions := [{ event := ["out"], target := ["o"] }] },
  { id := "h1", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["hq", "r"] } },
  { id := "r", parent := some "P" },
  { id := "Q", kind := .compound, parent := some "P" },
  { id := "hq", kind := .history .shallow, parent := some "Q",
    defaultTransition := some { target := ["q2"] } },
  { id := "q1", parent := some "Q" },
  { id := "q2", parent := some "Q", transitions := [{ event := ["n"], target := ["q1"] }] }]

-- History states of nested parents, named by the default of `h0`
-- (`nestedByDefault`), and by a row from inside the outer parent, a parallel
-- state that the row leaves whatever it enters (`nestedFromInside`).
def nestedByDefault : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["go"], target := ["P"] }] },
  { id := "P", kind := .parallel },
  { id := "h0", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["h1", "hq"] } },
  { id := "a", kind := .parallel, parent := some "P",
    transitions := [{ event := ["out"], target := ["o"] }, { event := ["w"], target := ["h0"] }] },
  { id := "h1", kind := .history .deep, parent := some "a",
    defaultTransition := some { target := ["q1"] } },
  { id := "r", parent := some "a" },
  { id := "Q", kind := .compound, parent := some "a" },
  { id := "hq", kind := .history .shallow, parent := some "Q",
    defaultTransition := some { target := ["q1"] } },
  { id := "q1", parent := some "Q", transitions := [{ event := ["n"], target := ["q2"] }] },
  { id := "q2", parent := some "Q" }]

def nestedFromInside : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["go"], target := ["P"] }] },
  { id := "P", kind := .parallel, transitions := [{ event := ["out"], target := ["o"] }] },
  { id := "h1", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["r", "q1"] } },
  { id := "r", parent := some "P", transitions := [{ event := ["w"], target := ["h1", "hq"] }] },
  { id := "Q", kind := .compound, parent := some "P" },
  { id := "hq", kind := .history .shallow, parent := some "Q",
    defaultTransition := some { target := ["q1"] } },
  { id := "q1", parent := some "Q", transitions := [{ event := ["n"], target := ["q2"] }] },
  { id := "q2", parent := some "Q" }]

#guard [shallowAndDeep, sharedDefault, besideChained, nestedByDefault, nestedFromInside].all
  fun c => c.wf && c.historySeparated
#guard active shallowAndDeep (runEvents shallowAndDeep [] ["go", "n", "out", "go"]) == ["P", "x2"]
#guard active sharedDefault (runEvents sharedDefault [] ["go"]) == ["P", "x2"]
#guard active sharedDefault (runEvents sharedDefault [] ["go", "n", "out", "go"]) == ["P", "x1"]
#guard active besideChained (runEvents besideChained [] ["go"]) == ["P", "r", "Q", "q2"]
#guard active besideChained (runEvents besideChained [] ["go", "n", "out", "go"]) ==
  ["P", "r", "Q", "q1"]
#guard active nestedByDefault (runEvents nestedByDefault [] ["go", "n", "w"]) ==
  ["P", "a", "r", "Q", "q2"]
#guard active nestedFromInside (runEvents nestedFromInside [] ["go", "n", "w"]) ==
  ["P", "r", "Q", "q2"]

-- Rows that exit the parent of each history state they name, active whenever
-- the source is (`Chart.exits`): the exit writes the records the entry reads,
-- from the configuration the row is taken in, so no default is read.
-- `exitedTwins`: two history states of one parent whose defaults name
-- different children. `exitedBeside`: a history state beside the source `s`,
-- a child of a parent that has another child; from outside, as in
-- `besideOther`, the list is refused. `exitedNested`: history states of
-- nested parents whose defaults name different children.
def exitedTwins : Chart := build ["P"] [
  { id := "P", kind := .compound, transitions := [{ event := ["w"], target := ["h1", "h2"] }] },
  { id := "h1", kind := .history .shallow, parent := some "P",
    defaultTransition := some { target := ["x1"] } },
  { id := "h2", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["x2"] } },
  { id := "x1", parent := some "P", transitions := [{ event := ["n"], target := ["x2"] }] },
  { id := "x2", parent := some "P" }]

def exitedBeside : Chart := build ["P"] [
  { id := "P", kind := .parallel },
  { id := "c", kind := .compound, parent := some "P", initial := ["s"] },
  { id := "h", kind := .history .shallow, parent := some "c",
    defaultTransition := some { target := ["t"] } },
  { id := "s", parent := some "c",
    transitions := [{ event := ["w"], target := ["h", "s", "r2"] }] },
  { id := "t", parent := some "c" },
  { id := "r", kind := .compound, parent := some "P", initial := ["r1"] },
  { id := "r1", parent := some "r" },
  { id := "r2", parent := some "r" }]

def exitedNested : Chart := build ["P"] [
  { id := "P", kind := .parallel },
  { id := "h1", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["q1"] } },
  { id := "r", parent := some "P", transitions := [{ event := ["w"], target := ["h1", "hq"] }] },
  { id := "Q", kind := .compound, parent := some "P" },
  { id := "hq", kind := .history .shallow, parent := some "Q",
    defaultTransition := some { target := ["q2"] } },
  { id := "q1", parent := some "Q", transitions := [{ event := ["n"], target := ["q2"] }] },
  { id := "q2", parent := some "Q" }]

-- `exitedWhole` is `pinnedDefault` below with a default that names a state of
-- each region: neither a record of `h1` nor its default fits inside `Q`
-- (`Chart.recordFits`, `Chart.defaultFits`), so `w` exits `P`.
def exitedWhole : Chart := build ["P"] [
  { id := "P", kind := .parallel },
  { id := "h1", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["q2", "b"] } },
  { id := "Q", kind := .compound, parent := some "P", initial := ["q1"] },
  { id := "q1", parent := some "Q", transitions := [{ event := ["w"], target := ["h1", "q1"] }] },
  { id := "q2", parent := some "Q" },
  { id := "b", parent := some "P" }]

-- `exitedChoice`: the shallow history state `hc` of `c` could record the
-- compound state `d`, and beside `h1`, whose records are atomic, that would
-- refuse the list; but `w` is taken in `s`, so `hc` records `s`
-- (`Chart.recordsAtomicFrom`).
def exitedChoice : Chart := build ["P"] [
  { id := "P", kind := .parallel },
  { id := "h1", kind := .history .deep, parent := some "P" },
  { id := "c", kind := .compound, parent := some "P", initial := ["s"] },
  { id := "hc", kind := .history .shallow, parent := some "c" },
  { id := "s", parent := some "c", transitions := [{ event := ["w"], target := ["h1", "hc"] }] },
  { id := "d", kind := .compound, parent := some "c" },
  { id := "e", parent := some "d" },
  { id := "b", parent := some "P" }]

#guard active exitedChoice (runEvents exitedChoice [] ["w"]) == ["P", "c", "s", "b"]
#guard [exitedTwins, exitedBeside, exitedNested, exitedWhole, exitedChoice].all fun c =>
  c.wf && c.historySeparated
#guard active exitedWhole (runEvents exitedWhole [] ["w"]) == ["P", "Q", "q1", "b"]
#guard active exitedTwins (runEvents exitedTwins [] ["n", "w"]) == ["P", "x2"]
#guard active exitedBeside (runEvents exitedBeside [] ["w"]) == ["P", "c", "s", "r", "r2"]
#guard active exitedNested (runEvents exitedNested [] ["w"]) == ["P", "r", "Q", "q1"]
#guard active exitedNested (runEvents exitedNested [] ["n", "w"]) == ["P", "r", "Q", "q2"]

-- Rows that may leave the outer parent active stay refused. `nested`'s row `w`
-- is the row that makes `nestedInside` illegal. In `keptForSome`, `w`
-- names the deep history states of `c` and of its one child `P` from
-- inside `P`: `re` leaves and enters `P` while `c` stays active, so the
-- record of `hP` changes and that of `hc` does not, and `w`, whose domain
-- is then `P`, enters `p2` from `hc` and `p1` from `hP`. `resolve` refuses
-- the row `w` of each of the three.
def keptForSome : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["go"], target := ["c"] },
    { event := ["in"], target := ["hc"] }] },
  { id := "c", kind := .compound, transitions := [{ event := ["out"], target := ["o"] }] },
  { id := "hc", kind := .history .deep, parent := some "c",
    defaultTransition := some { target := ["p1"] } },
  { id := "P", kind := .compound, parent := some "c" },
  { id := "hP", kind := .history .deep, parent := some "P" },
  { id := "p1", parent := some "P", transitions := [{ event := ["m"], target := ["p2"] },
    { event := ["re"], target := ["P"] }, { event := ["w"], target := ["hc", "hP"] }] },
  { id := "p2", parent := some "P", transitions := [{ event := ["n"], target := ["p1"] }] }]

#guard [nested, nestedInside, keptForSome].all fun c => c.wf && !c.historySeparated
#guard !keptForSome.legal
  (runEvents keptForSome [] ["go", "m", "out", "in", "n", "re", "w"]).config

-- Five charts `resolve` accepts whose runs reach a configuration that is
-- not legal, for the kinds of list `Chart.HistorySeparated` still refuses:
-- each is a row from inside the parent of a history state it names, which may
-- leave the parent active. None is `Chart.HistorySeparated`.
--
-- `pinnedDefault`, a history state beside a state: `w` names the deep
-- history state `h1` of the parallel state `P` beside `q1`. With `h1`
-- standing for `P` the domain would lie above `P`, and the exit would give
-- `h1` a record that holds `q1`. But on the first entry `h1` holds nothing:
-- its default names `hq`, whose default names `q2`, the domain of the
-- targets `q2` and `q1` is `Q`, and `Q` is left with two children.
--
-- `keptDefault`, two history states of one parent: `w` names two deep
-- history states of `P` from inside it: `re` leaves and enters `Q` while
-- `P` stays active, so `hq` records `q1`, and `w` enters `q1` from `h1`'s
-- default through `hq` and `q2` from `h2`'s default.
--
-- `nestedKept`, history states of nested parents named by a row: the first
-- `w` finds neither `h1` of `P` nor `hq` of `Q` holding a record, and enters
-- `q2` from the default of `h1` and `q1` from the default entry of `Q`,
-- which `hq` takes since it writes none. The domain is `Q`, so `P` is not
-- left.
--
-- `nestedDefault`, history states of nested parents named by a default: `w`
-- names `h0` of `W` alone, whose default names `h1` of `P` and `hq` of `Q`.
-- `out` records `q1` for both. After `back`, `re` leaves and enters `Q`
-- alone, from `q2`, so `hq` records `q2` and `h1` keeps `q1`. `W` was never
-- left, so `w` takes the default of `h0` and restores both.
--
-- `singleRegion`: `P` is parallel with one region, so a record of `h1` can lie
-- inside `Q` (`Chart.recordFits`). `out` records `q1` for `h1`; after `in`,
-- `re` leaves and enters `Q` alone, from `q2`, so `hq` records `q2`. The
-- domain of `w` is then `Q`, and `P`, which stays active, keeps its record.
def pinnedDefault : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["go"], target := ["P"] }] },
  { id := "P", kind := .parallel },
  { id := "h1", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["hq"] } },
  { id := "Q", kind := .compound, parent := some "P", initial := ["q1"] },
  { id := "hq", kind := .history .shallow, parent := some "Q",
    defaultTransition := some { target := ["q2"] } },
  { id := "q1", parent := some "Q", transitions := [{ event := ["w"], target := ["h1", "q1"] }] },
  { id := "q2", parent := some "Q" },
  { id := "b", parent := some "P" }]

def keptDefault : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["go"], target := ["P"] }] },
  { id := "P", kind := .compound, initial := ["Q"] },
  { id := "h1", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["hq"] } },
  { id := "h2", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["q2"] } },
  { id := "Q", kind := .compound, parent := some "P", initial := ["q1"] },
  { id := "hq", kind := .history .shallow, parent := some "Q",
    defaultTransition := some { target := ["q2"] } },
  { id := "q1", parent := some "Q",
    transitions := [{ event := ["re"], target := ["Q"] }, { event := ["n"], target := ["q2"] }] },
  { id := "q2", parent := some "Q", transitions := [{ event := ["w"], target := ["h1", "h2"] }] }]

def nestedKept : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["go"], target := ["P"] }] },
  { id := "P", kind := .parallel },
  { id := "h1", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["q2"] } },
  { id := "Q", kind := .compound, parent := some "P", initial := ["q1"] },
  { id := "hq", kind := .history .deep, parent := some "Q" },
  { id := "q1", parent := some "Q", transitions := [{ event := ["n"], target := ["q2"] }] },
  { id := "q2", parent := some "Q",
    transitions := [{ event := ["w"], target := ["h1", "hq"] }] }]

def nestedDefault : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["go"], target := ["P"] }] },
  { id := "W", kind := .compound, initial := ["P"] },
  { id := "h0", kind := .history .deep, parent := some "W",
    defaultTransition := some { target := ["h1", "hq"] } },
  { id := "P", kind := .compound, parent := some "W", initial := ["Q"],
    transitions := [{ event := ["out"], target := ["v"] }] },
  { id := "h1", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["q2"] } },
  { id := "Q", kind := .compound, parent := some "P", initial := ["q1"] },
  { id := "hq", kind := .history .shallow, parent := some "Q",
    defaultTransition := some { target := ["q2"] } },
  { id := "q1", parent := some "Q",
    transitions := [{ event := ["m"], target := ["q2"] }, { event := ["w"], target := ["h0"] }] },
  { id := "q2", parent := some "Q", transitions := [{ event := ["re"], target := ["Q"] }] },
  { id := "v", parent := some "W", transitions := [{ event := ["back"], target := ["P"] }] }]

def singleRegion : Chart := build ["P"] [
  { id := "o", transitions := [{ event := ["in"], target := ["P"] }] },
  { id := "P", kind := .parallel, transitions := [{ event := ["out"], target := ["o"] }] },
  { id := "h1", kind := .history .deep, parent := some "P" },
  { id := "R", kind := .compound, parent := some "P", initial := ["Q"] },
  { id := "Q", kind := .compound, parent := some "R", initial := ["q1"] },
  { id := "hq", kind := .history .deep, parent := some "Q" },
  { id := "q1", parent := some "Q", transitions := [{ event := ["m"], target := ["q2"] },
    { event := ["w"], target := ["h1", "hq"] }] },
  { id := "q2", parent := some "Q", transitions := [{ event := ["re"], target := ["Q"] }] }]

#guard singleRegion.wf && !singleRegion.historySeparated
#guard active singleRegion (runEvents singleRegion [] ["out", "in", "m", "re", "w"]) ==
  ["P", "R", "Q", "q1", "q2"]
#guard !singleRegion.legal (runEvents singleRegion [] ["out", "in", "m", "re", "w"]).config
#guard [pinnedDefault, keptDefault, nestedKept, nestedDefault].all fun c =>
  c.wf && !c.historySeparated
#guard !pinnedDefault.legal (runEvents pinnedDefault [] ["go", "w"]).config
#guard !keptDefault.legal (runEvents keptDefault [] ["go", "re", "n", "w"]).config
#guard active nestedKept (runEvents nestedKept [] ["go", "n", "w"]) == ["P", "Q", "q1", "q2"]
#guard !nestedKept.legal (runEvents nestedKept [] ["go", "n", "w"]).config
#guard active nestedDefault
  (runEvents nestedDefault [] ["go", "out", "back", "m", "re", "w"]) == ["W", "P", "Q", "q1", "q2"]
#guard !nestedDefault.legal
  (runEvents nestedDefault [] ["go", "out", "back", "m", "re", "w"]).config
#guard (runEvents twoDefaults [] ["go"]).config |> twoDefaults.legal
#guard (runEvents soleChild [] ["go"]).config |> soleChild.legal
#guard [false, true].all fun swapped =>
  (twoRegions ["h1", "h2"] swapped).legal
    (runEvents (twoRegions ["h1", "h2"] swapped) [] ["go", "n", "out", "go"]).config
#guard (runEvents belowDomain [] ["go", "again"]).config |> belowDomain.legal

/-! ## Parts cut out of a chart

A chart for each kind of fault that no part shows, and for a fault a part
shows and the whole chart does not have. "Cutting a part out" in `README.md`
says what each stands for. Each chart is explored: every pair its runs reach
with the events its transitions name. -/

/-- Every state with a subtree smaller than the chart, history states apart:
the parts that can be cut out. -/
def partsOf (c : Chart) : List (String × Chart) :=
  ((List.range c.size).filter (fun q => !c.isHistory q && c.span q < c.size)).map
    (fun q => ((c.st q).id, c.cut q "away"))

/-- The events the transitions of the chart name. -/
def named (c : Chart) : List String :=
  (c.transitions.toList.flatMap (·.descriptors)).filterMap fun d =>
    match d with
    | .pfx p => some p
    | .any => none

/-- What `next` leads to from the pairs `found`, in at most `fuel` rounds. -/
def explore (next : Pair → List Pair) : Nat → List Pair → List Pair
  | 0, found => found
  | fuel + 1, found =>
    let more := (found.flatMap next).foldl
      (fun acc p => if acc.contains p then acc else acc ++ [p]) found
    if more.length == found.length then found else explore next fuel more

/-- The pairs the microsteps of the chart lead to, for any event it names. -/
def reached (c : Chart) : List Pair :=
  explore (fun p => (none :: (named c).map some).map (fun e => c.advance p ([], e))) 64
    [c.firstEntry.pair]

/-- Whether some pair reached is not legal. -/
def goesIllegal (c : Chart) : Bool := (reached c).any (fun p => !c.legal p.config)

/-- Whether some pair reached holds the state `id`. -/
def visits (c : Chart) (id : String) : Bool :=
  (reached c).any (fun p => (c.ids p.config).contains id)

/-- The part `id` of the chart. -/
def part (c : Chart) (id : String) : Chart :=
  match c.find? id with
  | some q => c.cut q "away"
  | none => c

/-- An illegal entry by a transition from outside: `go` enters `B` and `H`,
whose default enters `A`. The part `P` is legal in every run of its own. -/
def enteredFromOutside : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["go"], target := ["B", "H"] }] },
  { id := "P", kind := .compound },
  { id := "A", parent := some "P" },
  { id := "B", parent := some "P" },
  { id := "H", kind := .history .shallow, parent := some "P",
    defaultTransition := some { target := ["A"] } }]

#guard goesIllegal enteredFromOutside
#guard (partsOf enteredFromOutside).all fun (_, c) => !goesIllegal c

/-- A macrostep that never ends: the regions `A` and `B` answer each other's
events. -/
def answering : Chart := build ["W"] [
  { id := "W", kind := .parallel },
  { id := "A", kind := .compound, parent := some "W" },
  { id := "a", parent := some "A", transitions := [{ event := ["x"], raise := ["y"] }] },
  { id := "B", kind := .compound, parent := some "W" },
  { id := "b", parent := some "B", transitions := [{ event := ["y"], raise := ["x"] }] }]

/-- Whether some event from a pair reached makes a macrostep that hits the
bound. -/
def loops (c : Chart) : Bool :=
  (reached c).any fun p => (named c).any fun e => (c.step [] 64 p e).livelock

#guard loops answering
#guard (partsOf answering).all fun (_, c) => !loops c

/-- Two regions that wait for each other: `ok` and `ready` come from the
chart alone, and neither region starts. -/
def waiting : Chart := build ["W"] [
  { id := "W", kind := .parallel },
  { id := "A", kind := .compound, parent := some "W" },
  { id := "a1", parent := some "A",
    transitions := [{ event := ["ok"], target := ["a2"], raise := ["ready"] }] },
  { id := "a2", parent := some "A" },
  { id := "B", kind := .compound, parent := some "W" },
  { id := "b1", parent := some "B",
    transitions := [{ event := ["ready"], target := ["b2"], raise := ["ok"] }] },
  { id := "b2", parent := some "B" }]

/-- The pairs the macrosteps lead to when the events the chart raises itself
never come from outside. -/
def closedRuns (c : Chart) : List Pair :=
  let outside := (named c).filter (fun e => !c.raised.contains e)
  explore (fun p => outside.map (fun e => (c.step [] 64 p e).pair)) 64 [(c.start [] 64).pair]

def visitsClosed (c : Chart) (id : String) : Bool :=
  (closedRuns c).any (fun p => (c.ids p.config).contains id)

#guard !visitsClosed waiting "a2" && !visitsClosed waiting "b2"
#guard visitsClosed (part waiting "A") "a2" && visitsClosed (part waiting "B") "b2"

/-- A step that never happens: `e` takes `a` out of `W`, which preempts the
transition of `b` for the same event, so `b2` is never entered. In the part
`B` it is. -/
def preempted : Chart := build ["W"] [
  { id := "W", kind := .parallel },
  { id := "A", kind := .compound, parent := some "W" },
  { id := "a", parent := some "A", transitions := [{ event := ["e"], target := ["o"] }] },
  { id := "B", kind := .compound, parent := some "W" },
  { id := "b", parent := some "B", transitions := [{ event := ["e"], target := ["b2"] }] },
  { id := "b2", parent := some "B" },
  { id := "o" }]

#guard !visits preempted "b2" && visits (part preempted "B") "b2"

/-- A state the chart never enters: `P` is a fine part, and nothing leads to
it. -/
def neverEntered : Chart := build ["o"] [
  { id := "o" },
  { id := "P", kind := .compound },
  { id := "a", parent := some "P", transitions := [{ event := ["e"], target := ["b"] }] },
  { id := "b", parent := some "P" }]

#guard !visits neverEntered "P" && !visits neverEntered "b"
#guard visits (part neverEntered "P") "P" && visits (part neverEntered "P") "b"

/-- A record of an earlier stay: `P` is left from `b` and entered again at
`a`, and `resume` then goes to `b` without `go`. In the part `P` alone
nothing is ever recorded, and `resume` goes to `d`. -/
def resumed : Chart := build ["P"] [
  { id := "o", transitions := [{ event := ["back"], target := ["P"] }] },
  { id := "P", kind := .compound, initial := ["a"] },
  { id := "H", kind := .history .shallow, parent := some "P",
    defaultTransition := some { target := ["d"] } },
  { id := "a", parent := some "P", transitions :=
    [{ event := ["go"], target := ["b"] }, { event := ["resume"], target := ["H"] }] },
  { id := "b", parent := some "P", transitions := [{ event := ["leave"], target := ["o"] }] },
  { id := "d", parent := some "P" }]

/-- Whether `resume` leads from `a` to `b`. -/
def skips (c : Chart) : Bool :=
  (reached c).any fun p => (c.ids p.config).contains "a" &&
    (c.ids (c.advance p ([], some "resume")).config).contains "b"

#guard skips resumed
#guard (partsOf resumed).all fun (_, c) => !skips c

/-- A fault of a part that the whole chart does not have: the initial list of
`P` enters two children of `P`, and the chart enters `P` at `A` alone. -/
def neverByDefault : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["go"], target := ["A"] }] },
  { id := "P", kind := .compound, initial := ["B", "H"] },
  { id := "A", parent := some "P" },
  { id := "B", parent := some "P" },
  { id := "H", kind := .history .shallow, parent := some "P",
    defaultTransition := some { target := ["A"] } }]

#guard !goesIllegal neverByDefault && goesIllegal (part neverByDefault "P")

-- Every part of these charts and of those above is well formed, as
-- `Chart.cut_wf` says, and no larger than the chart.
#guard [enteredFromOutside, answering, waiting, preempted, neverEntered, resumed, neverByDefault,
    belowDomain, pinnedDefault, nestedDefault].all fun c =>
  c.wf && (partsOf c).all fun (_, p) => p.wf && p.size ≤ c.size

-- A transition that leaves the part goes to the new final state, and one
-- that stays keeps its target.
#guard visits (part resumed "P") "away" && visits (part resumed "P") "b"

/-! ## The graph -/

/-- One event moves both regions of `P`. -/
def twoAtOnce : Chart := build ["P"] [
  { id := "P", kind := .parallel },
  { id := "R", kind := .compound, parent := some "P" },
  { id := "r1", parent := some "R", transitions := [{ event := ["e"], target := ["r2"] }] },
  { id := "r2", parent := some "R" },
  { id := "S", kind := .compound, parent := some "P" },
  { id := "s1", parent := some "S", transitions := [{ event := ["e"], target := ["s2"] }] },
  { id := "s2", parent := some "S" }]

#guard twoAtOnce.wf && twoAtOnce.historySeparated
-- The microstep of `e` is a walk of two edges, 0 to 1 to 3, and no edge.
#guard (twoAtOnce.graph 9).nodes.map (fun p => twoAtOnce.ids p.config) ==
  [["P", "R", "r1", "S", "s1"], ["P", "R", "r2", "S", "s1"], ["P", "R", "r1", "S", "s2"],
    ["P", "R", "r2", "S", "s2"]]
#guard (twoAtOnce.graph 9).edges == [⟨0, 1, 0⟩, ⟨0, 2, 1⟩, ⟨1, 3, 1⟩, ⟨2, 3, 0⟩]
#guard active twoAtOnce (runEvents twoAtOnce [] ["e"]) == ["P", "R", "r2", "S", "s2"]
-- With room for three nodes the search stops at the fourth.
#guard (twoAtOnce.graph 9).complete && !(twoAtOnce.graph 3).complete

/-- One event leaves `P` from its first region and takes a transition
without a target in its second. -/
def leavesFirst : Chart := build ["P"] [
  { id := "P", kind := .parallel },
  { id := "r", parent := some "P", transitions := [{ event := ["e"], target := ["out"] }] },
  { id := "s", parent := some "P", transitions := [{ event := ["e"], raise := ["x"] }] },
  { id := "out" }]

#guard leavesFirst.wf && leavesFirst.historySeparated
-- The microstep takes both, the one that leaves first. In that order the
-- edges are no walk, since `s` is not active in `out`: the walk takes the
-- transition without a target first.
#guard leavesFirst.select [] leavesFirst.firstEntry.config [] (some "e") == [0, 1]
#guard leavesFirst.oneByOne [0, 1] == [1, 0]
#guard (leavesFirst.graph 9).edges == [⟨0, 1, 0⟩, ⟨0, 0, 1⟩]

/-- Whether the search that takes every move ends within 99 nodes and finds
legal nodes only, as `Chart.reaches_legal_of_graph` asks. -/
def provedLegal (c : Chart) : Bool :=
  (c.graph 99).complete && (c.graph 99).nodes.all (fun p => c.legal p.config)

-- The graph proves the runs of two charts legal that `HistorySeparated`
-- refuses, and of none of the charts above whose runs reach an illegal
-- configuration.
#guard [nested, neverByDefault].all (fun c => c.wf && !c.historySeparated && provedLegal c)
#guard [nestedInside, besideDefault, besideOther, keptForSome, pinnedDefault, keptDefault,
  nestedKept, nestedDefault, enteredFromOutside].all
  (fun c => c.wf && (c.graph 99).complete && !provedLegal c)
-- The crate's search leaves the illegal nodes out, and finds nothing when the
-- first entry is illegal.
#guard (pinnedDefault.graph 99).nodes.length == 3 &&
  (pinnedDefault.legalGraph 99).nodes.length == 2
#guard besideDefault.legalGraph 99 == { nodes := [] }
#guard twoAtOnce.legalGraph 9 == twoAtOnce.graph 9

/-- `o` enters `B` past the default entry of `P`. The validator's closure
holds `A`, the default of a state it holds, and the search never finds it
active. -/
def pastDefault : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["e"], target := ["B"] }] },
  { id := "P", kind := .compound, initial := ["A"] },
  { id := "A", parent := some "P" },
  { id := "B", parent := some "P" }]

#guard pastDefault.wf && (pastDefault.legalGraph 9).complete
#guard pastDefault.ids (pastDefault.neverActive 9) == ["A"] && pastDefault.unreachable == []

/-- The second row of `o` ends in an illegal configuration, and the first,
which takes the same event without a guard, is always taken before it. -/
def shadowed : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["e"], target := ["B"] },
                               { event := ["e"], target := ["H", "B"] }] },
  { id := "P", kind := .compound },
  { id := "H", kind := .history .shallow, parent := some "P",
    defaultTransition := some { target := ["A"] } },
  { id := "A", parent := some "P" },
  { id := "B", parent := some "P" }]

-- The search asks no row for its place, so it finds an illegal node no run
-- reaches: a graph with one proves nothing of the runs.
#guard shadowed.wf && (shadowed.graph 9).complete && !provedLegal shadowed
#guard shadowed.select [] shadowed.firstEntry.config [] (some "e") == [0]

/-! ## The exact condition -/

-- `Chart.runsLegal` admits what the graph proves, and `shadowed`, which it
-- does not, and refuses the charts whose runs go wrong.
#guard [nested, neverByDefault, shadowed].all fun c =>
  c.wf && !c.historySeparated && c.runsLegal
#guard [nestedInside, besideDefault, besideOther, keptForSome, pinnedDefault, keptDefault,
  nestedKept, nestedDefault, singleRegion, enteredFromOutside].all fun c =>
  c.wf && !c.runsLegal

/-! Each part of `Chart.HistorySeparated` for a row that exits the parent of a
history state is needed: a run goes wrong in the chart that drops it.

`besideAway`, the other target is one the source `brings`: `e` exits `P` and
enters what `h` recorded beside `x`, which is no part of `P`.

`besideSelf`, the source `brings` the parent: `o` lies outside `P`.

`besideKept`, the transition `leaves` the parent: `P` stays active, so `h`
holds nothing and its default stands beside `x`.

`besideShallow`, the record holds atomic states only: `h` recorded `Q`, whose
default entry stands beside `q2`.

`besideParent`, the state beside such a record is atomic: `Q` is entered by
default beside the `q2` that `h` recorded.

`besideNamed`, a default that names a history state may lie anywhere: the
default of `h2` leads through `h1` and `hq` to `q2`, so `P` stays active. -/

def besideAway : Chart := build ["P"] [
  { id := "P", kind := .parallel },
  { id := "h", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["b"] } },
  { id := "b", parent := some "P", transitions := [{ event := ["e"], target := ["h", "x"] }] },
  { id := "x" }]

def besideSelf : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["e"], target := ["o", "h"] }] },
  { id := "P", kind := .parallel },
  { id := "h", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["b"] } },
  { id := "b", parent := some "P" }]

def besideKept : Chart := build ["P"] [
  { id := "P", kind := .compound, initial := ["x"] },
  { id := "h", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["y"] } },
  { id := "x", parent := some "P", transitions := [{ event := ["e"], target := ["h", "x"] }] },
  { id := "y", parent := some "P" }]

/-- `e` leaves `P` from `q2` for `h`, a history state of the kind `k`, beside
`other`. -/
def besideRecord (k : HistoryKind) (other : String) : Chart := build ["P"] [
  { id := "P", kind := .parallel },
  { id := "h", kind := .history k, parent := some "P",
    defaultTransition := some { target := ["b"] } },
  { id := "Q", kind := .compound, parent := some "P", initial := ["q1"] },
  { id := "q1", parent := some "Q", transitions := [{ event := ["n"], target := ["q2"] }] },
  { id := "q2", parent := some "Q", transitions := [{ event := ["e"], target := ["h", other] }] },
  { id := "b", parent := some "P" }]

def besideShallow : Chart := besideRecord .shallow "q2"
def besideParent : Chart := besideRecord .deep "Q"

def besideNamed : Chart := build ["P"] [
  { id := "P", kind := .parallel },
  { id := "h1", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["hq"] } },
  { id := "h2", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["h1"] } },
  { id := "Q", kind := .compound, parent := some "P", initial := ["q1"] },
  { id := "hq", kind := .history .shallow, parent := some "Q",
    defaultTransition := some { target := ["q2"] } },
  { id := "q1", parent := some "Q", transitions := [{ event := ["e"], target := ["h2", "q1"] }] },
  { id := "q2", parent := some "Q" },
  { id := "b", parent := some "P" }]

#guard [besideAway, besideSelf, besideKept, besideShallow, besideParent, besideNamed].all fun c =>
  c.wf && !c.historySeparated && !c.runsLegal
-- The record of `h` beside `q2` itself is apart, and admitted.
#guard (besideRecord .deep "q2").historySeparated

/-- A run goes wrong only when one event moves both regions, `A` and `B`, and
the guard of `w` holds. -/
def bothAndGuard : Chart := build ["P"] [
  { id := "P", kind := .parallel },
  { id := "h", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["hb"] } },
  { id := "A", kind := .compound, parent := some "P", initial := ["a1"] },
  { id := "a1", parent := some "A", transitions := [{ event := ["e"], target := ["a2"] }] },
  { id := "a2", parent := some "A", transitions := [{ event := ["e"], target := ["a1"] }] },
  { id := "B", kind := .compound, parent := some "P", initial := ["b1"] },
  { id := "hb", kind := .history .shallow, parent := some "B",
    defaultTransition := some { target := ["b1"] } },
  { id := "b1", parent := some "B", transitions := [{ event := ["e"], target := ["b2"] }] },
  { id := "b2", parent := some "B", transitions := [
    { event := ["e"], target := ["b1"] },
    { event := ["w"], cond := some "g", target := ["h", "b2"] }] }]

/-- Whether the crate accepts the microstep of the event `e` after the run of
`events`. -/
def acceptsNext (c : Chart) (events : List String) (e : String) : Bool :=
  let p := (runEvents c [] events).pair
  c.accepts p (c.select [] p.config p.history (some e))

#guard bothAndGuard.wf && !bothAndGuard.runsLegal
#guard !bothAndGuard.legal (runEvents bothAndGuard ["g"] ["e", "w"]).config
#guard bothAndGuard.legal (runEvents bothAndGuard [] ["e", "w"]).config

/-- `e` replaces `h` by its default, which leads to `Q`, and `hq` by what the
exit of `Q` recorded, `q2`: a state and a state below it, which is no legal
state specification. The entry gives `Q` its default child beside `q2`, and
the crate refuses the microstep. -/
def aboveAnother : Chart := build ["P"] [
  { id := "P", kind := .parallel },
  { id := "h", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["hr"] } },
  { id := "R", kind := .compound, parent := some "P", initial := ["q2"] },
  { id := "hr", kind := .history .deep, parent := some "R",
    defaultTransition := some { target := ["Q"] } },
  { id := "Q", kind := .compound, parent := some "R", initial := ["q1"],
    transitions := [{ event := ["e"], target := ["h", "hq"] }] },
  { id := "hq", kind := .history .deep, parent := some "Q",
    defaultTransition := some { target := ["q1"] } },
  { id := "q1", parent := some "Q" },
  { id := "q2", parent := some "Q" },
  { id := "b", parent := some "P" }]

#guard aboveAnother.wf && !aboveAnother.historySeparated && !aboveAnother.runsLegal
#guard active aboveAnother (runEvents aboveAnother [] ["e"]) == ["P", "R", "Q", "q1", "q2", "b"]
#guard !acceptsNext aboveAnother [] "e"

/-- The transition of `o` without an event is taken before any event comes,
so no run of the interpreter takes `e`, and `Chart.Reaches`, which orders no
events, does. -/
def leftAtOnce : Chart := build ["o"] [
  { id := "o", transitions := [{ target := ["x"] }, { event := ["e"], target := ["H", "B"] }] },
  { id := "P", kind := .compound },
  { id := "H", kind := .history .shallow, parent := some "P",
    defaultTransition := some { target := ["A"] } },
  { id := "A", parent := some "P" },
  { id := "B", parent := some "P" },
  { id := "x" }]

#guard leftAtOnce.wf && !leftAtOnce.runsLegal
#guard active leftAtOnce (runEvents leftAtOnce [] ["e"]) == ["x"]

/-! ## No simple condition is exact -/

/-- The states of `pinnedDefault` a run enters by `trap`: `w` then leads to a
configuration that is not legal, whatever ran before. -/
def trap : List StateDecl := [
  { id := "trap", kind := .parallel },
  { id := "h1", kind := .history .deep, parent := some "trap",
    defaultTransition := some { target := ["hq"] } },
  { id := "Q", kind := .compound, parent := some "trap", initial := ["q1"] },
  { id := "hq", kind := .history .shallow, parent := some "Q",
    defaultTransition := some { target := ["q2"] } },
  { id := "q1", parent := some "Q", transitions := [{ event := ["w"], target := ["h1", "q1"] }] },
  { id := "q2", parent := some "Q" },
  { id := "b", parent := some "trap" }]

/-- A finite automaton over some letters: from the state `0`, `next q x` is
the state after the letter `x`. -/
structure Automaton where
  size : Nat
  next : Nat → String → Nat
  accepts : Nat → Bool

/-- One region for each automaton, all moved by the same letters. `check`
enters the trap when every automaton accepts: the row of an active state that
does not accept has its source below `P`, so it preempts the row of `P`. -/
def inStep (letters : List String) (as : List Automaton) : Chart :=
  let region (i : Nat) (a : Automaton) : List StateDecl :=
    let name (q : Nat) := s!"r{i}s{q}"
    { id := s!"r{i}", kind := .compound, parent := some "P" } ::
      (List.range a.size).map fun q =>
        { id := name q, parent := some s!"r{i}"
          transitions := letters.map (fun x => { event := [x], target := [name (a.next q x)] }) ++
            if a.accepts q then [] else [{ event := ["check"], target := [name q] }] }
  build ["P"] (({ id := "P", kind := .parallel
                  transitions := [{ event := ["check"], target := ["trap"] }] } : StateDecl) ::
    (as.zipIdx.flatMap fun (a, i) => region i a) ++ trap)

/-- Counts the letter `a` modulo `n` and accepts the remainder `r`. -/
def counter (n r : Nat) : Automaton :=
  { size := n, next := fun q x => if x == "a" then (q + 1) % n else q, accepts := (· == r) }

-- Some run goes wrong if and only if some word is accepted by all: a number
-- with these remainders. 5 is 1 modulo 2 and 2 modulo 3; no number is 1
-- modulo 2 and 0 modulo 4.
#guard (inStep ["a"] [counter 2 1, counter 3 2]).wf
#guard !(inStep ["a"] [counter 2 1, counter 3 2]).runsLegal
#guard (inStep ["a"] [counter 2 1, counter 4 0]).runsLegal
#guard let c := inStep ["a"] [counter 2 1, counter 3 2]
  !c.legal (runEvents c [] ["a", "a", "a", "a", "a", "check", "w"]).config &&
    c.legal (runEvents c [] ["a", "a", "a", "a", "check", "w"]).config
#guard (List.range 2).all fun r => (List.range 4).all fun s =>
  (inStep ["a"] [counter 2 r, counter 4 s]).runsLegal == (s % 2 != r)

/-- A machine that reads a queue: `rule q x`, in the state `q` with the
letter `x` taken from the front, is the next state and the letters put at the
back, or none to halt. -/
structure QueueMachine where
  size : Nat
  letters : List String
  rule : Nat → String → Option (Nat × List String)

/-- The machine as a chart whose first macrostep runs it on `word`: the
internal queue is the machine's queue. It enters the trap when the machine
halts, and raises the `w` that springs it. -/
def QueueMachine.chart (m : QueueMachine) (word : List String) : Chart :=
  build ["boot"] (({ id := "boot", transitions := [{ target := ["m0"], raise := word }] } : StateDecl) ::
    (List.range m.size).map (fun q =>
      { id := s!"m{q}", transitions := m.letters.map fun x =>
          match m.rule q x with
          | some (q', out) => { event := [x], target := [s!"m{q'}"], raise := out }
          | none => { event := [x], target := ["trap"], raise := ["w"] } }) ++ trap)

/-- Goes round the word up to its end mark, takes one `a` away in each round
when `takes` holds, and halts when none is left. -/
def rounds (takes : Bool) : QueueMachine :=
  { size := 2, letters := ["a", "end"]
    rule := fun q x => match q, x with
      | 0, "a" => some (1, if takes then [] else ["a"])
      | 0, _ => none
      | _, "a" => some (1, ["a"])
      | _, _ => some (0, ["end"]) }

-- The machine that halts takes its chart to the trap, after as many
-- microsteps as it makes steps. The other keeps every bound busy.
#guard [true, false].all fun t => ((rounds t).chart ["a", "a", "a", "end"]).wf
#guard let c := (rounds true).chart ["a", "a", "a", "end"]
  !c.legal (c.start [] 64).config && !(c.start [] 64).livelock && (c.start [] 9).livelock
#guard let c := (rounds false).chart ["a", "a", "a", "end"]
  [9, 64, 999].all fun bound => (c.start [] bound).livelock && c.legal (c.start [] bound).config

/-! ## The flat lists -/

/-- The active states after the start and after each event of `events`, of
the chart and of the chart read back from its flat lists. -/
def bothRuns (c : Chart) (events : List String) : List (List String) × List (List String) :=
  let seen (c : Chart) := (c.runs [] 9 (events.map ([], ·))).map fun r => c.ids r.config
  (seen c, seen c.flatten.read)

/-- Every kind of state and a default, and nothing the lists drop. -/
def plain : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["go"], target := ["H"] }] },
  { id := "P", kind := .parallel, transitions := [{ event := ["out"], target := ["o"] },
      { event := ["end"], target := ["f"] }] },
  { id := "H", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["a2", "b1"] } },
  { id := "A", kind := .compound, parent := some "P" },
  { id := "a1", parent := some "A", transitions := [{ event := ["e"], target := ["a2"] }] },
  { id := "a2", parent := some "A", transitions := [{ event := ["e"], target := ["a1"] }] },
  { id := "B", kind := .compound, parent := some "P" },
  { id := "b1", parent := some "B", transitions := [{ event := ["e"], target := ["b2"] }] },
  { id := "b2", parent := some "B" },
  { id := "f", kind := .final }]

#guard plain.wf && plain.lossless && plain.flatten.read.wf
#guard (bothRuns plain ["go", "e", "out", "go", "end"]).1 == [["o"], ["P", "A", "a2", "B", "b1"],
  ["P", "A", "a1", "B", "b2"], ["o"], ["P", "A", "a1", "B", "b2"], ["f"]]
#guard (bothRuns plain ["go", "e", "out", "go", "end"]).1 ==
  (bothRuns plain ["go", "e", "out", "go", "end"]).2

/-- One transition with two targets is two rows, and the first is taken
alone. -/
def twoTargets : Chart := build ["o"] [
  { id := "o", transitions := [{ event := ["go"], target := ["a2", "b2"] }] },
  { id := "P", kind := .parallel },
  { id := "A", kind := .compound, parent := some "P" },
  { id := "a1", parent := some "A" },
  { id := "a2", parent := some "A" },
  { id := "B", kind := .compound, parent := some "P" },
  { id := "b1", parent := some "B" },
  { id := "b2", parent := some "B" }]

#guard twoTargets.wf && !twoTargets.lossless
#guard bothRuns twoTargets ["go"] ==
  ([["o"], ["P", "A", "a2", "B", "b2"]], [["o"], ["P", "A", "a2", "B", "b1"]])

/-- The internal transition of `A` stays in `A`. An external one leaves `P`
and enters `B` again. -/
def staysInside : Chart := build ["P"] [
  { id := "P", kind := .parallel },
  { id := "A", kind := .compound, parent := some "P",
    transitions := [{ event := ["e"], target := ["a2"], internal := true }] },
  { id := "a1", parent := some "A" },
  { id := "a2", parent := some "A" },
  { id := "B", kind := .compound, parent := some "P" },
  { id := "b1", parent := some "B", transitions := [{ event := ["go"], target := ["b2"] }] },
  { id := "b2", parent := some "B" }]

#guard staysInside.wf && !staysInside.lossless
#guard ((bothRuns staysInside ["go", "e"]).1.getLast?, (bothRuns staysInside ["go", "e"]).2.getLast?)
  == (some ["P", "A", "a2", "B", "b2"], some ["P", "A", "a2", "B", "b1"])

/-- A transition without a target has no row, and it holds back that of its
parent. -/
def holdsBack : Chart := build ["P"] [
  { id := "P", kind := .compound, transitions := [{ event := ["e"], target := ["o"] }] },
  { id := "a", parent := some "P", transitions := [{ event := ["e"] }] },
  { id := "o" }]

#guard holdsBack.wf && !holdsBack.lossless
#guard bothRuns holdsBack ["e"] == ([["P", "a"], ["P", "a"]], [["P", "a"], ["o"]])

/-- The `initial` of a compound state is not listed. -/
def namesInitial : Chart := build ["P"] [
  { id := "P", kind := .compound, initial := ["b"] },
  { id := "a", parent := some "P" },
  { id := "b", parent := some "P" }]

#guard namesInitial.wf && !namesInitial.lossless
#guard bothRuns namesInitial [] == ([["P", "b"]], [["P", "a"]])

/-- The events a state raises are not listed. -/
def raisesOnEntry : Chart := build ["a"] [
  { id := "a", onEntry := ["x"], transitions := [{ event := ["x"], target := ["b"] }] },
  { id := "b" }]

/-- The events a transition raises are not listed. -/
def raisesOnTransition : Chart := build ["a"] [
  { id := "a", transitions := [{ event := ["e"], target := ["b"], raise := ["x"] }] },
  { id := "b", transitions := [{ event := ["x"], target := ["c"] }] },
  { id := "c" }]

#guard [raisesOnEntry, raisesOnTransition].all fun c => c.wf && !c.lossless
#guard bothRuns raisesOnEntry [] == ([["b"]], [["a"]])
#guard bothRuns raisesOnTransition ["e"] == ([["a"], ["c"]], [["a"], ["b"]])

/-! ## Two charts compared -/

/-- The active states after the start and after each event of `events`. -/
def seen (c : Chart) (events : List String) : List (List String) :=
  (c.runs [] 9 (events.map ([], ·))).map fun r => c.ids r.config

/-- `h` writes no default and the `initial` of its parent names it, so it
stands for the first child: moving `a` past `b` changes the start. The
crate's `is_equivalent` called the two equal. -/
def firstChild (x y : String) : Chart := build ["P"] [
  { id := "P", kind := .compound, initial := ["h"] },
  { id := "h", kind := .history .shallow, parent := some "P" },
  { id := x, parent := some "P" },
  { id := y, parent := some "P" }]

#guard (firstChild "a" "b").wf && (firstChild "b" "a").wf
#guard !(firstChild "a" "b").alike (firstChild "b" "a")
#guard seen (firstChild "a" "b") [] == [["P", "a"]]
#guard seen (firstChild "b" "a") [] == [["P", "b"]]

/-- One event moves a transition of `P` and one of the region `r` below its
child `Q`, and each raises an event: the one that stands first in the chart is
heard first. With `before`, `Q` stands before the transition of `P` and its
other child `o` after it; without, the other way round, and one child stands
before the transition either way. The crate's `is_equivalent` called the two
equal. -/
def acrossTransition (before : Bool) : Chart :=
  let q : List StateDecl := [
    { id := "Q", kind := .parallel, parent := some "P" },
    { id := "r", parent := some "Q", transitions := [{ event := ["e"], raise := ["inner"] }] },
    { id := "r2", parent := some "Q", transitions := [
        { event := ["inner"], target := ["i"] }, { event := ["outer"], target := ["u"] }] }]
  let o : List StateDecl := [{ id := "o", parent := some "P" }]
  let c := build ["P"] ([
    { id := "P", kind := .compound, initial := ["Q"],
      transitions := [{ event := ["e"], raise := ["outer"] }] }] ++
    (if before then q ++ o else o ++ q) ++ [{ id := "i" }, { id := "u" }])
  -- `build` puts the transitions of a state before those of its children.
  if before then
    { c with
      states := c.states.map fun s =>
        { s with transitions := s.transitions.map fun t => (t + 3) % 4 }
      transitions := #[c.tr 1, c.tr 2, c.tr 3, c.tr 0] }
  else c

#guard (acrossTransition true).wf && (acrossTransition false).wf
#guard !(acrossTransition true).alike (acrossTransition false)
#guard seen (acrossTransition true) ["e"] == [["P", "Q", "r", "r2"], ["i"]]
#guard seen (acrossTransition false) ["e"] == [["P", "Q", "r", "r2"], ["u"]]

/-- Two history states of a parallel state, entered together, each with a
default that raises an event. The event raised first moves the chart. The
crate's `is_equivalent` called the two equal. -/
def defaultsInOrder (x y : String × String) : Chart := build ["s"] [
  { id := "s", transitions := [{ event := ["go"], target := ["h1", "h2"] }] },
  { id := "P", kind := .parallel, transitions := [
      { event := ["from.h1"], target := ["one"] }, { event := ["from.h2"], target := ["two"] }] },
  { id := x.1, kind := .history .deep, parent := some "P",
    defaultTransition := some { target := [x.2], raise := ["from." ++ x.1] } },
  { id := y.1, kind := .history .deep, parent := some "P",
    defaultTransition := some { target := [y.2], raise := ["from." ++ y.1] } },
  { id := "A", kind := .compound, parent := some "P" },
  { id := "a", parent := some "A" },
  { id := "B", kind := .compound, parent := some "P" },
  { id := "b", parent := some "B" },
  { id := "one" },
  { id := "two" }]

#guard (defaultsInOrder ("h1", "a") ("h2", "b")).wf && (defaultsInOrder ("h2", "b") ("h1", "a")).wf
#guard !(defaultsInOrder ("h1", "a") ("h2", "b")).alike (defaultsInOrder ("h2", "b") ("h1", "a"))
#guard seen (defaultsInOrder ("h1", "a") ("h2", "b")) ["go"] == [["s"], ["one"]]
#guard seen (defaultsInOrder ("h2", "b") ("h1", "a")) ["go"] == [["s"], ["two"]]

/-- With the first child written out, the order of the children decides
nothing. -/
def namedChild (x y : String) : Chart := build ["P"] [
  { id := "P", kind := .compound, initial := ["a"] },
  { id := x, parent := some "P" },
  { id := y, parent := some "P" }]

#guard (namedChild "a" "b").equivalent (namedChild "b" "a")

/-- The deep history state `h` of the parallel state `P`, first or last among
its children, named beside the region `b`. `resolve` puts the list of `h` and
`b` in document order, so the lists differ too: the charts are `alike` and not
`equivalent`, and `Chart.alike_runs` says that they run the same. -/
def movedPast (last : Bool) : Chart :=
  let h : StateDecl := {
    id := "h", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["a2"] } }
  let front : List StateDecl := [
    { id := "s", transitions := [{ event := ["go"], target := ["h", "b"] }] },
    { id := "P", kind := .parallel }]
  let regions : List StateDecl := [
    { id := "A", kind := .compound, parent := some "P", initial := ["a1"] },
    { id := "a1", parent := some "A" },
    { id := "a2", parent := some "A" },
    { id := "b", parent := some "P" }]
  build ["s"] (front ++ if last then regions ++ [h] else h :: regions)

#guard [movedPast false, movedPast true].all fun c => c.wf && c.historySeparated
#guard !(movedPast false).equivalent (movedPast true)
#guard (movedPast false).alike (movedPast true)
#guard [movedPast false, movedPast true].all fun c =>
  seen c ["go"] == [["s"], ["P", "A", "a2", "b"]]

/-- `e` replaces `h` by its default, the parallel state `W`, and `hq` by what
`Q`, a region of `W`, recorded. With `h` first, `W` is entered with the
default of each region, then what `hq` recorded; with `h` last, `Q` holds a
state already when `W` is entered, and takes no default. `start` is the child
of `Q` the chart enters first. -/
def aboveRegion (start : String) (last : Bool) : Chart :=
  let h : StateDecl := {
    id := "h", kind := .history .deep, parent := some "P",
    defaultTransition := some { target := ["hr"] } }
  let front : List StateDecl := [{ id := "P", kind := .parallel }]
  let regions : List StateDecl := [
    { id := "R", kind := .compound, parent := some "P", initial := [start] },
    { id := "hr", kind := .history .deep, parent := some "R",
      defaultTransition := some { target := ["W"] } },
    { id := "W", kind := .parallel, parent := some "R",
      transitions := [{ event := ["e"], target := ["h", "hq"] }] },
    { id := "Q", kind := .compound, parent := some "W", initial := ["q1"],
      initialRaises := ["i"] },
    { id := "hq", kind := .history .deep, parent := some "Q",
      defaultTransition := some { target := ["q1"] } },
    { id := "q1", parent := some "Q" },
    { id := "q2", parent := some "Q" },
    { id := "v", parent := some "W" },
    { id := "B", kind := .compound, parent := some "P", initial := ["b1"] },
    { id := "b1", parent := some "B", transitions := [{ event := ["i"], target := ["b2"] }] },
    { id := "b2", parent := some "B" }]
  build ["P"] (front ++ if last then regions ++ [h] else h :: regions)

#guard [(aboveRegion "q1" false), (aboveRegion "q1" true), (aboveRegion "q2" false),
    (aboveRegion "q2" true)].all fun c =>
  c.wf && c.entrySeparated && !c.historySeparated && !c.runsApart
#guard ["q1", "q2"].all fun q => (aboveRegion q false).alike (aboveRegion q true)
-- From `q2` one of the two charts goes wrong and the other does not.
#guard !(aboveRegion "q2" false).runsLegal && (aboveRegion "q2" true).runsLegal
-- From `q1` neither does, and the default entry of `Q` raises `i` in one.
#guard [false, true].all fun last => (aboveRegion "q1" last).runsLegal
#guard seen (aboveRegion "q1" false) ["e"] ==
  [["P", "R", "W", "Q", "q1", "v", "B", "b1"], ["P", "R", "W", "Q", "q1", "v", "B", "b2"]]
#guard seen (aboveRegion "q1" true) ["e"] ==
  [["P", "R", "W", "Q", "q1", "v", "B", "b1"], ["P", "R", "W", "Q", "q1", "v", "B", "b1"]]
-- The crate refuses `e` in all four, by the row alone where the step would end
-- in a legal configuration: `Chart.alike_steps` says that it does so in both of
-- two charts that are alike or in neither.
#guard ["q1", "q2"].all fun q => [false, true].all fun last => !acceptsNext (aboveRegion q last) [] "e"
-- Its search leaves the move out, though it ends in a legal configuration.
#guard ((aboveRegion "q1" true).legalGraph 99).nodes.length <
  ((aboveRegion "q1" true).graph 99).nodes.length
-- `nested` is not `Chart.HistorySeparated`, and what its runs enter is
-- apart. `neverByDefault` has a default that is not, which no run reads.
#guard nested.entrySeparated && nested.runsApart

end ScxmlCore.Examples
