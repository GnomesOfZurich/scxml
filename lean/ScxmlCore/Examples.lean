import ScxmlCore.Build
import ScxmlCore.WellFormed
import ScxmlCore.Run
import ScxmlCore.Closure
import ScxmlCore.Configuration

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
-- its row `w` names history states of nested parents, which
-- `Chart.HistorySeparated` refuses.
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

-- The rows from inside the outer parent stay refused. `nested`'s row `w`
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

-- Two charts `resolve` accepts, whose rows `w` it leaves to the run, and
-- whose runs reach a configuration that is not legal. In `pinnedDefault`,
-- `w` names the deep history state `h1` of the parallel state `P` beside
-- `q1`. With `h1` standing for `P` the domain would lie above `P`, and the
-- exit would give `h1` a record that holds `q1`. But on the first entry
-- `h1` holds nothing: its default names `hq`, whose default names `q2`,
-- the domain of the targets `q2` and `q1` is `Q`, and `Q` is left with two
-- children. In `keptDefault`, `w` names two deep history states of `P`
-- from inside it: `re` leaves and enters `Q` while `P` stays active, so
-- `hq` records `q1`, and `w` enters `q1` from `h1`'s default through `hq`
-- and `q2` from `h2`'s default. Neither chart is
-- `Chart.HistorySeparated`.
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

#guard [pinnedDefault, keptDefault].all fun c => c.wf && !c.historySeparated
#guard !pinnedDefault.legal (runEvents pinnedDefault [] ["go", "w"]).config
#guard !keptDefault.legal (runEvents keptDefault [] ["go", "re", "n", "w"]).config
#guard (runEvents twoDefaults [] ["go"]).config |> twoDefaults.legal
#guard (runEvents soleChild [] ["go"]).config |> soleChild.legal
#guard [false, true].all fun swapped =>
  (twoRegions ["h1", "h2"] swapped).legal
    (runEvents (twoRegions ["h1", "h2"] swapped) [] ["go", "n", "out", "go"]).config
#guard (runEvents belowDomain [] ["go", "again"]).config |> belowDomain.legal

end ScxmlCore.Examples
