import ScxmlCore.Chart

/-!
# Well-formedness

What `resolve` guarantees of a chart it accepts, as a decidable predicate.
Each condition is a `Bool` check, so `decide` and `#eval` answer it, and a
proof unfolds the check it needs.

The predicate holds for every chart `resolve` accepts. It may hold for more:
of the rule that the targets of a transition form a legal state
specification, it keeps the part that names no history state (no state is
an ancestor of another, and two states that are not history states have a
parallel state as their nearest common ancestor). What a history state
stands for in that rule is left out: `resolve` also refuses a list that some
records the history states can hold make, with each history state replaced
by its record or default, no legal state specification. The proofs need
none of it, and the oracle test runs only charts `resolve` accepts.

Of the history states it keeps what makes every default a list whose
replacement ends, as `resolve` does: a written default names a state
(section 3.10.2; `resolve` refuses a `<transition>` without a target as
`HistoryTransitionWithoutTarget`), and no cycle of defaults can be reached
from a history state (`HistoryDefaultCycle`): replacing such a history
state by its default, which names a history state again, never ends.
-/

namespace ScxmlCore
namespace Chart

variable (c : Chart)

/-- Whether the list is in strictly increasing order: document order without
repeats. -/
def increasing : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: rest@(b :: _) => a < b && increasing rest

/-- The nearest common ancestor of `a` and `b`, `none` for the root. -/
def nearestCommon (a b : Nat) : Option Nat :=
  (c.ancestors a).find? (fun x => c.isDescendant b x)

/-- Whether the nearest common ancestor of `a` and `b` is a parallel state. -/
def commonParallel (a b : Nat) : Bool :=
  match c.nearestCommon a b with
  | some x => c.isParallel x
  | none => false

/-- Two states of a legal state specification (section 3.11): neither is an
ancestor of the other, and when neither is a history state they can be
active together, their nearest common ancestor being a parallel state. -/
def specPair (a b : Nat) : Bool :=
  !c.isDescendant a b && !c.isDescendant b a && a != b &&
    (c.isHistory a || c.isHistory b || c.commonParallel a b)

/-- Every two states of the list form a `specPair`. -/
def spec : List Nat → Bool
  | [] => true
  | a :: rest => rest.all (fun b => c.specPair a b) && spec rest

/-- A list of positions in range, in document order without repeats, that
forms a legal state specification as `specPair` reads it. -/
def targetList (l : List Nat) : Bool :=
  l.all (fun s => s < c.size) && increasing l && c.spec l

/-- The chart-wide conditions: a state exists, the chart's initial list is a
nonempty target list, the first state is top-level, and ids are distinct. -/
def chartOk : Bool :=
  0 < c.size && !c.initial.isEmpty && c.targetList c.initial &&
    (c.parent 0).isNone &&
    (List.range c.size).all (fun a =>
      (List.range c.size).all (fun b => a == b || (c.st a).id != (c.st b).id))

/-- The tree around state `s`: its parent comes before it in document order,
is not a history state and lists it; its children come after it, list it as
their parent and are in document order; the state before it is its parent
or a descendant of its parent (pre-order). -/
def treeOk (s : Nat) : Bool :=
  let st := c.st s
  (match st.parent with
    | some p => p < s && !c.isHistory p && (c.st p).children.contains s &&
        (s - 1 == p || c.isDescendant (s - 1) p)
    | none => true) &&
  st.children.all (fun x => s < x && x < c.size && c.parent x == some s) &&
  increasing st.children &&
  st.transitions.all (fun t => t < c.tsize && (c.tr t).source == s) &&
  increasing st.transitions

/-- The rules of the kind of state `s`. -/
def kindOk (s : Nat) : Bool :=
  let st := c.st s
  let noHistoryDefault := st.historyDefault.isNone
  match st.kind with
  | .atomic =>
    st.children.isEmpty && st.initial.isEmpty && st.initialRaises.isEmpty && noHistoryDefault
  | .compound =>
    !(c.childStates s).isEmpty && !st.initial.isEmpty && c.targetList st.initial &&
      st.initial.all (fun x => c.isDescendant x s) && noHistoryDefault
  | .parallel =>
    !(c.childStates s).isEmpty && st.initial.isEmpty && st.initialRaises.isEmpty &&
      noHistoryDefault
  | .final =>
    st.children.isEmpty && st.transitions.isEmpty && st.initial.isEmpty &&
      st.initialRaises.isEmpty && noHistoryDefault &&
      (match st.parent with
        | some p => !c.isParallel p
        | none => true)
  | .history k =>
    st.children.isEmpty && st.transitions.isEmpty && st.initial.isEmpty &&
      st.initialRaises.isEmpty && st.onEntry.isEmpty && st.onExit.isEmpty &&
      (match st.parent, st.historyDefault with
        | some p, some (.written ts _) =>
          !ts.isEmpty && c.targetList ts &&
            ts.all (fun x => match k with
              | .shallow => c.parent x == some p
              | .deep => c.isDescendant x p)
        | some _, some .parentsDefault => true
        | _, _ => false)

/-- Whether no chain of defaults from the history state `h` comes back to a
history state it passed, looking through at most `fuel` history states:
each history state its written default names is neither `h` nor one of
`seen`, and has no such chain in turn. -/
def defaultsAcyclic : Nat → List Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, seen, h =>
    match (c.st h).historyDefault with
    | some (.written ts _) =>
      ts.all (fun x => !c.isHistory x ||
        (x != h && !seen.contains x && defaultsAcyclic fuel (h :: seen) x))
    | _ => true

/-- No cycle of defaults can be reached from state `s` when it is a history
state: replacing it by its default, and each history state that default
names in turn, ends, as `resolve` requires (`HistoryDefaultCycle`). A chain
through distinct history states is shorter than the number of states, so
one more than that number is fuel enough. -/
def noDefaultCycle (s : Nat) : Bool :=
  !c.isHistory s || c.defaultsAcyclic (c.size + 1) [] s

/-- The rules of transition `t`: its source is in range and lists it, and its
targets are a target list. -/
def transitionOk (t : Nat) : Bool :=
  let tr := c.tr t
  tr.source < c.size && (c.st tr.source).transitions.contains t && c.targetList tr.targets

/-- The chart is well formed: what `resolve` guarantees, as the module doc
says. -/
def WF : Prop :=
  c.chartOk = true ∧
  (∀ s, s < c.size → c.treeOk s = true ∧ c.kindOk s = true ∧ c.noDefaultCycle s = true) ∧
  (∀ t, t < c.tsize → c.transitionOk t = true)

instance : Decidable c.WF := by
  unfold WF
  exact inferInstance

/-- `WF` as a `Bool`, for `#eval`. -/
def wf : Bool := decide c.WF

end Chart
end ScxmlCore
