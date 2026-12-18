import ScxmlCore.Algorithm

/-!
# The six-clause reachability closure

The reachable set the crate's validator computes (`check_reachability` in
`src/validate/liveness.rs`), over the resolved chart. It is the least set of
states such that:

1. every state the chart's `initial` list names is in it;
2. every target of every transition of a state in it is in it, a history
   state included;
3. every state of the default entry of every compound state in it is in it;
4. every child of a parallel state in it that is not a history state is in
   it;
5. every ancestor of a state in it is in it;
6. for a history state in it, the targets of the transition it writes are
   in it; when it writes none, its parent's default entry, which clauses 5
   and 3 give, and when that entry names a history state, the parent's first
   child that is not a history state.

The validator makes the last part of clause 6 at the parent, as clause 3
does: a compound state in the set whose default entry names a history state,
and that has a history child writing no transition, adds its first child
that is not a history state. `InClosure` states the clauses as rules;
`closure` computes the set as the validator does, each state joining once.
The validator reports every state outside the set that is not a history
state (`unreachable`).
-/

namespace ScxmlCore
namespace Chart

variable (c : Chart)

/-- A history state that writes no transition. -/
def bareHistory (h : Nat) : Bool :=
  c.isHistory h && (match (c.st h).historyDefault with
    | some (.written _ _) => false
    | _ => true)

/-- The first child of `s` that is not a history state. -/
def firstChild (s : Nat) : Option Nat := (c.childStates s).head?

/-- The substitution of clause 6 at the compound state `s`: its first child
that is not a history state, when its default entry names a history state
and one of its history children writes no transition. -/
def substitution (s : Nat) : Option Nat :=
  if (c.st s).initial.any c.isHistory && (c.st s).children.any c.bareHistory then
    c.firstChild s
  else none

/-- The written targets of the history state `h`. -/
def writtenTargets (h : Nat) : List Nat :=
  match (c.st h).historyDefault with
  | some (.written ts _) => ts
  | _ => []

/-- The six clauses, as rules. -/
inductive InClosure : Nat → Prop where
  /-- Clause 1. -/
  | initial {s : Nat} : s ∈ c.initial → InClosure s
  /-- Clause 2. -/
  | target {s t x : Nat} :
      InClosure s → t ∈ (c.st s).transitions → x ∈ (c.tr t).targets → InClosure x
  /-- Clause 3. -/
  | defaultEntry {s x : Nat} :
      InClosure s → c.isCompound s = true → x ∈ (c.st s).initial → InClosure x
  /-- Clause 4. -/
  | region {s x : Nat} :
      InClosure s → c.isParallel s = true → x ∈ c.childStates s → InClosure x
  /-- Clause 5. -/
  | parent {s p : Nat} : InClosure s → c.parent s = some p → InClosure p
  /-- Clause 6, a history state that writes its transition. -/
  | written {h x : Nat} : InClosure h → x ∈ c.writtenTargets h → InClosure x
  /-- Clause 6, a history state that writes none, made at its parent. -/
  | substituted {s x : Nat} :
      InClosure s → c.isCompound s = true → c.substitution s = some x → InClosure x

/-- The states one state of the set adds by the clauses, before the parent:
the targets of its transitions (2), a history state's written targets (6),
a compound state's default entry and substitution (3, 6), a parallel state's
regions (4). -/
def successors (s : Nat) : List Nat :=
  (c.st s).transitions.foldr (fun t acc => (c.tr t).targets ++ acc) [] ++
  c.writtenTargets s ++
  (if c.isCompound s then (c.st s).initial ++ (c.substitution s).toList else []) ++
  (if c.isParallel s then c.childStates s else [])

/-- Add `x` to the set and the work list once; a position out of range is
left out, as the validator leaves out an id it cannot find. -/
def join (acc : List Nat × List Nat) (x : Nat) : List Nat × List Nat :=
  if x < c.size && !acc.1.contains x then (ins x acc.1, x :: acc.2) else acc

/-- The search: pop a state, join what it adds, then its parent (5). -/
def closureAux : Nat → List Nat → List Nat → List Nat
  | 0, reached, _ => reached
  | _ + 1, reached, [] => reached
  | fuel + 1, reached, s :: work =>
    let acc := (c.successors s).foldl c.join (reached, work)
    let acc := (match c.parent s with
      | some p => c.join acc p
      | none => acc)
    closureAux fuel acc.1 acc.2

/-- The six-clause closure, in document order. Each state joins once, so
the search pops at most as many states as the chart has. -/
def closure : List Nat :=
  let acc := c.initial.foldl c.join ([], [])
  c.closureAux (c.size + 1) acc.1 acc.2

/-- The states the validator reports as unreachable: those outside the
closure that are not history states, in document order. -/
def unreachable : List Nat :=
  (List.range c.size).filter (fun s => !c.isHistory s && !(c.closure.contains s))

end Chart
end ScxmlCore
