/-!
# The resolved chart

A chart as the crate's resolved IR holds it: every state by its position in
document order (a depth-first pre-order walk with children in the order
written), its parent and children as positions, its kind, its default entry,
its transitions as positions in one table, and the default of each history
state. What the model leaves out of the IR: the data model, executable
content other than `<raise>`, invocations, done data, delays and quorums.

A `<raise>` is the one action kept, as the list of event names a block
raises, because the internal queue it fills drives the macrostep. Every block
the algorithm runs keeps its raises: a transition's, a history default's, a
state's `onentry` and `onexit`, and the content of a compound state's
`<initial>`.

A guard is a name. Whether it holds is the caller's answer (`Guards`).

Positions are natural numbers. Lookups out of range give a default value; the
well-formedness predicate (`ScxmlCore.WellFormed`) rules them out.
-/

namespace ScxmlCore

/-- Shallow or deep history (section 3.10). -/
inductive HistoryKind where
  | shallow
  | deep
  deriving DecidableEq, Repr, Inhabited

/-- The kind of a state, as the IR classifies it. An atomic state has no
children; a compound state has a child that is not a history state; a
parallel state has a region (a child that is not a history state); a final
state is atomic; a history state is a pseudo-state. -/
inductive Kind where
  | atomic
  | compound
  | parallel
  | final
  | history (kind : HistoryKind)
  deriving DecidableEq, Repr, Inhabited

/-- The type of a transition (section 3.5). -/
inductive TransitionType where
  | external
  | internal
  deriving DecidableEq, Repr, Inhabited

/-- An event descriptor (section 3.12.1) in the IR's canonical form: `*`, or
a name that a trailing `.*` or `.` no longer ends. -/
inductive Descriptor where
  | any
  | pfx (name : String)
  deriving DecidableEq, Repr, Inhabited

/-- Whether the descriptor matches the event `name`: every name for `*`; for
a prefix `p`, `p` itself and every name that continues `p` after a `.`. -/
def Descriptor.matches : Descriptor → String → Bool
  | .any, _ => true
  | .pfx p, name => name == p || name.startsWith (p ++ ".")

/-- A transition of the table: the state that defines it, its descriptors
(empty for an eventless transition), its guard, its targets in document
order without repeats (empty for a targetless transition), its type and the
events its content raises, in order. -/
structure Transition where
  source : Nat
  descriptors : List Descriptor := []
  guard : Option String := none
  targets : List Nat := []
  type : TransitionType := .external
  raises : List String := []
  deriving Repr, Inhabited, DecidableEq

/-- The default of a history state: the targets and raises of the transition
it writes, or its parent's default entry when it writes none. -/
inductive HistoryDefault where
  | written (targets : List Nat) (raises : List String)
  | parentsDefault
  deriving Repr, Inhabited, DecidableEq

/-- A state of the chart. `initial` is a compound state's default entry, as
the IR resolves it: its declared `initial` list, else its first child that
is not a history state; empty for every other kind. `transitions` lists the
positions of the transitions the state defines itself, in the order written;
a history state lists none, its own transition being its `historyDefault`. -/
structure State where
  id : String
  kind : Kind
  parent : Option Nat := none
  children : List Nat := []
  initial : List Nat := []
  transitions : List Nat := []
  historyDefault : Option HistoryDefault := none
  onEntry : List String := []
  onExit : List String := []
  initialRaises : List String := []
  deriving Repr, Inhabited, DecidableEq

/-- A resolved chart: the states it enters first (its `initial` list, else
its first top-level state, in document order), every state in document
order, and the transition table in document order, each state's
transitions in the order written and placed among its children as written,
so that a position orders the content of a microstep's transitions. -/
structure Chart where
  initial : List Nat
  states : Array State
  transitions : Array Transition
  deriving Repr, Inhabited

namespace Chart

variable (c : Chart)

/-- The number of states. -/
def size : Nat := c.states.size

/-- The number of transitions. -/
def tsize : Nat := c.transitions.size

/-- The state at position `s`. -/
def st (s : Nat) : State := c.states.getD s default

/-- The transition at position `t`. -/
def tr (t : Nat) : Transition := c.transitions.getD t default

def parent (s : Nat) : Option Nat := (c.st s).parent

def kind (s : Nat) : Kind := (c.st s).kind

def isHistory (s : Nat) : Bool :=
  match c.kind s with
  | .history _ => true
  | _ => false

/-- Appendix D, "atomic state": no child states; a final state is atomic. -/
def isAtomic (s : Nat) : Bool :=
  match c.kind s with
  | .atomic | .final => true
  | _ => false

def isCompound (s : Nat) : Bool := c.kind s == .compound

def isParallel (s : Nat) : Bool := c.kind s == .parallel

def isFinal (s : Nat) : Bool := c.kind s == .final

/-- Appendix D, getChildStates: the children that are not history states. -/
def childStates (s : Nat) : List Nat :=
  (c.st s).children.filter (fun x => !c.isHistory x)

/-- The proper ancestors of `s`, nearest first. The walk follows a parent
only when its position is smaller, as in document order; the
well-formedness predicate makes every parent so. -/
def ancestors (s : Nat) : List Nat :=
  match c.parent s with
  | some p => if _h : p < s then p :: ancestors p else []
  | none => []
termination_by s

/-- Appendix D, isDescendant: `a` is a proper descendant of `b`. -/
def isDescendant (a b : Nat) : Bool := (c.ancestors a).contains b

end Chart

/-- A domain: the chart root, above every top-level state, or a state. -/
inductive Dom where
  | root
  | state (s : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace Chart

variable (c : Chart)

/-- Whether `s` is a proper descendant of the domain `d`. Every state is a
proper descendant of the root. -/
def inside (s : Nat) : Dom → Bool
  | .root => true
  | .state d => c.isDescendant s d

/-- Appendix D, getProperAncestors(s, stop): the proper ancestors of `s` in
ancestry order up to and not including `stop`; every one of them when `stop`
is the root. Empty when `stop` is `s` or a descendant of `s`. -/
def properAncestors (s : Nat) : Dom → List Nat
  | .root => c.ancestors s
  | .state t =>
    if t == s || c.isDescendant t s then []
    else (c.ancestors s).takeWhile (fun a => a != t)

/-- Appendix D, findLCCA: the nearest proper ancestor of the head of the
list that is a compound state, or the root, and holds every other state of
the list. -/
def findLCCA : List Nat → Dom
  | [] => .root
  | head :: tail =>
    match (c.ancestors head).find?
        (fun a => c.isCompound a && tail.all (fun s => c.isDescendant s a)) with
    | some a => .state a
    | none => .root

/-- The top-level states, in document order. -/
def topLevel : List Nat :=
  (List.range c.size).filter (fun s => (c.parent s).isNone)

/-- The positions of the states whose id is `id`. -/
def find? (id : String) : Option Nat :=
  (List.range c.size).find? (fun s => (c.st s).id == id)

/-- The ids of a list of positions. -/
def ids (l : List Nat) : List String := l.map (fun s => (c.st s).id)

end Chart

end ScxmlCore
