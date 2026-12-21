import ScxmlCore.Chart

/-!
# Building a chart from names

A small front end for examples and tests: a chart written as a list of state
declarations in document order, each naming its parent, turned into the
positions of `Chart` as `resolve` would lower it. Names that name no state
are dropped. A compound state with no declared `initial` enters its first
child that is not a history state. Targets and initial lists are put in
document order without repeats. Each state's transitions are read as
written before its children.
-/

namespace ScxmlCore

/-- A transition as written: descriptors (`*`, a name, or a name ending in
`.*` or `.`), a guard name, target names, internal or not, raised events. -/
structure TransitionDecl where
  event : List String := []
  cond : Option String := none
  target : List String := []
  internal : Bool := false
  raise : List String := []

/-- A state as written. `defaultTransition` is a history state's
transition, when it writes one. -/
structure StateDecl where
  id : String
  kind : Kind := .atomic
  parent : Option String := none
  initial : List String := []
  transitions : List TransitionDecl := []
  defaultTransition : Option TransitionDecl := none
  onEntry : List String := []
  onExit : List String := []
  initialRaises : List String := []

namespace Build

/-- A descriptor as written, in canonical form. -/
def descriptor (d : String) : Descriptor :=
  if d == "*" then .any
  else if d.endsWith "." || d.endsWith ".*" then
    .pfx (".".intercalate (d.splitOn ".").dropLast)
  else .pfx d

/-- The positions of `names` in `decls`, in document order without repeats. -/
def positions (decls : List StateDecl) (names : List String) : List Nat :=
  ((List.range decls.length).filter (fun i =>
    match decls[i]? with
    | some d => names.contains d.id
    | none => false))

/-- The position of `name` in `decls`. -/
def position (decls : List StateDecl) (name : String) : Option Nat :=
  decls.findIdx? (fun d => d.id == name)

def isHistoryKind : Kind → Bool
  | .history _ => true
  | _ => false

end Build

open Build in
/-- The chart of `decls`, entering `initial` first (its first top-level
state when empty). -/
def build (initial : List String) (decls : List StateDecl) : Chart :=
  let n := decls.length
  let parents : List (Option Nat) := decls.map (fun d => d.parent.bind (position decls))
  let children (i : Nat) : List Nat :=
    (List.range n).filter (fun j => parents[j]? == some (some i))
  -- The transition table: every declared transition, in document order of
  -- the source and of its transitions, which is the document order of a
  -- chart that writes each state's transitions before its children.
  let rows : List (Nat × TransitionDecl) :=
    (List.range n).flatMap (fun i =>
      match decls[i]? with
      | some d => if isHistoryKind d.kind then [] else d.transitions.map (fun t => (i, t))
      | none => [])
  let row (p : Nat × TransitionDecl) : Transition :=
    { source := p.1
      descriptors := p.2.event.map descriptor
      guard := p.2.cond
      targets := positions decls p.2.target
      type := if p.2.internal then .internal else .external
      raises := p.2.raise }
  let rowsOf (i : Nat) : List Nat :=
    (List.range rows.length).filter (fun k => (rows[k]?.map (·.1)) == some i)
  let state (i : Nat) (d : StateDecl) : State :=
    let kids := children i
    let firstPlain := (kids.filter (fun j =>
      match decls[j]? with
      | some k => !isHistoryKind k.kind
      | none => false)).take 1
    { id := d.id
      kind := d.kind
      parent := parents[i]?.getD none
      children := kids
      initial := if d.kind == .compound then
          (if d.initial.isEmpty then firstPlain else positions decls d.initial)
        else []
      transitions := if isHistoryKind d.kind then [] else rowsOf i
      historyDefault := if isHistoryKind d.kind then
          some (match d.defaultTransition with
            | some t => .written (positions decls t.target) t.raise
            | none => .parentsDefault)
        else none
      onEntry := d.onEntry
      onExit := d.onExit
      initialRaises := d.initialRaises }
  let top := (List.range n).filter (fun i => parents[i]? == some none)
  { initial := if initial.isEmpty then top.take 1 else positions decls initial
    states := ((List.range n).filterMap (fun i => decls[i]?.map (state i))).toArray
    transitions := (rows.map row).toArray }

end ScxmlCore
