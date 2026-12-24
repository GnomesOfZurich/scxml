import Lean.Data.Json
import ScxmlCore.WellFormed
import ScxmlCore.Run
import ScxmlCore.Flatten

/-!
# Reading the IR's JSON envelope and an event script

The oracle reads a chart in the JSON envelope of the crate's resolved IR,
layout 1 (`ResolvedChart::to_json_string`, described by
`schema/resolved-chart.layout-1.schema.json`), into a `Chart`, and an event
script into a list of steps. It refuses a chart that holds what the model
leaves out: an action other than `<raise>`, a delay, a quorum, an
invocation, data, a chart script or done data. The precomputed exit and
entry sets the IR stores (`exit_entry`, `initial_entry`, `default_entry` and
a history default's `entry`) are not read: the model computes them.

It also reads the two lists the crate's `flatten` gives of a chart.

A guard is named by its text in the IR's guard table, which holds each
distinct text once.
-/

namespace ScxmlOracle

open Lean ScxmlCore

/-- A reading that fails with a message. -/
abbrev Read := Except String

def get (j : Json) (k : String) : Read Json :=
  match j.getObjVal? k with
  | .ok v => pure v
  | .error _ => throw s!"no member `{k}`"

def nat (j : Json) : Read Nat := j.getNat?

def str (j : Json) : Read String := j.getStr?

def arr (j : Json) : Read (List Json) := return (← j.getArr?).toList

def nats (j : Json) : Read (List Nat) := do (← arr j).mapM nat

def strs (j : Json) : Read (List String) := do (← arr j).mapM str

def optNat (j : Json) : Read (Option Nat) :=
  match j with
  | .null => pure none
  | _ => some <$> nat j

/-- Refuse a list that is not empty: `what` is outside the model. -/
def absent (j : Json) (what : String) : Read Unit := do
  unless (← arr j).isEmpty do throw s!"{what}, which the model leaves out"

/-- The events the actions at `ids` raise, in order. Every action must be a
`<raise>`. -/
def raises (actions : Array Json) (ids : List Nat) : Read (List String) :=
  ids.mapM fun i => do
    let some a := actions[i]? | throw s!"action {i} lies outside the action table"
    let k ← get a "kind"
    let ty ← str (← get k "type")
    if ty == "raise" then str (← get k "event")
    else throw s!"action {i} is a `{ty}`, which the model leaves out"

def kind (j : Json) : Read Kind :=
  match j with
  | .str "atomic" => pure .atomic
  | .str "compound" => pure .compound
  | .str "parallel" => pure .parallel
  | .str "final" => pure .final
  | .obj _ => do
    match ← str (← get j "history") with
    | "shallow" => pure (.history .shallow)
    | "deep" => pure (.history .deep)
    | k => throw s!"a history kind `{k}` the layout does not have"
  | _ => throw "a state kind the layout does not have"

def descriptor (j : Json) : Read Descriptor :=
  match j with
  | .str "any" => pure .any
  | _ => return .pfx (← str (← get j "prefix"))

def transition (guards : Array String) (actions : Array Json) (j : Json) :
    Read Transition := do
  unless (← get j "delay").isNull do throw "a delayed transition, which the model leaves out"
  unless (← get j "quorum").isNull do throw "a quorum, which the model leaves out"
  let guard ← match ← optNat (← get j "guard_id") with
    | none => pure none
    | some g =>
      match guards[g]? with
      | some text => pure (some text)
      | none => throw s!"guard {g} lies outside the guard table"
  let type ← match ← str (← get j "transition_type") with
    | "external" => pure TransitionType.external
    | "internal" => pure TransitionType.internal
    | t => throw s!"a transition type `{t}` the layout does not have"
  return {
    source := ← nat (← get j "source")
    descriptors := ← (← arr (← get j "descriptors")).mapM descriptor
    guard := guard
    targets := ← nats (← get j "targets")
    type := type
    raises := ← raises actions (← nats (← get j "action_ids")) }

def historyDefault (actions : Array Json) (j : Json) : Read (Option HistoryDefault) :=
  match j with
  | .null => pure none
  | _ => do
    let t ← get j "targets"
    match ← str (← get t "kind") with
    | "written" =>
      return some (.written (← nats (← get t "targets"))
        (← raises actions (← nats (← get t "action_ids"))))
    | "parents_default" => return some .parentsDefault
    | k => throw s!"a history default `{k}` the layout does not have"

def state (actions : Array Json) (j : Json) : Read State := do
  let id ← str (← get j "id")
  absent (← get (← get j "datamodel") "items") s!"state `{id}` declares data"
  absent (← get j "invoke_ids") s!"state `{id}` invokes"
  absent (← get (← get j "donedata") "params") s!"state `{id}` has done data"
  return {
    id := id
    kind := ← kind (← get j "kind")
    parent := ← optNat (← get j "parent")
    children := ← nats (← get j "children")
    initial := ← nats (← get j "initial")
    transitions := ← nats (← get j "transitions")
    historyDefault := ← historyDefault actions (← get j "history_default")
    onEntry := ← raises actions (← nats (← get j "on_entry_ids"))
    onExit := ← raises actions (← nats (← get j "on_exit_ids"))
    initialRaises := ← raises actions (← nats (← get j "initial_action_ids")) }

/-- The chart of an envelope of layout 1. -/
def chart (text : String) : Read Chart := do
  let env ← Json.parse text
  unless (← str (← get env "format")) == "scxml-ir" do throw "not an IR envelope"
  unless (← nat (← get env "layout")) == 1 do throw "a layout other than 1"
  let c ← get env "chart"
  absent (← get (← get c "datamodel") "items") "the chart declares data"
  absent (← get c "invokes") "the chart invokes"
  unless (← get c "script_id").isNull do throw "the chart has a script, which the model leaves out"
  let guards := (← strs (← get c "guards")).toArray
  let actions := (← (← get c "actions").getArr?)
  return {
    initial := ← nats (← get c "initial")
    states := (← (← arr (← get c "states")).mapM (state actions)).toArray
    transitions := (← (← arr (← get c "transitions")).mapM (transition guards actions)).toArray }

/-- A text, or none for null. -/
def optStr (j : Json) : Read (Option String) :=
  match j with
  | .null => pure none
  | _ => some <$> str j

/-- The two lists of the crate's `flatten`: a pair of lists of rows, each
transition with its descriptors and its guard as the IR writes them. -/
def flat (text : String) : Read Flat := do
  let [states, transitions] ← arr (← Json.parse text) | throw "not a pair of lists"
  let states ← (← arr states).mapM fun j => do
    return ({ id := ← str (← get j "id"), kind := ← kind (← get j "kind")
              parent := ← optStr (← get j "parent"), initial := ← (← get j "initial").getBool?
              depth := ← nat (← get j "depth") } : FlatState)
  let transitions ← (← arr transitions).mapM fun j => do
    return ({ source := ← str (← get j "source"), target := ← str (← get j "target")
              descriptors := ← (← arr (← get j "descriptors")).mapM descriptor
              guard := ← optStr (← get j "guard") } : FlatTransition)
  return { states, transitions }

/-- One step of a script: an external event, or none for the macrostep
alone, and the guards that hold for its macrostep. -/
structure Step where
  event : Option String
  guards : Guards

/-- A script: a JSON list of `{"event": <name or null>, "guards": [<text>]}`.
The first step is the start and takes no event. -/
def script (text : String) : Read (List Step) := do
  let steps ← (← arr (← Json.parse text)).mapM fun j => do
    let event ← match ← get j "event" with
      | .null => pure none
      | e => some <$> str e
    return ({ event := event, guards := ← strs (← get j "guards") } : Step)
  match steps with
  | [] => throw "an empty script: the first step is the start"
  | s :: _ =>
    if s.event.isSome then throw "the first step is the start and takes no event"
    else pure steps

end ScxmlOracle
