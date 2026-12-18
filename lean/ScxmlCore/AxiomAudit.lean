import Lean
import ScxmlCore
import ScxmlOracle.Main

/-!
# Axiom audit

Every constant defined in a module of `ScxmlCore` or `ScxmlOracle` (each
theorem, definition, instance and inductive type, the oracle's `main` and
the auxiliary constants the elaborator makes included) may depend only on
the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. A
`sorry` shows as the axiom `sorryAx` and fails the audit, as does any other
axiom, in a proof or in a definition no theorem refers to.

The check walks the whole environment, so it covers every constant, those
added later included, and uses `collectAxioms`, which `#print axioms` uses.
Constants are selected by the module that defines them, not by namespace;
`Name.isPrefixOf` compares whole components, so `ScxmlCore` matches
`ScxmlCore.Soundness` and not `ScxmlCoreX`. This module imports the root of
the model and the oracle's entry module, which imports the rest of
`ScxmlOracle`.

Nothing imports this module. The library lists it as a second root in
`lakefile.toml`, so `lake build` elaborates it after the rest and fails when
the audit fails. The audit fails too when it finds no constant of a prefix,
or no theorem at all, so a filter that matches nothing cannot pass.

A `sorry` outside any constant, in an `example` or a `#guard`, makes no
constant; the build's warning for it fails `lake build --wfail`, which the
gate runs.
-/

open Lean Elab Command

namespace ScxmlCore.AxiomAudit

/-- The axioms an audited constant may depend on. -/
def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The modules whose constants are audited, by prefix. -/
def auditedModules : List Name := [`ScxmlCore, `ScxmlOracle]

/-- The module that defines a declaration, for an imported declaration. -/
def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i]!

/-- The audited prefix of the module that defines `n`, if any. -/
def auditedPrefix (env : Environment) (n : Name) : Option Name :=
  (moduleOf env n).bind fun m => auditedModules.find? fun r => r.isPrefixOf m

/-- Fail unless every audited constant depends only on `allowed`. -/
elab "#audit_module_axioms" : command => do
  let env ← getEnv
  let names : Array (Name × Name) :=
    env.constants.fold (fun acc name _ =>
      match auditedPrefix env name with
      | some r => acc.push (name, r)
      | none => acc) #[]
  for r in auditedModules do
    unless names.any (·.2 == r) do
      throwError m!"axiom audit found no constant in {r}: the module filter matches \
        nothing"
  let theorems := names.filter fun (n, _) => (env.find? n).any (·.isTheorem)
  if theorems.isEmpty then
    throwError m!"axiom audit found no theorem in {auditedModules}"
  let mut violators : Array (Name × Array Name) := #[]
  for (nm, _) in names do
    let axs ← collectAxioms nm
    if axs.any (fun a => !allowed.contains a) then
      violators := violators.push (nm, axs)
  if violators.isEmpty then
    logInfo m!"axiom audit: {names.size} constants in {auditedModules}, \
      {theorems.size} of them theorems, depend only on \
      [propext, Classical.choice, Quot.sound]"
  else
    let lines := violators.toList.map fun (t, axs) => m!"  {t} : {axs.toList}"
    throwError m!"axiom audit failed: {violators.size} constant(s) depend on other \
      axioms (a `sorry` shows as `sorryAx`):\n{MessageData.joinSep lines "\n"}"

#audit_module_axioms

end ScxmlCore.AxiomAudit
