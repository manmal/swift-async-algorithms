import Lean
import Transpiler.Registry

/-!
# Whole-Model Validation Audit (`require_validated_models`)

In this file, we define the `require_validated_models` command that audits every derived model module for completeness and soundness.
The command enforces two global checks across all components in `Transpiler.Registry`:
- Every user-defined function in every module that contributes a derived type or function must appear in a derived component and have a `<fn>.swift_validation` theorem.
- Every `<fn>.swift_validation` theorem must depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which rules out `sorryAx` and custom axioms.

Main definitions:
- `isModelFunction` and `unvalidatedModelFunctions`: locate user-defined functions in derived model modules that lack validation theorems.
- `permittedAxioms` and `unpermittedAxioms`: inspect every validation theorem with `collectAxioms`.
- `requireValidatedModels`: the `require_validated_models` command syntax and elaborator.
-/

open Lean Elab Command Meta

namespace Transpiler

/--
The auditor calls `consumedNames` to list every Lean type and function name referenced by `component`.
-/
def consumedNames (component : ComponentEntry) : List Name :=
  component.types.map (·.leanName) ++ component.functions.map (·.leanName)

/--
The auditor calls `hasDefinitionAncestor` to skip nested helper definitions generated under another `def` (such as `<fn>.swiftProgram`, `<fn>.swiftDenotation`, and `<fn>.swiftValidation`).
-/
def hasDefinitionAncestor (environment : Environment) : Name → Bool
  | .str parent _ => (environment.find? parent matches some (.defnInfo _)) || hasDefinitionAncestor environment parent
  | .num parent _ => hasDefinitionAncestor environment parent
  | .anonymous => false

/--
The auditor lists in `generatedNames` the non-function-child definitions created by `derive_swift` so `isModelFunction` does not treat them as unvalidated model functions.
-/
def generatedNames : List String :=
  ["swiftComponentTerm", "swiftGenericParameters", "swiftConformances", "swiftComponent", "swiftDeclaration"]

/--
The auditor calls `isModelFunction` to test whether `name` is a user-written `def` in a model module.
It skips compiler auxiliaries, instances, matchers, projections, and transpiler outputs.
-/
def isModelFunction (environment : Environment) (name : Name) : MetaM Bool := do
  let some (.defnInfo _) := environment.find? name | return false
  if hasDefinitionAncestor environment name then return false
  if generatedNames.contains name.getString! then return false
  if name.isInternalDetail || name.hasMacroScopes then return false
  if isInstanceCore environment name then return false
  if isAuxRecursor environment name || isNoConfusion environment name then return false
  if (← isMatcher name) || (← isProjectionFn name) then return false
  if (← findDeclarationRanges? name).isNone then return false
  return true

/--
The auditor calls `moduleConstants` to list every constant defined in an imported module index or in the current main module (`none`).
-/
def moduleConstants (environment : Environment) : Option ModuleIdx → List Name
  | some index => (environment.header.moduleData[index.toNat]?.map (·.constNames.toList)).getD []
  | none => environment.constants.map₂.toList.map (·.1)

/--
The auditor calls `moduleLabel` to format a module index (or the current module when `none`) as a `Name` for error messages.
-/
def moduleLabel (environment : Environment) : Option ModuleIdx → Name
  | some index => (environment.header.moduleNames[index.toNat]?).getD `unknown
  | none => environment.mainModule

/--
The auditor calls `unvalidatedModelFunctions` to collect and sort every user-written function in derived model modules that is not validated.
-/
def unvalidatedModelFunctions : MetaM (List (Name × Name)) := do
  let environment ← getEnv
  let components := (registeredComponents environment).toList
  let validated := components.flatMap fun component => component.functions.map (·.leanName)
  let modules := (components.flatMap fun component =>
    (consumedNames component).map environment.getModuleIdxFor?).eraseDups
  let mut missing := []
  for module in modules do
    for name in moduleConstants environment module do
      if ← isModelFunction environment name then
        unless validated.contains name && environment.contains (name ++ `swift_validation) do
          missing := missing ++ [(moduleLabel environment module, name)]
  return missing.mergeSort fun first second => first.2.toString ≤ second.2.toString

/--
The auditor allows only Lean's three standard axioms in `swift_validation` proofs: `propext`, `Classical.choice`, and `Quot.sound`.
-/
def permittedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/--
The auditor calls `unpermittedAxioms` to inspect every registered `<fn>.swift_validation` theorem and report any axiom outside `permittedAxioms`.
-/
def unpermittedAxioms : MetaM (List (Name × List Name)) := do
  let environment ← getEnv
  let mut found := []
  for component in (registeredComponents environment).toList do
    for function in component.functions do
      let theoremName := function.leanName ++ `swift_validation
      if environment.contains theoremName then
        let axioms := (← collectAxioms theoremName).toList.filter (!permittedAxioms.contains ·)
        unless axioms.isEmpty do
          found := found ++ [(theoremName, axioms)]
  return found.mergeSort fun first second => first.1.toString ≤ second.1.toString

/--
You run `require_validated_models` after importing all derived components to fail elaboration if any model function lacks a clean `swift_validation` proof.
-/
syntax (name := requireValidatedModels) "require_validated_models" : command

/--
The command elaborator runs `elaborateRequireValidatedModels` on `require_validated_models` to check both `unvalidatedModelFunctions` and `unpermittedAxioms`.
-/
@[command_elab requireValidatedModels]
def elaborateRequireValidatedModels : CommandElab := fun _ => do
  let missing ← liftTermElabM unvalidatedModelFunctions
  unless missing.isEmpty do
    let lines := missing.map fun (module, name) => m!"{name} in {module}"
    throwError "require_validated_models: these functions of derived model files have no validation theorem:{indentD (MessageData.joinSep lines Format.line)}"
  let unpermitted ← liftTermElabM unpermittedAxioms
  unless unpermitted.isEmpty do
    let lines := unpermitted.map fun (theoremName, axioms) => m!"{theoremName} uses {axioms}"
    throwError "require_validated_models: these validation theorems use axioms other than propext, Classical.choice, and Quot.sound:{indentD (MessageData.joinSep lines Format.line)}"

end Transpiler
