import Lean
import Transpiler.Registry

open Lean Elab Command Meta

namespace Transpiler

def consumedNames (component : ComponentEntry) : List Name :=
  component.types.map (·.leanName) ++ component.functions.map (·.leanName)

def hasDefinitionAncestor (environment : Environment) : Name → Bool
  | .str parent _ => (environment.find? parent matches some (.defnInfo _)) || hasDefinitionAncestor environment parent
  | .num parent _ => hasDefinitionAncestor environment parent
  | .anonymous => false

def generatedNames : List String :=
  ["swiftComponentTerm", "swiftGenericParameters", "swiftConformances", "swiftComponent", "swiftDeclaration"]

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

def moduleConstants (environment : Environment) : Option ModuleIdx → List Name
  | some index => (environment.header.moduleData[index.toNat]?.map (·.constNames.toList)).getD []
  | none => environment.constants.map₂.toList.map (·.1)

def moduleLabel (environment : Environment) : Option ModuleIdx → Name
  | some index => (environment.header.moduleNames[index.toNat]?).getD `unknown
  | none => environment.mainModule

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

def permittedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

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

syntax (name := requireValidatedModels) "require_validated_models" : command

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
