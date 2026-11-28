import Lean

/-!
# Derived Component Registry

In this file, we define the persistent environment extension that records every component derived with `derive_swift`.
Downstream components query this registry during reification so they can reference foreign derived types and call foreign derived functions across modules.
The auditor in `Transpiler.Validated` also reads this registry to check that every derived model file validated all of its functions.

Main definitions:
- `TypeEntry`, `FunctionEntry`, and `ComponentEntry`: metadata stored for each derived component.
- `componentExtension`: persistent environment extension that preserves derived components across imports.
- `registeredComponents`, `findComponent?`, `findForeignType?`, and `findForeignFunction?`: lookup helpers over the registry.
-/

open Lean

namespace Transpiler

/--
The registry stores one `TypeEntry` for each structure or inductive type derived inside a component.
-/
structure TypeEntry where
  /-- The fully qualified Lean declaration name. -/
  leanName : Name
  /-- The nested Swift type name inside its component `enum`. -/
  swiftName : String
  /-- The number of explicit type parameters on the Lean type. -/
  arity : Nat
  deriving Inhabited, Repr

/--
The registry stores one `FunctionEntry` for each pure function derived inside a component.
-/
structure FunctionEntry where
  /-- The fully qualified Lean function name. -/
  leanName : Name
  /-- The Swift `static func` name inside its component `enum`. -/
  swiftName : String
  /-- The number of leading implicit type parameters on the Lean function. -/
  typeArity : Nat
  /-- The number of explicit value parameters after the type parameters. -/
  explicitArity : Nat
  deriving Inhabited, Repr

/--
The registry stores one `ComponentEntry` for each `derive_swift` invocation.
-/
structure ComponentEntry where
  /-- The Lean namespace that owns the derived declarations. -/
  namespaceName : Name
  /-- The Swift namespace `enum` name. -/
  swiftName : String
  /-- The number of generic type parameters on the Swift namespace `enum`. -/
  arity : Nat
  /-- All types derived in this component. -/
  types : List TypeEntry
  /-- All functions derived in this component. -/
  functions : List FunctionEntry
  deriving Inhabited, Repr

/--
The transpiler stores all derived `ComponentEntry` values in `componentExtension` so later modules can import and reference them.
-/
initialize componentExtension : SimplePersistentEnvExtension ComponentEntry (Array ComponentEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun imported => imported.foldl (· ++ ·) #[]
  }

/--
You call `registeredComponents` to read every `ComponentEntry` recorded in `environment`.
-/
def registeredComponents (environment : Environment) : Array ComponentEntry :=
  componentExtension.getState environment

/--
The transpiler calls `findComponent?` to look up a derived component by its Lean `namespaceName`.
-/
def findComponent? (environment : Environment) (namespaceName : Name) : Option ComponentEntry :=
  (registeredComponents environment).find? (·.namespaceName == namespaceName)

/--
The transpiler calls `findForeignType?` to resolve a Lean type name declared in an already-derived component.
-/
def findForeignType? (environment : Environment) (leanName : Name) : Option (ComponentEntry × TypeEntry) :=
  (registeredComponents environment).findSome? fun component =>
    (component.types.find? (·.leanName == leanName)).map (component, ·)

/--
The transpiler calls `findForeignFunction?` to resolve a Lean function name declared in an already-derived component.
-/
def findForeignFunction? (environment : Environment) (leanName : Name) :
    Option (ComponentEntry × FunctionEntry) :=
  (registeredComponents environment).findSome? fun component =>
    (component.functions.find? (·.leanName == leanName)).map (component, ·)

end Transpiler
