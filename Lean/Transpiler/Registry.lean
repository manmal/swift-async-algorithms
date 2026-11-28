import Lean

open Lean

namespace Transpiler

structure TypeEntry where
  leanName : Name
  swiftName : String
  arity : Nat
  deriving Inhabited, Repr

structure FunctionEntry where
  leanName : Name
  swiftName : String
  typeArity : Nat
  explicitArity : Nat
  deriving Inhabited, Repr

structure ComponentEntry where
  namespaceName : Name
  swiftName : String
  arity : Nat
  types : List TypeEntry
  functions : List FunctionEntry
  deriving Inhabited, Repr

initialize componentExtension : SimplePersistentEnvExtension ComponentEntry (Array ComponentEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun imported => imported.foldl (· ++ ·) #[]
  }

def registeredComponents (environment : Environment) : Array ComponentEntry :=
  componentExtension.getState environment

def findComponent? (environment : Environment) (namespaceName : Name) : Option ComponentEntry :=
  (registeredComponents environment).find? (·.namespaceName == namespaceName)

def findForeignType? (environment : Environment) (leanName : Name) : Option (ComponentEntry × TypeEntry) :=
  (registeredComponents environment).findSome? fun component =>
    (component.types.find? (·.leanName == leanName)).map (component, ·)

def findForeignFunction? (environment : Environment) (leanName : Name) :
    Option (ComponentEntry × FunctionEntry) :=
  (registeredComponents environment).findSome? fun component =>
    (component.functions.find? (·.leanName == leanName)).map (component, ·)

end Transpiler
