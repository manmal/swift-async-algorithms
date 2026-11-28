import Coverage
import Swift.Printer
import Transpiler.Encode

/-!
# Certified Swift Components

In this file, we define the proof-carrying structures that enforce the rule "no proof, no Swift".
A `CertifiedFunction` packages a derived `Swift.Decl` together with its `validation` statement and a kernel-checked `proof`.
Because `Component` accepts only `List CertifiedFunction`, the printer and the `transpile` command can emit only Swift functions whose equivalence to Lean has a proof.

Main definitions:
- `CertifiedFunction`: pairs one derived Swift function declaration with its validation theorem.
- `Component`: packages a Swift namespace `enum`, its nested types, its certified functions, and its `Sendable` extensions.
- `Component.declaration`, `Component.declarations`, `Component.sourceFile`, and `Component.print`: assemble and print the Swift declarations.
-/

open Swift

namespace Transpiler

/--
The transpiler uses `CertifiedFunction` to enforce "no proof, no Swift" by pairing each derived function declaration with its validation proof.
-/
structure CertifiedFunction where
  /-- The derived Swift `static func` declaration. -/
  declaration : Decl
  /-- The proposition that `Swift.denoteFunction` on `declaration` equals the Lean function on all encoded inputs. -/
  validation : Decl → Prop
  /-- A Lean proof of `validation declaration`, checked by the kernel before any Swift output exists. -/
  proof : validation declaration

/--
The transpiler uses `Component` to hold a complete derived Swift namespace `enum` ready for printing and file output.
-/
structure Component where
  /-- The Swift namespace `enum` name (for example `"AsyncMutexCore"`). -/
  name : String
  /-- Generic type parameters on the namespace `enum`, with `: Error` constraints where `Result` requires them. -/
  genericParameters : List GenericParameter
  /-- Derived nested `struct` and `enum` declarations inside the namespace. -/
  types : List Decl
  /-- Derived `static func` declarations, each certified by a validation proof. -/
  functions : List CertifiedFunction
  /-- Conditional `Sendable` conformance extensions emitted after the namespace `enum`. -/
  conformances : List Decl

instrumented
/--
The transpiler calls `separated` to insert `.blankLine` between adjacent member declarations without a leading or trailing blank line.
-/
def separated : List Decl → List Decl
  | [] => []
  | [declaration] => [declaration]
  | declaration :: rest => declaration :: .blankLine :: separated rest

/--
The transpiler calls `Component.declaration` to wrap `component.types` and all certified function declarations inside the component's Swift `enum`.
-/
def Component.declaration (component : Component) : Decl :=
  .type { keyword := .enumKeyword, name := component.name, genericParameters := component.genericParameters }
    (separated (component.types ++ component.functions.map (·.declaration)))

/--
The transpiler calls `Component.declarations` to place `component.declaration` first and separate each `Sendable` conformance extension with a blank line.
-/
def Component.declarations (component : Component) : List Decl :=
  component.declaration :: component.conformances.flatMap fun conformance => [.blankLine, conformance]

/--
You call `Component.sourceFile` to wrap `component.declarations` into a `Swift.SourceFile` targeting relative `path`.
-/
def Component.sourceFile (component : Component) (path : String) : SourceFile :=
  { path, declarations := component.declarations }

/--
You call `Component.print` to render `component.declarations` into Swift source text.
-/
def Component.print (component : Component) : String :=
  Decl.printLines 0 component.declarations

end Transpiler
