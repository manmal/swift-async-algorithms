import Coverage
import Swift.Interpreter

/-!
# Lean-to-Swift Value Encoding

In this file, we define the `Encode` type class and its base instances for standard Lean types.
Validation and refinement theorems use `Encode.encode` to map Lean inputs and outputs into `Swift.Value` for `Swift.Interpreter`.
When `derive_swift` runs on a component, the transpiler generates matching `Encode` instances for each derived structure and inductive type.

Main definitions:
- `Encode`: type class that maps a Lean type into `Swift.Value`.
- `encodeOption` and `encodeExcept`: explicit encodings for `Option` (`some`/`none`) and `Except` (`success`/`failure`).
-/

namespace Transpiler

/--
You implement `Encode Source` to define how values of Lean type `Source` map to runtime `Swift.Value` representations in `Swift.Interpreter`.
-/
class Encode (Source : Type) where
  /-- Maps one Lean value of type `Source` to its `Swift.Value` encoding. -/
  encode : Source → Swift.Value

export Encode (encode)

/--
The transpiler encodes Lean `Bool` directly as `Swift.Value.boolean`.
-/
instance : Encode Bool := ⟨.boolean⟩

/--
The transpiler encodes Lean `Nat` directly as `Swift.Value.integer`.
-/
instance : Encode Nat := ⟨.integer⟩

/--
The transpiler encodes Lean `String` directly as `Swift.Value.string`.
-/
instance : Encode String := ⟨.string⟩

/--
The transpiler encodes Lean `Unit` as the empty Swift tuple `Swift.Value.tuple []` (`Void`).
-/
instance : Encode Unit := ⟨fun _ => .tuple []⟩

/--
The transpiler encodes Lean `Empty` (`Swift.Never`) vacuously by case elimination.
-/
instance : Encode Empty := ⟨fun impossible => nomatch impossible⟩

instrumented
/--
The transpiler calls `encodeOption` to map `Option Wrapped` to explicit `.enumCase "some" [_]` or `.enumCase "none" []` values with no implicit promotion.
-/
def encodeOption {Wrapped : Type} [Encode Wrapped] : Option Wrapped → Swift.Value
  | some wrapped => .enumCase "some" [encode wrapped]
  | none => .enumCase "none" []

/--
The transpiler encodes `Option Wrapped` with `encodeOption`.
-/
instance {Wrapped : Type} [Encode Wrapped] : Encode (Option Wrapped) := ⟨encodeOption⟩

/--
The transpiler encodes Lean pairs `First × Second` as two-element Swift tuples.
-/
instance {First Second : Type} [Encode First] [Encode Second] : Encode (First × Second) :=
  ⟨fun pair => .tuple [encode pair.1, encode pair.2]⟩

/--
The transpiler encodes Lean `List Element` as `Swift.Value.array` with each element encoded in order.
-/
instance {Element : Type} [Encode Element] : Encode (List Element) :=
  ⟨fun elements => .array (elements.map encode)⟩

instrumented
/--
The transpiler calls `encodeExcept` to map `Except.ok` to Swift `Result.success` and `Except.error` to Swift `Result.failure`.
-/
def encodeExcept {Failure Success : Type} [Encode Failure] [Encode Success] :
    Except Failure Success → Swift.Value
  | .ok success => .enumCase "success" [encode success]
  | .error failure => .enumCase "failure" [encode failure]

/--
The transpiler encodes `Except Failure Success` with `encodeExcept`.
-/
instance {Failure Success : Type} [Encode Failure] [Encode Success] : Encode (Except Failure Success) :=
  ⟨encodeExcept⟩

end Transpiler
