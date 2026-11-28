import Coverage
import Swift.Interpreter

namespace Transpiler

class Encode (Source : Type) where
  encode : Source → Swift.Value

export Encode (encode)

instance : Encode Bool := ⟨.boolean⟩

instance : Encode Nat := ⟨.integer⟩

instance : Encode String := ⟨.string⟩

instance : Encode Unit := ⟨fun _ => .tuple []⟩

instance : Encode Empty := ⟨fun impossible => nomatch impossible⟩

instrumented
def encodeOption {Wrapped : Type} [Encode Wrapped] : Option Wrapped → Swift.Value
  | some wrapped => .enumCase "some" [encode wrapped]
  | none => .enumCase "none" []

instance {Wrapped : Type} [Encode Wrapped] : Encode (Option Wrapped) := ⟨encodeOption⟩

instance {First Second : Type} [Encode First] [Encode Second] : Encode (First × Second) :=
  ⟨fun pair => .tuple [encode pair.1, encode pair.2]⟩

instance {Element : Type} [Encode Element] : Encode (List Element) :=
  ⟨fun elements => .array (elements.map encode)⟩

instrumented
def encodeExcept {Failure Success : Type} [Encode Failure] [Encode Success] :
    Except Failure Success → Swift.Value
  | .ok success => .enumCase "success" [encode success]
  | .error failure => .enumCase "failure" [encode failure]

instance {Failure Success : Type} [Encode Failure] [Encode Success] : Encode (Except Failure Success) :=
  ⟨encodeExcept⟩

end Transpiler
