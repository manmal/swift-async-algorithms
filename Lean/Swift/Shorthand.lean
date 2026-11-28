import Swift.Syntax

namespace Swift

instance : Coe Expr Argument := ⟨.mk none⟩

def nilLiteral : Expr :=
  .literal .nil

def call (callee : Expr) (arguments : List Argument := []) : Expr :=
  .call callee arguments .sameLine none

def callOnOwnLines (callee : Expr) (arguments : List Argument) : Expr :=
  .call callee arguments .ownLines none

def callWithTrailingClosure (callee : Expr) (arguments : List Argument) (closure : Closure) : Expr :=
  .call callee arguments .sameLine (some closure)

def labeled (label : String) (value : Expr) : Argument :=
  .mk (some label) value

end Swift
