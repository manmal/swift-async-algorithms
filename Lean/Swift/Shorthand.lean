import Swift.Syntax

/-!
# Swift Syntax Shorthand

In this file, we define short constructor helpers and coercions for building `Swift.Expr` and `Swift.Argument` values.
The transpiler and shell generators use these helpers to build Swift calls and literals without repeated constructor arguments.

Main definitions:
- `nilLiteral`: constructs the Swift `nil` literal expression.
- `call`, `callOnOwnLines`, and `callWithTrailingClosure`: construct common forms of `Expr.call`.
- `labeled`: constructs one labeled call argument.
-/

namespace Swift

/--
You use this coercion to pass an `Expr` directly as an unlabeled `Argument` in a call list.
-/
instance : Coe Expr Argument := ⟨.mk none⟩

/--
You use `nilLiteral` to construct the Swift `nil` literal expression.
-/
def nilLiteral : Expr :=
  .literal .nil

/--
You use `call` to construct a call expression with arguments on one line and no trailing closure.
-/
def call (callee : Expr) (arguments : List Argument := []) : Expr :=
  .call callee arguments .sameLine none

/--
You use `callOnOwnLines` to construct a call expression whose printer places each argument on its own indented line.
-/
def callOnOwnLines (callee : Expr) (arguments : List Argument) : Expr :=
  .call callee arguments .ownLines none

/--
You use `callWithTrailingClosure` to construct a call expression with single-line arguments and one trailing closure.
-/
def callWithTrailingClosure (callee : Expr) (arguments : List Argument) (closure : Closure) : Expr :=
  .call callee arguments .sameLine (some closure)

/--
You use `labeled` to construct a call argument with an explicit Swift argument `label`.
-/
def labeled (label : String) (value : Expr) : Argument :=
  .mk (some label) value

end Swift
