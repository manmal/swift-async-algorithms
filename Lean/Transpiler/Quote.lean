import Lean
import Swift.Syntax
import Transpiler.Term

/-!
# Syntax and IR Quoting (`ToExpr`)

In this file, we derive `Lean.ToExpr` instances for all `Swift.Syntax` types and all `Transpiler.Term` intermediate representation types.
The command elaborator in `Transpiler.Command` calls `toExpr` during `derive_swift` to embed derived AST values as kernel definitions.
Because `deriving instance` commands do not accept documentation comments, this module uses line comments for the two derived groups.
-/

open Lean

-- `ToExpr` instances for `Swift.Syntax` types so `derive_swift` can store derived Swift AST values in kernel definitions.

deriving instance ToExpr for Swift.Ty, Swift.Throws

deriving instance ToExpr for Swift.Attribute

deriving instance ToExpr for Swift.GenericParameter

deriving instance ToExpr for Swift.Requirement

deriving instance ToExpr for Swift.Literal

deriving instance ToExpr for Swift.Pattern

deriving instance ToExpr for Swift.TryMode

deriving instance ToExpr for Swift.BindingKeyword

deriving instance ToExpr for Swift.ClosureHeader

deriving instance ToExpr for Swift.ArgumentLayout

deriving instance ToExpr for Swift.Expr, Swift.Argument, Swift.Closure, Swift.Block, Swift.Stmt,
  Swift.Condition, Swift.SwitchCase

deriving instance ToExpr for Swift.Parameter

deriving instance ToExpr for Swift.TypeKeyword

deriving instance ToExpr for Swift.TypeHeader

deriving instance ToExpr for Swift.FunctionName

deriving instance ToExpr for Swift.FunctionHeader

deriving instance ToExpr for Swift.StoredProperty

deriving instance ToExpr for Swift.Decl

-- `ToExpr` instances for `Transpiler.Term` IR types so `derive_swift` can store `swiftComponentTerm` for inspection and tests.

deriving instance ToExpr for Transpiler.TypeTerm

deriving instance ToExpr for Transpiler.PatternTerm

deriving instance ToExpr for Transpiler.BinaryOperator

deriving instance ToExpr for Transpiler.Callee

deriving instance ToExpr for Transpiler.Term, Transpiler.Alternative

deriving instance ToExpr for Transpiler.FieldTerm

deriving instance ToExpr for Transpiler.CaseTerm

deriving instance ToExpr for Transpiler.FunctionTerm

deriving instance ToExpr for Transpiler.DeclarationTerm

deriving instance ToExpr for Transpiler.ComponentTerm
