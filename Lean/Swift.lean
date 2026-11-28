import Swift.Syntax
import Swift.Printer
import Swift.Shorthand
import Swift.Interpreter

/-!
# Swift Target Language

In this file, we re-export the Swift syntax tree, constructor helpers, source printer, and Lean interpreter.
The transpiler and shell generators build values of the syntax types in `Swift.Syntax`.
The printer renders those trees to `.swift` source files, and the validation and refinement proofs evaluate those trees with `Swift.Interpreter`.
-/
