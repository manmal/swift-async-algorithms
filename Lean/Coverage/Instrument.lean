import Lean
import Coverage.Hit

import Lean
import Coverage.Hit

/-!
# Branch Coverage Instrument

In this file, we define the `instrumented` command prefix and the `registered_branches%` term elaborator.
When the option `coverage.instrument` is `true`, the instrument rewrites every `match` arm and every `if` branch inside an `instrumented` command to call `Coverage.hit`.
At the same time, the instrument records each branch identifier in a persistent environment extension.
The coverage runner later compares executed branches against all registered branches.

Main definitions:
- `coverage.instrument`: build option that enables or disables syntax instrumentation.
- `branchExtension`: persistent environment extension that stores registered branch identifiers across imported modules.
- `registerBranch`, `wrapBranch`, and `instrumentSyntax`: syntax rewriters that locate and wrap `match` arms and `if` branches.
- `instrumented` and `registered_branches%`: custom command prefix and term elaborator for instrumented code and the coverage report.
-/

open Lean Elab Command

namespace Coverage

/--
You set `coverage.instrument` to `true` (with `-Kcoverage=true`) so the `instrumented` prefix rewrites branches with `Coverage.hit`.

When the option is `false` (the default), the `instrumented` prefix elaborates the definition without any change.
-/
register_option coverage.instrument : Bool := {
  defValue := false
  descr := "wrap each `match` arm and each `if` branch of an `instrumented` command with `Coverage.hit`"
}

/--
The instrument stores every registered branch identifier in `branchExtension` so downstream modules inherit the full branch list.
-/
initialize branchExtension : SimplePersistentEnvExtension String (Array String) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun imported => imported.foldl (· ++ ·) #[]
  }

/--
The instrument calls `registerBranch` to build a unique `module:line:column:kind` identifier from `position`, record it in `branchExtension`, and return it as a string literal.
-/
def registerBranch (kind : String) (position : Syntax) : CommandElabM (TSyntax `str) := do
  let fileMap ← getFileMap
  let location := fileMap.toPosition (position.getPos?.getD 0)
  let branch := s!"{← getMainModule}:{location.line}:{location.column}:{kind}"
  modifyEnv (branchExtension.addEntry · branch)
  return Syntax.mkStrLit branch

/--
The instrument calls `wrapBranch` to register `body` under `kind` and wrap `body` inside `Coverage.hit` with a thunk.

The thunk delays evaluation of `body` until `Coverage.hit` emits the trace line.
-/
def wrapBranch (kind : String) (body : Syntax) : CommandElabM Syntax := do
  let branch ← registerBranch kind body
  `(Coverage.hit $branch fun _ => $(⟨body⟩))

/--
The instrument calls `instrumentSyntax` to traverse `syntaxTree` bottom up and wrap each `match` arm and each `if` branch.

For `matchAlt` nodes, the instrument wraps argument index 3 (the arm body).
For `termIfThenElse` nodes, the instrument wraps argument index 3 (the `then` branch) and argument index 5 (the `else` branch).
All other syntax nodes stay unchanged after recursive traversal of their children.
-/
partial def instrumentSyntax (syntaxTree : Syntax) : CommandElabM Syntax := do
  match syntaxTree with
  | .node info kind arguments =>
    let arguments ← arguments.mapM instrumentSyntax
    if kind == ``Lean.Parser.Term.matchAlt then
      return .node info kind (arguments.set! 3 (← wrapBranch "arm" arguments[3]!))
    else if kind == ``termIfThenElse then
      let arguments := arguments.set! 3 (← wrapBranch "then" arguments[3]!)
      return .node info kind (arguments.set! 5 (← wrapBranch "else" arguments[5]!))
    else
      return .node info kind arguments
  | other => return other

/--
You place `instrumented` before a command declaration so the system wraps its `match` arms and `if` branches when `coverage.instrument` is `true`.

When `coverage.instrument` is `false`, the system elaborates `definition` directly with zero overhead and no change to kernel proofs.
-/
elab "instrumented " definition:command : command => do
  if coverage.instrument.get (← getOptions) then
    elabCommand (← instrumentSyntax definition)
  else
    elabCommand definition

/--
The coverage report uses `registered_branches%` to splice the list of all branch identifiers from `branchExtension` into a Lean term at elaboration time.
-/
elab "registered_branches%" : term => do
  return toExpr (branchExtension.getState (← getEnv)).toList

end Coverage
