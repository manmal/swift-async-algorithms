import Swift.Printer
import Swift.Shorthand

/-!
# Shared Shell Generation Helpers

In this file, we define shared Swift syntax builders used by all shell generators in `Shells/`.
These helpers prepend the generated-file banner comment and build the standard `transition` call, `withLock` wrapper, and multi-line `switch` cases.
Because this module contains only syntax constructors, refinement theorems prove properties of the specific shells that invoke these helpers.

Main definitions:
- `generatedNotice` and `generated`: prepend the do-not-edit header comment to each generated `Swift.SourceFile`.
- `transitionStatements` and `lockedTransition`: invoke `Core.transition(state, event)` and store the next state.
- `caseLines`: constructs one multi-line `Swift.SwitchCase`.
-/

open Swift

namespace Shells

/--
The shell generators prepend `generatedNotice` as a top comment in every generated shell file.
-/
def generatedNotice : String :=
  "Lean generates this file with \"lake exe transpile write\". Do not edit it."

/--
The shell generators call `generated` to prepend `generatedNotice` and a blank line to `file.declarations`.
-/
def generated (file : SourceFile) : SourceFile :=
  { file with declarations := .comment generatedNotice :: .blankLine :: file.declarations }

/--
The shell generators call `transitionStatements` to build the two-statement sequence that runs `core.transition(state, event)` and writes `step.1` back to `state`.
-/
def transitionStatements (core : Ty) : List Stmt := [
  .binding .letKeyword "step" none (call (.member (.typeReference core) "transition") ["state", "event"]),
  .assignment "state" (.member "step" "1")
]

/--
The shell generators call `lockedTransition` to run `transitionStatements core` inside `state.withLock { state in ... }` and return the action `step.0`.
-/
def lockedTransition (core : Ty) : Expr :=
  callWithTrailingClosure (.member "state" "withLock") []
    (.mk (.parameters ["state"]) (.lines (transitionStatements core ++ [.returnStatement (.member "step" "0")])))

/--
The shell generators call `caseLines` to build one `Swift.SwitchCase` whose body prints as indented statement lines.
-/
def caseLines (patterns : List Pattern) (body : List Stmt) : SwitchCase :=
  .mk patterns (.lines body)

end Shells
