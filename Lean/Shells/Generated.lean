import Swift.Printer
import Swift.Shorthand

open Swift

namespace Shells

def generatedNotice : String :=
  "Lean generates this file with \"lake exe transpile write\". Do not edit it."

def generated (file : SourceFile) : SourceFile :=
  { file with declarations := .comment generatedNotice :: .blankLine :: file.declarations }

def transitionStatements (core : Ty) : List Stmt := [
  .binding .letKeyword "step" none (call (.member (.typeReference core) "transition") ["state", "event"]),
  .assignment "state" (.member "step" "1")
]

def lockedTransition (core : Ty) : Expr :=
  callWithTrailingClosure (.member "state" "withLock") []
    (.mk (.parameters ["state"]) (.lines (transitionStatements core ++ [.returnStatement (.member "step" "0")])))

def caseLines (patterns : List Pattern) (body : List Stmt) : SwitchCase :=
  .mk patterns (.lines body)

end Shells
