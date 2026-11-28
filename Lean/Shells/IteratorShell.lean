import Coverage
import Shells.Generated

open Swift

namespace Shells

structure Upstream where
  name : String
  sequence : Ty
  throwing : Bool

structure IteratorShell where
  name : String
  genericParameters : List GenericParameter
  inheritance : List Ty
  whereClause : List Requirement := []
  members : List Decl
  upstream : Option Upstream
  core : Ty
  event : Ty
  initialState : Expr
  element : Ty
  failure : Option Ty
  emits : Bool
  fails : Bool
  extensions : List Decl

instrumented
def tryIf (throwing : Bool) (expression : Expr) : Expr :=
  if throwing then .tryOperator .propagate expression else expression

instrumented
def failureThrows : Option Ty → Throws
  | none => .never
  | some failure => .typed failure

instrumented
def IteratorShell.pulled (shell : IteratorShell) : Expr :=
  match shell.upstream with
  | none => nilLiteral
  | some upstream =>
    tryIf upstream.throwing (.awaitOperator (call (.member upstream.name "next") [labeled "isolation" "actor"]))

instrumented
def IteratorShell.upstreamProperties (shell : IteratorShell) : List Decl :=
  match shell.upstream with
  | none => []
  | some upstream => [.storedProperty { keyword := .letKeyword, name := upstream.name, type := some upstream.sequence }]

instrumented
def IteratorShell.iteratorArguments (shell : IteratorShell) : List Argument :=
  match shell.upstream with
  | none => [labeled "state" shell.initialState]
  | some upstream =>
    [labeled "state" shell.initialState, labeled upstream.name (call (.member upstream.name "makeAsyncIterator"))]

instrumented
def IteratorShell.iteratorProperties (shell : IteratorShell) : List Decl :=
  .storedProperty { keyword := .varKeyword, name := "state", type := some (.member shell.core "State") } ::
    match shell.upstream with
    | none => []
    | some upstream =>
      [.storedProperty { keyword := .varKeyword, name := upstream.name, type := some (.member upstream.sequence "AsyncIterator") }]

instrumented
def IteratorShell.cases (shell : IteratorShell) : List SwitchCase :=
  (if shell.emits then [caseLines [.enumCase "emit" [.valueBinding "output"]] [.returnStatement "output"]] else [])
    ++ [caseLines [.enumCase "finish" []] [.returnStatement nilLiteral]]
    ++ (if shell.fails then [caseLines [.enumCase "fail" [.valueBinding "failure"]] [.throwStatement "failure"]] else [])
    ++ [caseLines [.enumCase "pull" []] [.assignment "event" (call (.implicitMember "pulled") [shell.pulled])]]

def IteratorShell.loopBody (shell : IteratorShell) : List Stmt :=
  transitionStatements shell.core ++ [.switchStatement (.member "step" "0") shell.cases]

def IteratorShell.nextBody (shell : IteratorShell) : List Stmt := [
  .binding .varKeyword "event" none (.member (.typeReference (.member shell.event "IteratorEvent")) "next"),
  .whileStatement (.expression (.literal (.boolean true))) shell.loopBody
]

def IteratorShell.next (shell : IteratorShell) : Decl :=
  .function
    { modifiers := ["public", "mutating"], name := .function "next",
      parameters := [{ label := some "isolation", name := "actor", type := .isolated (.optional (.existential "Actor")) }],
      isAsync := true, throws := failureThrows shell.failure, result := some (.optional shell.element) }
    (.lines shell.nextBody)

def IteratorShell.nextWithoutIsolation (shell : IteratorShell) : Decl :=
  .function
    { modifiers := ["public", "mutating"], name := .function "next", isAsync := true, throws := failureThrows shell.failure,
      result := some (.optional shell.element) }
    (.lines [.expression (tryIf shell.failure.isSome (.awaitOperator (call "next" [labeled "isolation" nilLiteral])))])

def IteratorShell.sourceFile (shell : IteratorShell) : SourceFile :=
  generated {
    path := shell.name ++ ".swift"
    declarations := [
      .type
        { modifiers := ["public"], keyword := .structKeyword, name := shell.name,
          genericParameters := shell.genericParameters, inheritance := shell.inheritance,
          whereClause := shell.whereClause }
        ((shell.members ++ shell.upstreamProperties ++ ([
          .function { modifiers := ["public"], name := .function "makeAsyncIterator", result := some "Iterator" }
            (.lines [.expression (call "Iterator" shell.iteratorArguments)]),
          .type
            { modifiers := ["public"], keyword := .structKeyword, name := "Iterator", inheritance := ["AsyncIteratorProtocol"] }
            (shell.iteratorProperties ++ [.blankLine, shell.next, .blankLine, shell.nextWithoutIsolation])
        ] : List Decl)).intersperse .blankLine)
    ] ++ shell.extensions.flatMap fun extension => [.blankLine, extension]
  }

end Shells
