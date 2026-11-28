import Coverage
import Shells.Generated

open Swift

namespace Shells

inductive FailureMapping where
  | impossible
  | converted (error : Expr)

structure LockedMethod where
  attributes : List Attribute := []
  name : String
  isAsync : Bool
  returnsOutput : Bool
  failure : FailureMapping
  event : Expr

structure LockedShell where
  name : String
  core : String
  coreArguments : List Ty
  output : Ty
  handle : Ty
  methods : List LockedMethod
  members : List Decl

instrumented
def LockedMethod.runCall (method : LockedMethod) (mode : TryMode) : Expr :=
  if method.isAsync then .tryOperator mode (.awaitOperator (call "run" [method.event]))
  else .tryOperator mode (call "run" [method.event])

instrumented
def LockedMethod.deliver (method : LockedMethod) (run : Expr) : Stmt :=
  if method.returnsOutput then .returnStatement run else .assignment "_" run

instrumented
def LockedMethod.result (shell : LockedShell) (method : LockedMethod) : Option Ty :=
  if method.returnsOutput then some shell.output else none

instrumented
def FailureMapping.throws : FailureMapping → Throws
  | .impossible => .never
  | .converted _ => .untyped

instrumented
def LockedMethod.body (method : LockedMethod) : List Stmt :=
  match method.failure with
  | .impossible => [method.deliver (method.runCall .force)]
  | .converted error => [.doCatch [method.deliver (method.runCall .propagate)] [.throwStatement error]]

def LockedMethod.declaration (shell : LockedShell) (method : LockedMethod) : Decl :=
  .function
    { attributes := method.attributes, modifiers := ["public"], name := .function method.name,
      isAsync := method.isAsync, throws := method.failure.throws, result := method.result shell }
    (.lines method.body)

def LockedShell.stop (shell : LockedShell) : Decl :=
  .type { keyword := .enumKeyword, name := "Stop" } [
    .enumCase "complete" [shell.output],
    .enumCase "fail" [.member "Core" "Failure"],
    .enumCase "wait" [shell.handle, "Bool", .member "Core" "Context"]
  ]

def LockedShell.advanceLoopBody (shell : LockedShell) : List Stmt := [
        .binding .letKeyword "action" none (lockedTransition "Core"),
        .switchStatement "action" [
          caseLines [.enumCase "complete" [.valueBinding "output"]]
            [.returnStatement (call (.implicitMember "complete") ["output"])],
          caseLines [.enumCase "fail" [.valueBinding "failure"]]
            [.returnStatement (call (.implicitMember "fail") ["failure"])],
          caseLines [.enumCase "trap" [.valueBinding "message"]] [.expression (call "preconditionFailure" ["message"])],
          caseLines [.enumCase "create" [.valueBinding "context"]]
            [.assignment "event" (call (.implicitMember "created") [call (.typeReference shell.handle), "context"])],
          caseLines [.enumCase "wait" [.valueBinding "handle", .valueBinding "cancellable", .valueBinding "context"]]
            [.returnStatement (call (.implicitMember "wait") ["handle", "cancellable", "context"])],
          caseLines [.enumCase "resume" [.valueBinding "handle", .valueBinding "context"]]
            [.assignment "event" (call (.implicitMember "resumed")
              ["handle", call (.member "handle" "resume") [labeled "returning" (.tuple [])], "context"])]
        ]
      ]

def LockedShell.advanceBody (shell : LockedShell) : List Stmt := [
  .binding .varKeyword "event" none "firstEvent",
  .whileStatement (.expression (.literal (.boolean true))) shell.advanceLoopBody
]

def LockedShell.advance (shell : LockedShell) : Decl :=
  .function
    { name := .function "advance", parameters := [{ label := some "_", name := "firstEvent", type := .member "Core" "Event" }],
      result := some "Stop" }
    (.lines shell.advanceBody)

def LockedShell.synchronousRunBody (shell : LockedShell) : List Stmt := [
      .switchStatement (call "advance" ["event"]) [
        caseLines [.enumCase "complete" [.valueBinding "output"]] [.returnStatement "output"],
        caseLines [.enumCase "fail" [.valueBinding "failure"]] [.throwStatement "failure"],
        caseLines [.enumCase "wait" [.wildcard, .wildcard, .wildcard]] [.expression (call "preconditionFailure"
          [Argument.mk none (.literal (.string (shell.name ++ " received a wait action outside of an asynchronous call.")))])]
      ]
    ]

def LockedShell.synchronousRun (shell : LockedShell) : Decl :=
  .function
    { name := .function "run", parameters := [{ label := some "_", name := "event", type := .member "Core" "Event" }],
      throws := .typed (.member "Core" "Failure"), result := some shell.output }
    (.lines shell.synchronousRunBody)

def LockedShell.waited (outcome : String) : Stmt :=
  .assignment "stop" (call "advance" [call (.implicitMember "waited") ["handle", Argument.mk none (.implicitMember outcome), "context"]])

def LockedShell.asynchronousRun (shell : LockedShell) : Decl :=
  .function
    { name := .function "run", parameters := [{ label := some "_", name := "event", type := .member "Core" "Event" }],
      isAsync := true, throws := .typed (.member "Core" "Failure"), result := some shell.output }
    (.lines [
      .binding .varKeyword "stop" none (call "advance" ["event"]),
      .whileStatement (.expression (.literal (.boolean true))) [
        .switchStatement "stop" [
          caseLines [.enumCase "complete" [.valueBinding "output"]] [.returnStatement "output"],
          caseLines [.enumCase "fail" [.valueBinding "failure"]] [.throwStatement "failure"],
          caseLines [.enumCase "wait" [.valueBinding "handle", .valueBinding "cancellable", .valueBinding "context"]] [
            .ifStatement (.expression "cancellable")
              [.doCatch
                [.expression (.tryOperator .propagate (.awaitOperator (call (.member "handle" "waitUnlessCancelled")))),
                  LockedShell.waited "resumed"]
                [LockedShell.waited "cancelled"]]
              [.expression (.awaitOperator (call (.member "handle" "wait"))), LockedShell.waited "resumed"]
          ]
        ]
      ]
    ])

def LockedShell.sourceFile (shell : LockedShell) : SourceFile :=
  generated {
    path := shell.name ++ ".swift"
    declarations := [
      .importModule "Synchronization",
      .blankLine,
      .type { keyword := .extensionKeyword, name := shell.core ++ ".Failure", inheritance := ["Error"] } [],
      .blankLine,
      .type { modifiers := ["public", "final"], keyword := .classKeyword, name := shell.name, inheritance := ["Sendable"] }
        ((([
          .typeAlias [] "Core" (.named shell.core shell.coreArguments),
          shell.stop,
          .storedProperty
            { keyword := .letKeyword, name := "state",
              initializer := some (call (.typeReference (.named "Mutex" [.member "Core" "State"]))
                [call (.typeReference (.member "Core" "State"))]) },
          .function { modifiers := ["public"], name := .initializer } (.lines [])
        ] : List Decl) ++ shell.methods.map (LockedMethod.declaration shell) ++ shell.members
          ++ [shell.advance, shell.synchronousRun, shell.asynchronousRun]).intersperse Decl.blankLine)
    ]
  }

end Shells
