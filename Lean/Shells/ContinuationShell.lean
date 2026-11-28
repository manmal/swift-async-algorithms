import Shells.Generated

/-!
# Cancellable Continuation Shell Generator

In this file, we generate the Swift `CancellableContinuation<Success>` class shell around `CancellableContinuationCore`.
The generated class guards `Core.State` inside a `Synchronization.Mutex` and executes raw continuation resumptions outside the lock.

## Refinement Boundary

- **Proved by refinement theorems** (`Refinement.ContinuationShell`): `send(_:)` (`send_refines_transition`) and `resume(returning:)` (`resume_refines_transition`) match `CancellableContinuation.transition` under `Swift.Interpreter`.
- **Trusted without refinement theorems**: `wait()` and `waitUnlessCancelled()` suspend the calling Swift task through `withCheckedThrowingContinuation` and `withTaskCancellationHandler`, which `Swift.Interpreter` does not model. The empty `init()` and `Synchronization.Mutex` atomicity are also trusted.

Main definitions:
- `ContinuationShell`: configuration for the generated continuation class.
- `ContinuationShell.send` and `ContinuationShell.resumeDeclaration`: the proved lock-and-dispatch methods.
- `ContinuationShell.sourceFile`: assembles the complete Swift class file.
-/

open Swift

namespace Shells

/--
You supply a `ContinuationShell` configuration to generate a Swift cancellable continuation class around a derived core.
-/
structure ContinuationShell where
  /-- The generated Swift class name and output filename stem. -/
  name : String
  /-- The generic `Success` type parameter name. -/
  success : String
  /-- The derived core `enum` name (for example `"CancellableContinuationCore"`). -/
  core : String
  /-- The Swift expression constructed and thrown when task cancellation wins the race. -/
  cancellationError : Expr

/--
The generator calls `ContinuationShell.coreType` to specialize `shell.core` with `CheckedContinuation<Success, any Error>` and `Success`.
-/
def ContinuationShell.coreType (shell : ContinuationShell) : Ty :=
  .named shell.core [.named "CheckedContinuation" [shell.success, .existential "Error"], shell.success]

/--
The generator uses `ContinuationShell.waitForRaw` to build the trusted `withCheckedThrowingContinuation` call that forwards `.wait(raw)` into `send`.
-/
def ContinuationShell.waitForRaw : Expr :=
  callWithTrailingClosure "withCheckedThrowingContinuation" []
    (.mk (.parameters ["raw"]) (.inline (.expression (call "send" [call (.implicitMember "wait") ["raw"]]))))

/--
The generator calls `ContinuationShell.sendBody` to run `Core.transition` under `state.withLock`, execute any raw continuation resumption outside the lock, and return the delivery Boolean.
-/
def ContinuationShell.sendBody (shell : ContinuationShell) : List Stmt := [
      .binding .letKeyword "action" none (lockedTransition "Core"),
      .switchStatement "action" [
        caseLines [.enumCase "nothing" []] [.returnStatement (.literal (.boolean false))],
        caseLines [.enumCase "resume" [.enumCase "returning" [.valueBinding "raw", .valueBinding "value"]]] [
          .expression (call (.member "raw" "resume") [labeled "returning" "value"]),
          .returnStatement (.literal (.boolean false))
        ],
        caseLines [.enumCase "resume" [.enumCase "throwing" [.valueBinding "raw"]]] [
          .expression (call (.member "raw" "resume") [labeled "throwing" shell.cancellationError]),
          .returnStatement (.literal (.boolean false))
        ],
        caseLines [.enumCase "report" [.valueBinding "delivered"]] [.returnStatement "delivered"],
        caseLines [.enumCase "deliver" [.valueBinding "raw", .valueBinding "value"]] [
          .expression (call (.member "raw" "resume") [labeled "returning" "value"]),
          .returnStatement (.literal (.boolean true))
        ],
        caseLines [.enumCase "trap" [.valueBinding "message"]] [.expression (call "preconditionFailure" ["message"])]
      ]
    ]

/--
The generator calls `ContinuationShell.send` to emit the internal `@discardableResult func send(_ event: Core.Event) -> Bool` declaration refined by `send_refines_transition`.
-/
def ContinuationShell.send (shell : ContinuationShell) : Decl :=
  .function
    { attributes := ["discardableResult"], name := .function "send",
      parameters := [{ label := some "_", name := "event", type := .member "Core" "Event" }], result := some "Bool" }
    (.lines shell.sendBody)

/--
The generator uses `ContinuationShell.resumeBody` as the single-expression body of `resume(returning:)` that calls `send(.resume(value))`.
-/
def ContinuationShell.resumeBody : List Stmt :=
  [.expression (call "send" [call (.implicitMember "resume") ["value"]])]

/--
The generator calls `ContinuationShell.resumeDeclaration` to emit `public func resume(returning value: Success) -> Bool`, refined by `resume_refines_transition`.
-/
def ContinuationShell.resumeDeclaration (shell : ContinuationShell) : Decl :=
  .function
    { attributes := ["discardableResult"], modifiers := ["public"], name := .function "resume",
      parameters := [{ label := some "returning", name := "value", type := shell.success }],
      result := some "Bool" }
    (.lines ContinuationShell.resumeBody)

/--
You call `ContinuationShell.sourceFile` to assemble the complete generated Swift class file including `wait`, `waitUnlessCancelled`, `resume(returning:)`, and `send`.
-/
def ContinuationShell.sourceFile (shell : ContinuationShell) : SourceFile :=
  generated {
    path := shell.name ++ ".swift"
    declarations := [
      .importModule "Synchronization",
      .blankLine,
      .type
        { modifiers := ["public", "final"], keyword := .classKeyword, name := shell.name,
          genericParameters := [{ name := shell.success, constraint := some "Sendable" }], inheritance := ["Sendable"] }
        ([
          .typeAlias [] "Core" shell.coreType,
          .storedProperty
            { keyword := .letKeyword, name := "state",
              initializer := some (call (.typeReference (.named "Mutex" [.member "Core" "State"])) [Argument.mk none (.implicitMember "idle")]) },
          .function { modifiers := ["public"], name := .initializer } (.lines []),
          .function { modifiers := ["public"], name := .function "wait", isAsync := true, result := some shell.success }
            (.lines [.expression (.tryOperator .force (.awaitOperator ContinuationShell.waitForRaw))]),
          .function
            { modifiers := ["public"], name := .function "waitUnlessCancelled", isAsync := true, throws := .untyped,
              result := some shell.success }
            (.lines [.expression (.tryOperator .propagate (.awaitOperator (callOnOwnLines "withTaskCancellationHandler" [
              labeled "operation" (.closure (.mk .none (.inline (.expression
                (.tryOperator .propagate (.awaitOperator ContinuationShell.waitForRaw)))))),
              labeled "onCancel" (.closure (.mk .none (.inline (.expression (call "send" [Argument.mk none (.implicitMember "cancel")])))))
            ])))]),
          shell.resumeDeclaration,
          shell.send
        ].intersperse .blankLine)
    ]
  }

end Shells
