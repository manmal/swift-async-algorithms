import Coverage
import Shells.Generated

/-!
# Locked State Machine Shell Generator

In this file, we generate a Swift `final class` shell around a derived `LockedStateMachine` core and `Synchronization.Mutex`.
The generated class splits non-suspending state machine steps (`advance`) from task suspension (`asynchronousRun`) so every non-suspending step stays pure enough for sequential refinement proofs.

## Refinement Boundary

- **Proved by refinement theorems** (`Refinement.LockedShell` and `Refinement.AsyncMutexShell`): `advance(_:)`, synchronous `run(_:)`, synchronous public methods with `failure = .impossible` (such as `tryLock()` and `unlock()`), and the non-waiting fast path of asynchronous `run(_:)` all refine `LockedStateMachine.driveTask`.
- **Trusted without refinement theorems**: the `.wait` suspension branch of asynchronous `run(_:)` (which calls `handle.wait()` or `handle.waitUnlessCancelled()` inside `do ... catch`), asynchronous public wrappers (`lock`, `lockUnlessCancelled`), extra `members` (such as `withLock` using `defer`), `init()`, and `Synchronization.Mutex` mutual exclusion.

Main definitions:
- `FailureMapping`, `LockedMethod`, and `LockedShell`: configuration for a locked component shell and its public methods.
- `LockedShell.advance`, `LockedShell.synchronousRun`, and `LockedShell.asynchronousRun`: the synchronous step loop and the sync/async driver methods.
- `LockedShell.sourceFile`: assembles the complete Swift class file.
-/

open Swift

namespace Shells

/--
The generator uses `FailureMapping` to choose whether a public `LockedMethod` force-unwraps `run` (`try!`) or converts any `Core.Failure` into a public Swift error.
-/
inductive FailureMapping where
  /-- The method never fails under the client protocol, so the shell wraps `run` in `try!`. -/
  | impossible
  /-- The method catches `Core.Failure` in `do ... catch` and throws `error` (for example `CancellationError()`). -/
  | converted (error : Expr)

/--
You supply one `LockedMethod` for each public API method that submits a top-level event into `run`.
-/
structure LockedMethod where
  /-- Optional Swift attributes such as `@discardableResult`. -/
  attributes : List Attribute := []
  /-- The public Swift method name. -/
  name : String
  /-- Whether the method is `async` and calls asynchronous `run(_:)`. -/
  isAsync : Bool
  /-- Whether the method returns `shell.output` (`true`) or discards it with `_ = ...` (`false`). -/
  returnsOutput : Bool
  /-- How the method handles `Core.Failure` thrown by `run(_:)`. -/
  failure : FailureMapping
  /-- The `Core.Event` expression submitted to `run(_:)`. -/
  event : Expr

/--
You supply a `LockedShell` configuration to generate a thread-safe Swift class around a derived locked state machine core.
-/
structure LockedShell where
  /-- The generated Swift class name and output filename stem. -/
  name : String
  /-- The derived core `enum` name (for example `"AsyncMutexCore"`). -/
  core : String
  /-- Generic type arguments passed to `core` inside `typealias Core = ...`. -/
  coreArguments : List Ty
  /-- The `Output` Swift type returned by `run(_:)`. -/
  output : Ty
  /-- The continuation handle Swift type (for example `CancellableContinuation<Void>`). -/
  handle : Ty
  /-- Public methods generated from `LockedMethod` descriptors. -/
  methods : List LockedMethod
  /-- Additional hand-described Swift member declarations (such as `withLock` helpers). -/
  members : List Decl

instrumented
/--
The generator calls `LockedMethod.runCall` to build `try`/`try!` with optional `await` around `run(event)`.
-/
def LockedMethod.runCall (method : LockedMethod) (mode : TryMode) : Expr :=
  if method.isAsync then .tryOperator mode (.awaitOperator (call "run" [method.event]))
  else .tryOperator mode (call "run" [method.event])

instrumented
/--
The generator calls `LockedMethod.deliver` to emit either `return run` or `_ = run` depending on `method.returnsOutput`.
-/
def LockedMethod.deliver (method : LockedMethod) (run : Expr) : Stmt :=
  if method.returnsOutput then .returnStatement run else .assignment "_" run

instrumented
/--
The generator calls `LockedMethod.result` to return `some shell.output` when `method.returnsOutput` is `true` and `none` otherwise.
-/
def LockedMethod.result (shell : LockedShell) (method : LockedMethod) : Option Ty :=
  if method.returnsOutput then some shell.output else none

instrumented
/--
The generator calls `FailureMapping.throws` to emit no `throws` clause for `.impossible` and untyped `throws` for `.converted`.
-/
def FailureMapping.throws : FailureMapping → Throws
  | .impossible => .never
  | .converted _ => .untyped

instrumented
/--
The generator calls `LockedMethod.body` to build the statement body of a public method from its `FailureMapping`.

In `Refinement.LockedShell`, we prove `synchronousMethod_refines_driveTask` for synchronous `.impossible` bodies.
Asynchronous or `.converted` (`do ... catch`) bodies are trusted.
-/
def LockedMethod.body (method : LockedMethod) : List Stmt :=
  match method.failure with
  | .impossible => [method.deliver (method.runCall .force)]
  | .converted error => [.doCatch [method.deliver (method.runCall .propagate)] [.throwStatement error]]

/--
The generator calls `LockedMethod.declaration` to assemble one public method `Swift.Decl` on `shell`.
-/
def LockedMethod.declaration (shell : LockedShell) (method : LockedMethod) : Decl :=
  .function
    { attributes := method.attributes, modifiers := ["public"], name := .function method.name,
      isAsync := method.isAsync, throws := method.failure.throws, result := method.result shell }
    (.lines method.body)

/--
The generator calls `LockedShell.stop` to emit the private `enum Stop` that reports whether `advance` completed, failed, or must suspend on a handle.
-/
def LockedShell.stop (shell : LockedShell) : Decl :=
  .type { keyword := .enumKeyword, name := "Stop" } [
    .enumCase "complete" [shell.output],
    .enumCase "fail" [.member "Core" "Failure"],
    .enumCase "wait" [shell.handle, "Bool", .member "Core" "Context"]
  ]

/--
The generator calls `LockedShell.advanceLoopBody` to build one non-suspending driver step inside `advance(_:)`.

The loop runs `Core.transition` under `state.withLock`, traps on `.trap`, and returns `Stop` on `.complete`, `.fail`, or `.wait`.
On `.create` or `.resume`, the loop executes the action outside the lock and updates `event` for the next iteration.
-/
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

/--
The generator calls `LockedShell.advanceBody` to seed `event` from `firstEvent` and loop over `advanceLoopBody`.
-/
def LockedShell.advanceBody (shell : LockedShell) : List Stmt := [
  .binding .varKeyword "event" none "firstEvent",
  .whileStatement (.expression (.literal (.boolean true))) shell.advanceLoopBody
]

/--
The generator calls `LockedShell.advance` to emit `func advance(_ firstEvent: Core.Event) -> Stop`, refined by `advance_refines_driveTask`.
-/
def LockedShell.advance (shell : LockedShell) : Decl :=
  .function
    { name := .function "advance", parameters := [{ label := some "_", name := "firstEvent", type := .member "Core" "Event" }],
      result := some "Stop" }
    (.lines shell.advanceBody)

/--
The generator calls `LockedShell.synchronousRunBody` to run `advance(event)` and return, throw, or trap if the core requests `.wait`.
-/
def LockedShell.synchronousRunBody (shell : LockedShell) : List Stmt := [
      .switchStatement (call "advance" ["event"]) [
        caseLines [.enumCase "complete" [.valueBinding "output"]] [.returnStatement "output"],
        caseLines [.enumCase "fail" [.valueBinding "failure"]] [.throwStatement "failure"],
        caseLines [.enumCase "wait" [.wildcard, .wildcard, .wildcard]] [.expression (call "preconditionFailure"
          [Argument.mk none (.literal (.string (shell.name ++ " received a wait action outside of an asynchronous call.")))])]
      ]
    ]

/--
The generator calls `LockedShell.synchronousRun` to emit synchronous `func run(_ event: Core.Event) throws(Core.Failure) -> Output`, refined by `synchronousRun_refines_driveTask`.
-/
def LockedShell.synchronousRun (shell : LockedShell) : Decl :=
  .function
    { name := .function "run", parameters := [{ label := some "_", name := "event", type := .member "Core" "Event" }],
      throws := .typed (.member "Core" "Failure"), result := some shell.output }
    (.lines shell.synchronousRunBody)

/--
The generator calls `LockedShell.waited` to emit the trusted post-suspension step `stop = advance(.waited(handle, .outcome, context))`.
-/
def LockedShell.waited (outcome : String) : Stmt :=
  .assignment "stop" (call "advance" [call (.implicitMember "waited") ["handle", Argument.mk none (.implicitMember outcome), "context"]])

/--
The generator calls `LockedShell.asynchronousRun` to emit asynchronous `func run(_ event: Core.Event) async throws(Core.Failure) -> Output`.

We prove `asynchronousRun_refines_driveTask_without_wait` for the fast path when `advance` does not return `.wait`.
The `.wait` branch suspends the task on `handle.wait()` or `handle.waitUnlessCancelled()` and is trusted.
-/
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

/--
You call `LockedShell.sourceFile` to assemble the generated Swift class file with `Core.Failure: Error`, public methods, `members`, `advance`, and both `run` overloads.
-/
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
