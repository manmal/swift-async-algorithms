import Shells.ContinuationShell
import Shells.LockedShell
import Shells.IteratorShell

/-!
# Concrete Swift Shell Specifications

In this file, we instantiate the shell generators for all six public Swift concurrency components.
Each definition specifies the Swift API surface, generic constraints, extensions, and core wiring for one component.

## Refinement Boundary

- `cancellableContinuation`: `send` and `resume(returning:)` have refinement proofs in `Refinement.ContinuationShell`. `wait` and `waitUnlessCancelled` suspend tasks and are trusted.
- `asyncMutex`: `advance`, synchronous `run`, `tryLock`, `unlock`, and the non-waiting fast path of asynchronous `run` have refinement proofs in `Refinement.AsyncMutexShell`. `lock`, `lockUnlessCancelled`, `withLock`, `withLockUnlessCancelled`, and the `.wait` branch of asynchronous `run` suspend tasks or use `defer`/`do ... catch` and are trusted.
- `finishedSequence`, `asyncSingleSequence`, `asyncPairwiseSequence`, and `unwrapResultSequence`: `Iterator.next(isolation:)` has refinement proofs in `Refinement.IteratorShells`. Initializers, `makeAsyncIterator()`, `next()` forwarding wrappers, and `AsyncSequence` extension helpers (`pairwise`, `unwrapResult`) are trusted.

Main definitions:
- `cancellableContinuation`: specification for `CancellableContinuation.swift`.
- `asyncMutexTryLock`, `asyncMutexUnlock`, and `asyncMutex`: specification for `AsyncMutex.swift`.
- `finishedSequence`, `asyncSingleSequence`, `asyncPairwiseSequence`, and `unwrapResultSequence`: specifications for the four generated `AsyncSequence` files.
-/

open Swift

namespace Shells

/--
The generator uses `cancellableContinuation` to emit `CancellableContinuation.swift` around `CancellableContinuationCore`.
-/
def cancellableContinuation : ContinuationShell where
  name := "CancellableContinuation"
  success := "Success"
  core := "CancellableContinuationCore"
  cancellationError := call "CancellationError"

/--
The generator uses `asyncMutexTryLock` to emit `AsyncMutex.tryLock() -> Bool`, refined by `asyncMutex_tryLock_refines_driveTask`.
-/
def asyncMutexTryLock : LockedMethod :=
  { attributes := ["discardableResult"], name := "tryLock", isAsync := false, returnsOutput := true,
    failure := .impossible, event := .implicitMember "tryLock" }

/--
The generator uses `asyncMutexUnlock` to emit `AsyncMutex.unlock()`, refined by `asyncMutex_unlock_refines_driveTask`.
-/
def asyncMutexUnlock : LockedMethod :=
  { name := "unlock", isAsync := false, returnsOutput := false, failure := .impossible,
    event := .implicitMember "unlock" }

/--
The generator uses `asyncMutex` to emit `AsyncMutex.swift` around `AsyncMutexCore<CancellableContinuation<Void>>`.

We prove refinement theorems for `tryLock`, `unlock`, `advance`, synchronous `run`, and non-waiting asynchronous `run`.
We trust `lock`, `lockUnlessCancelled`, `withLock`, and `withLockUnlessCancelled` because they suspend tasks or use `defer`.
-/
def asyncMutex : LockedShell where
  name := "AsyncMutex"
  core := "AsyncMutexCore"
  coreArguments := [.named "CancellableContinuation" ["Void"]]
  output := "Bool"
  handle := .named "CancellableContinuation" ["Void"]
  methods := [
    { name := "lock", isAsync := true, returnsOutput := false, failure := .impossible,
      event := call (.implicitMember "lock") [Argument.mk none (.literal (.boolean false))] },
    { name := "lockUnlessCancelled", isAsync := true, returnsOutput := false,
      failure := .converted (call "CancellationError"), event := call (.implicitMember "lock") [Argument.mk none (.literal (.boolean true))] },
    asyncMutexTryLock,
    asyncMutexUnlock
  ]
  members := [
    .function
      { modifiers := ["nonisolated(nonsending)", "public"], name := .function "withLock",
        genericParameters := ["Result", { name := "Failure", constraint := some "Error" }],
        parameters := [{ label := some "_", name := "operation", type := .function [] true (.typed "Failure") "Result" }],
        isAsync := true, throws := .typed "Failure", result := some "Result" }
      (.lines [
        .expression (.awaitOperator (call "lock")),
        .deferStatement (.inline (.expression (call "unlock"))),
        .returnStatement (.tryOperator .propagate (.awaitOperator (call "operation")))
      ]),
    .function
      { modifiers := ["nonisolated(nonsending)", "public"], name := .function "withLockUnlessCancelled",
        genericParameters := ["Result"],
        parameters := [{ label := some "_", name := "operation", type := .function [] true .untyped "Result" }],
        isAsync := true, throws := .untyped, result := some "Result" }
      (.lines [
        .expression (.tryOperator .propagate (.awaitOperator (call "lockUnlessCancelled"))),
        .deferStatement (.inline (.expression (call "unlock"))),
        .returnStatement (.tryOperator .propagate (.awaitOperator (call "operation")))
      ])
  ]

/--
The generator uses `finishedSequence` to emit `FinishedSequence.swift`, a non-throwing, non-emitting sequence refined by `finishedSequence_next_refines_callNext`.
-/
def finishedSequence : IteratorShell where
  name := "FinishedSequence"
  genericParameters := []
  inheritance := ["AsyncSequence", "Sendable"]
  members := [.function { modifiers := ["public"], name := .initializer } (.lines [])]
  upstream := none
  core := "FinishedSequenceCore"
  event := .named "IteratorStateMachineCore" ["Never", "Never"]
  initialState := call (.typeReference (.member "FinishedSequenceCore" "State"))
  element := "Never"
  failure := none
  emits := false
  fails := false
  extensions := []

/--
The generator uses `asyncSingleSequence` to emit `AsyncSingleSequence.swift`, a one-element sequence refined by `asyncSingleSequence_next_refines_callNext`.
-/
def asyncSingleSequence : IteratorShell where
  name := "AsyncSingleSequence"
  genericParameters := ["Element", { name := "Failure", constraint := some "Error" }]
  inheritance := ["AsyncSequence"]
  members := [
    .storedProperty { keyword := .letKeyword, name := "element", type := some "Element" },
    .function
      { modifiers := ["public"], name := .initializer,
        parameters := [
          { label := some "_", name := "element", type := "Element" },
          { label := some "_", name := "failureType", type := .member "Failure" "Type",
            defaultValue := some (.member "Failure" "self") }
        ] }
      (.lines [.assignment (.member "self" "element") "element"])
  ]
  upstream := none
  core := .named "AsyncSingleSequenceCore" ["Element"]
  event := .named "IteratorStateMachineCore" ["Never", "Never"]
  initialState := call (.typeReference (.member (.named "AsyncSingleSequenceCore" ["Element"]) "State"))
    [labeled "element" "element"]
  element := "Element"
  failure := some "Failure"
  emits := true
  fails := false
  extensions := [
    .type
      { keyword := .extensionKeyword, name := "AsyncSingleSequence",
        whereClause := [.sameType "Failure" "Never"] }
      [.function
        { modifiers := ["public"], name := .initializer, parameters := [{ label := some "_", name := "element", type := "Element" }] }
        (.lines [.assignment (.member "self" "element") "element"])],
    .type
      { keyword := .extensionKeyword, name := "AsyncSingleSequence", inheritance := ["Sendable"],
        whereClause := [.conformance "Element" "Sendable"] }
      []
  ]

/--
The shell specifications use `baseElement` as shorthand for the Swift member type `Base.Element`.
-/
def baseElement : Ty :=
  .member "Base" "Element"

/--
The generator uses `asyncPairwiseSequence` to emit `AsyncPairwiseSequence.swift` and `AsyncSequence.pairwise()`, refined by `asyncPairwiseSequence_next_refines_callNext`.
-/
def asyncPairwiseSequence : IteratorShell where
  name := "AsyncPairwiseSequence"
  genericParameters := [{ name := "Base", constraint := some "AsyncSequence" }]
  inheritance := ["AsyncSequence"]
  members := [.typeAlias ["public"] "Element" (.tuple [.optional baseElement, baseElement])]
  upstream := some { name := "base", sequence := "Base", throwing := true }
  core := .named "AsyncPairwiseSequenceCore" [baseElement]
  event := .named "IteratorStateMachineCore" [baseElement, "Never"]
  initialState := call (.typeReference (.member (.named "AsyncPairwiseSequenceCore" [baseElement]) "State"))
  element := .tuple [.optional baseElement, baseElement]
  failure := some (.member "Base" "Failure")
  emits := true
  fails := false
  extensions := [
    .type
      { keyword := .extensionKeyword, name := "AsyncPairwiseSequence", inheritance := ["Sendable"],
        whereClause := [.conformance "Base" "Sendable", .conformance baseElement "Sendable"] }
      [],
    .type { keyword := .extensionKeyword, name := "AsyncSequence" } [
      .function
        { modifiers := ["public"], name := .function "pairwise", result := some (.named "AsyncPairwiseSequence" ["Self"]) }
        (.lines [.expression (call "AsyncPairwiseSequence" [labeled "base" "self"])])
    ]
  ]

/--
The shell specifications use `resultOf` to construct the Swift type `Result<success, failure>`.
-/
def resultOf (success failure : Ty) : Ty :=
  .named "Result" [success, failure]

/--
The generator uses `unwrapResultSequence` to emit `UnwrapResultSequence.swift` and `AsyncSequence.unwrapResult()`, refined by `unwrapResultSequence_next_refines_callNext`.
-/
def unwrapResultSequence : IteratorShell where
  name := "UnwrapResultSequence"
  genericParameters := [{ name := "Upstream", constraint := some "AsyncSequence" }, "Success",
    { name := "Failure", constraint := some "Error" }]
  inheritance := ["AsyncSequence"]
  whereClause := [
    .sameType (.member "Upstream" "Element") (resultOf "Success" "Failure"),
    .sameType (.member "Upstream" "Failure") "Never"
  ]
  members := [.typeAlias ["public"] "Element" "Success"]
  upstream := some { name := "upstream", sequence := "Upstream", throwing := false }
  core := .named "UnwrapResultSequenceCore" ["Success", "Failure"]
  event := .named "IteratorStateMachineCore" [resultOf "Success" "Failure", "Never"]
  initialState := call (.typeReference (.member (.named "UnwrapResultSequenceCore" ["Success", "Failure"]) "State"))
  element := "Success"
  failure := some "Failure"
  emits := true
  fails := true
  extensions := [
    .type
      { keyword := .extensionKeyword, name := "UnwrapResultSequence", inheritance := ["Sendable"],
        whereClause := [.conformance "Upstream" "Sendable"] }
      [],
    .type
      { keyword := .extensionKeyword, name := "AsyncSequence",
        whereClause := [.sameType "Failure" "Never"] }
      [.function
        { modifiers := ["public"], name := .function "unwrapResult",
          genericParameters := ["Success", { name := "ResultFailure", constraint := some "Error" }],
          result := some (.named "UnwrapResultSequence" ["Self", "Success", "ResultFailure"]),
          whereClause := [.sameType "Element" (resultOf "Success" "ResultFailure")] }
        (.lines [.expression (call "UnwrapResultSequence" [labeled "upstream" "self"])])]
  ]

end Shells
