import Shells.ContinuationShell
import Shells.LockedShell
import Shells.IteratorShell

open Swift

namespace Shells

def cancellableContinuation : ContinuationShell where
  name := "CancellableContinuation"
  success := "Success"
  core := "CancellableContinuationCore"
  cancellationError := call "CancellationError"

def asyncMutexTryLock : LockedMethod :=
  { attributes := ["discardableResult"], name := "tryLock", isAsync := false, returnsOutput := true,
    failure := .impossible, event := .implicitMember "tryLock" }

def asyncMutexUnlock : LockedMethod :=
  { name := "unlock", isAsync := false, returnsOutput := false, failure := .impossible,
    event := .implicitMember "unlock" }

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

def baseElement : Ty :=
  .member "Base" "Element"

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

def resultOf (success failure : Ty) : Ty :=
  .named "Result" [success, failure]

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
