import Coverage
import Shells.Generated

/-!
# AsyncSequence Iterator Shell Generator

In this file, we generate Swift `AsyncSequence` and nested `Iterator` shells around derived iterator state machine cores.
Each generated `Iterator.next(isolation:)` loops over `Core.transition`, emits or throws on terminal actions, and pulls from the optional upstream iterator on `.pull`.

## Refinement Boundary

- **Proved by refinement theorems** (`Refinement.IteratorDriver` and `Refinement.IteratorShells`): `Iterator.next(isolation:)` (`IteratorShell.nextBody`) matches `Primitives.callNext` for every sequence shell (`FinishedSequence`, `AsyncSingleSequence`, `AsyncPairwiseSequence`, `UnwrapResultSequence`) within its proved pull limit.
- **Trusted without refinement theorems**: `Iterator.next()` (the forwarding overload `nextWithoutIsolation`), `makeAsyncIterator()`, sequence initializers, `Sendable` extensions, convenience `AsyncSequence` extensions, and Swift's runtime task suspension on `await upstream.next(isolation:)`.

Main definitions:
- `Upstream` and `IteratorShell`: configuration for an iterator shell with or without an upstream `AsyncSequence`.
- `IteratorShell.loopBody`, `IteratorShell.nextBody`, and `IteratorShell.next`: the proved driver loop and `next(isolation:)` method.
- `IteratorShell.sourceFile`: assembles the complete Swift sequence file.
-/

open Swift

namespace Shells

/--
You supply an `Upstream` value inside `IteratorShell` when the sequence pulls elements from an underlying `AsyncSequence`.
-/
structure Upstream where
  /-- The stored property name of the upstream sequence and its iterator. -/
  name : String
  /-- The Swift type of the upstream sequence. -/
  sequence : Ty
  /-- Whether `upstream.next(isolation:)` requires `try` to propagate upstream errors. -/
  throwing : Bool

/--
You supply an `IteratorShell` configuration to generate a public Swift `AsyncSequence` type and its nested `Iterator`.
-/
structure IteratorShell where
  /-- The generated Swift `struct` name and output filename stem. -/
  name : String
  /-- Generic type parameters on the sequence `struct`. -/
  genericParameters : List GenericParameter
  /-- Protocols conformed to directly on the sequence `struct`. -/
  inheritance : List Ty
  /-- Optional `where`-clause constraints on the sequence `struct`. -/
  whereClause : List Requirement := []
  /-- Custom stored properties, typealiases, and initializers placed inside the sequence `struct`. -/
  members : List Decl
  /-- Optional upstream sequence configuration (`none` for source sequences with no upstream). -/
  upstream : Option Upstream
  /-- The specialized derived core `enum` type (for example `AsyncPairwiseSequenceCore<Base.Element>`). -/
  core : Ty
  /-- The specialized `IteratorStateMachineCore<...>` type that defines `IteratorEvent`. -/
  event : Ty
  /-- The initial `Core.State` expression passed to `Iterator` in `makeAsyncIterator()`. -/
  initialState : Expr
  /-- The emitted Swift `Element` type. -/
  element : Ty
  /-- Optional typed failure `Failure` (`none` for non-throwing iterators). -/
  failure : Option Ty
  /-- Whether `Core.transition` can return `.emit` (omits unreachable `case .emit` when `false` for `Never` elements). -/
  emits : Bool
  /-- Whether `Core.transition` can return `.fail` (omits unreachable `case .fail` when `false` for `Never` failures). -/
  fails : Bool
  /-- Extra top-level Swift extensions appended after the sequence `struct`. -/
  extensions : List Decl

instrumented
/--
The generator calls `tryIf` to prefix `expression` with `try` when `throwing` is `true` and leave it bare otherwise.
-/
def tryIf (throwing : Bool) (expression : Expr) : Expr :=
  if throwing then .tryOperator .propagate expression else expression

instrumented
/--
The generator calls `failureThrows` to map an optional `Failure` type to `.never` or `.typed failure`.
-/
def failureThrows : Option Ty → Throws
  | none => .never
  | some failure => .typed failure

instrumented
/--
The generator calls `IteratorShell.pulled` to build the expression supplied to `.pulled(...)` on a `.pull` action.

Without an upstream sequence, the expression is `nil`.
With an upstream sequence, the expression awaits `upstream.next(isolation: actor)` with `try` when `upstream.throwing` is `true`.
-/
def IteratorShell.pulled (shell : IteratorShell) : Expr :=
  match shell.upstream with
  | none => nilLiteral
  | some upstream =>
    tryIf upstream.throwing (.awaitOperator (call (.member upstream.name "next") [labeled "isolation" "actor"]))

instrumented
/--
The generator calls `IteratorShell.upstreamProperties` to emit the stored upstream sequence property when `shell.upstream` is present.
-/
def IteratorShell.upstreamProperties (shell : IteratorShell) : List Decl :=
  match shell.upstream with
  | none => []
  | some upstream => [.storedProperty { keyword := .letKeyword, name := upstream.name, type := some upstream.sequence }]

instrumented
/--
The generator calls `IteratorShell.iteratorArguments` to build the `Iterator(...)` initializer arguments inside `makeAsyncIterator()`.
-/
def IteratorShell.iteratorArguments (shell : IteratorShell) : List Argument :=
  match shell.upstream with
  | none => [labeled "state" shell.initialState]
  | some upstream =>
    [labeled "state" shell.initialState, labeled upstream.name (call (.member upstream.name "makeAsyncIterator"))]

instrumented
/--
The generator calls `IteratorShell.iteratorProperties` to emit the mutable `state` property and optional mutable upstream iterator property on `Iterator`.
-/
def IteratorShell.iteratorProperties (shell : IteratorShell) : List Decl :=
  .storedProperty { keyword := .varKeyword, name := "state", type := some (.member shell.core "State") } ::
    match shell.upstream with
    | none => []
    | some upstream =>
      [.storedProperty { keyword := .varKeyword, name := upstream.name, type := some (.member upstream.sequence "AsyncIterator") }]

instrumented
/--
The generator calls `IteratorShell.cases` to build the `switch` cases over `IteratorAction`, omitting `.emit` or `.fail` when `shell.emits` or `shell.fails` is `false`.
-/
def IteratorShell.cases (shell : IteratorShell) : List SwitchCase :=
  (if shell.emits then [caseLines [.enumCase "emit" [.valueBinding "output"]] [.returnStatement "output"]] else [])
    ++ [caseLines [.enumCase "finish" []] [.returnStatement nilLiteral]]
    ++ (if shell.fails then [caseLines [.enumCase "fail" [.valueBinding "failure"]] [.throwStatement "failure"]] else [])
    ++ [caseLines [.enumCase "pull" []] [.assignment "event" (call (.implicitMember "pulled") [shell.pulled])]]

/--
The generator calls `IteratorShell.loopBody` to build one iteration of the `while true` loop: step `Core.transition` and dispatch on the returned action.
-/
def IteratorShell.loopBody (shell : IteratorShell) : List Stmt :=
  transitionStatements shell.core ++ [.switchStatement (.member "step" "0") shell.cases]

/--
The generator calls `IteratorShell.nextBody` to initialize `event` to `.next` and run `loopBody` until an action returns or throws.
-/
def IteratorShell.nextBody (shell : IteratorShell) : List Stmt := [
  .binding .varKeyword "event" none (.member (.typeReference (.member shell.event "IteratorEvent")) "next"),
  .whileStatement (.expression (.literal (.boolean true))) shell.loopBody
]

/--
The generator calls `IteratorShell.next` to emit `public mutating func next(isolation actor: isolated (any Actor)?) async ...`, refined by `Refinement.IteratorDriver`.
-/
def IteratorShell.next (shell : IteratorShell) : Decl :=
  .function
    { modifiers := ["public", "mutating"], name := .function "next",
      parameters := [{ label := some "isolation", name := "actor", type := .isolated (.optional (.existential "Actor")) }],
      isAsync := true, throws := failureThrows shell.failure, result := some (.optional shell.element) }
    (.lines shell.nextBody)

/--
The generator calls `IteratorShell.nextWithoutIsolation` to emit the trusted forwarding overload `next()` that calls `next(isolation: nil)`.
-/
def IteratorShell.nextWithoutIsolation (shell : IteratorShell) : Decl :=
  .function
    { modifiers := ["public", "mutating"], name := .function "next", isAsync := true, throws := failureThrows shell.failure,
      result := some (.optional shell.element) }
    (.lines [.expression (tryIf shell.failure.isSome (.awaitOperator (call "next" [labeled "isolation" nilLiteral])))])

/--
You call `IteratorShell.sourceFile` to assemble the complete generated Swift `AsyncSequence` file, its nested `Iterator`, and its trailing extensions.
-/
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
