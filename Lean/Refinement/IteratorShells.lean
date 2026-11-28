import Refinement.IteratorDriver
import Derived.FinishedSequence
import Derived.AsyncSingleSequence
import Derived.AsyncPairwiseSequence
import Derived.UnwrapResultSequence
import Operators.FinishedSequence.Theorems
import Operators.AsyncSingleSequence.Theorems
import Operators.AsyncPairwiseSequence.Theorems
import Operators.UnwrapResultSequence.Theorems

/-!
# Concrete Iterator Shell Refinements

In this file, we instantiate `Refinement.IteratorDriver` for all four generated `AsyncSequence` shells.
Each theorem combines the component's `swift_validation` theorem, its `PullsAtMost` theorem, and its `IteratorShell` definition to prove end-to-end equivalence between `Iterator.next(isolation:)` and `Primitives.callNext`.

Main laws:
- `finishedSequence_next_refines_callNext`: `FinishedSequence.Iterator.next(isolation:)` completes in at most 0 pulls (`loopLimit ≥ 1`).
- `asyncSingleSequence_next_refines_callNext`: `AsyncSingleSequence.Iterator.next(isolation:)` completes in at most 0 pulls (`loopLimit ≥ 1`).
- `asyncPairwiseSequence_next_refines_callNext`: `AsyncPairwiseSequence.Iterator.next(isolation:)` completes in at most 1 pull (`loopLimit ≥ 2`).
- `unwrapResultSequence_next_refines_callNext`: `UnwrapResultSequence.Iterator.next(isolation:)` completes in at most 1 pull (`loopLimit ≥ 2`).
-/

open Swift Transpiler Primitives Shells

namespace Refinement

/--
The refinement proof builds `finishedSequenceProgram` with `FinishedSequenceCore.transition` bound to its validated denotation and loop bound `loopLimit`.
-/
def finishedSequenceProgram (loopLimit : Nat) : Program :=
  { functions := [("FinishedSequenceCore.transition", FinishedSequence.transition.swiftDenotation)],
    loopLimit := loopLimit }

/--
The refinement proof builds `asyncSingleSequenceProgram` with `AsyncSingleSequenceCore.transition` bound to its validated denotation and loop bound `loopLimit`.
-/
def asyncSingleSequenceProgram (loopLimit : Nat) : Program :=
  { functions := [("AsyncSingleSequenceCore.transition", AsyncSingleSequence.transition.swiftDenotation)],
    loopLimit := loopLimit }

/--
The refinement proof builds `asyncPairwiseSequenceProgram` with `AsyncPairwiseSequenceCore.transition` bound to its validated denotation and loop bound `loopLimit`.
-/
def asyncPairwiseSequenceProgram (loopLimit : Nat) : Program :=
  { functions := [("AsyncPairwiseSequenceCore.transition", AsyncPairwiseSequence.transition.swiftDenotation)],
    loopLimit := loopLimit }

/--
The refinement proof builds `unwrapResultSequenceProgram` with `UnwrapResultSequenceCore.transition` bound to its validated denotation and loop bound `loopLimit`.
-/
def unwrapResultSequenceProgram (loopLimit : Nat) : Program :=
  { functions := [("UnwrapResultSequenceCore.transition", UnwrapResultSequence.transition.swiftDenotation)],
    loopLimit := loopLimit }

/--
We prove that generated `FinishedSequence.Iterator.next(isolation:)` completes with `nil` in 0 pulls and matches `callNext FinishedSequence.transition 0`.

For a Swift engineer, this theorem guarantees that `FinishedSequence` always finishes immediately without looping or trapping.
The theorem assumes `Swift.Interpreter` sequential semantics and `1 ≤ loopLimit`.
-/
theorem finishedSequence_next_refines_callNext {UpstreamFailure : Type} [Encode UpstreamFailure] (loopLimit : Nat)
    (enough : 1 ≤ loopLimit) (machine : Machine) (actor : Value) (identifier : Nat) (state : FinishedSequence.State) :
    ∃ result finalState finalUpstream pulls,
      callNext FinishedSequence.transition 0 state (finishedUpstream : AsyncIterator Empty UpstreamFailure) =
        .completed result finalState finalUpstream pulls ∧
      NextRefines finishedSequence machine actor identifier result finalState finalUpstream
        (runBody (finishedSequenceProgram loopLimit) (.lines finishedSequence.nextBody)
          (nextMachine finishedSequence machine actor state identifier
            (finishedUpstream : AsyncIterator Empty UpstreamFailure))) :=
  next_refines_callNext_within_budget_without_upstream finishedSequence "FinishedSequenceCore" []
    FinishedSequence.transition FinishedSequence.transition.swiftDenotation (finishedSequenceProgram loopLimit) machine
    actor identifier rfl (fun state event => FinishedSequence.transition.swift_validation state event) rfl
    (fun _ _ output _ _ => output.elim) (fun _ _ error _ _ => error.elim) rfl 0 enough state
    (FinishedSequence.pullsAtMost_zero .next state)

/--
We prove that generated `AsyncSingleSequence.Iterator.next(isolation:)` completes in 0 pulls and matches `callNext AsyncSingleSequence.transition 0`.

For a Swift engineer, this theorem guarantees that `AsyncSingleSequence` emits its single element once and returns `nil` on every later call.
The theorem assumes `Swift.Interpreter` sequential semantics and `1 ≤ loopLimit`.
-/
theorem asyncSingleSequence_next_refines_callNext {Element UpstreamFailure : Type} [Encode Element]
    [Encode UpstreamFailure] (loopLimit : Nat) (enough : 1 ≤ loopLimit) (machine : Machine) (actor : Value)
    (identifier : Nat) (state : AsyncSingleSequence.State Element) :
    ∃ result finalState finalUpstream pulls,
      callNext AsyncSingleSequence.transition 0 state (finishedUpstream : AsyncIterator Empty UpstreamFailure) =
        .completed result finalState finalUpstream pulls ∧
      NextRefines asyncSingleSequence machine actor identifier result finalState finalUpstream
        (runBody (asyncSingleSequenceProgram loopLimit) (.lines asyncSingleSequence.nextBody)
          (nextMachine asyncSingleSequence machine actor state identifier
            (finishedUpstream : AsyncIterator Empty UpstreamFailure))) :=
  next_refines_callNext_within_budget_without_upstream asyncSingleSequence "AsyncSingleSequenceCore" ["Element"]
    AsyncSingleSequence.transition AsyncSingleSequence.transition.swiftDenotation (asyncSingleSequenceProgram loopLimit)
    machine actor identifier rfl (fun state event => AsyncSingleSequence.transition.swift_validation state event) rfl
    (fun _ _ _ _ _ => rfl) (fun _ _ error _ _ => error.elim) rfl 0 enough state
    (AsyncSingleSequence.pullsAtMost_zero .next state)

/--
We prove that generated `AsyncPairwiseSequence.Iterator.next(isolation:)` completes in at most 1 upstream pull and matches `callNext AsyncPairwiseSequence.transition 1`.

For a Swift engineer, this theorem guarantees that `AsyncPairwiseSequence` emits the exact `(previous, current)` pairs, propagates upstream failures, and never hangs on any upstream script.
The theorem assumes `Swift.Interpreter` sequential semantics, `2 ≤ loopLimit`, and trusted Swift `await` suspension on `base.next(isolation:)`.
-/
theorem asyncPairwiseSequence_next_refines_callNext {Element UpstreamFailure : Type} [Encode Element]
    [Encode UpstreamFailure] (loopLimit : Nat) (enough : 2 ≤ loopLimit) (machine : Machine) (actor : Value)
    (identifier : Nat) (state : AsyncPairwiseSequence.State Element)
    (upstream : AsyncIterator Element UpstreamFailure) :
    ∃ result finalState finalUpstream pulls,
      callNext AsyncPairwiseSequence.transition 1 state upstream = .completed result finalState finalUpstream pulls ∧
      NextRefines asyncPairwiseSequence machine actor identifier result finalState finalUpstream
        (runBody (asyncPairwiseSequenceProgram loopLimit) (.lines asyncPairwiseSequence.nextBody)
          (nextMachine asyncPairwiseSequence machine actor state identifier upstream)) :=
  next_refines_callNext_within_budget_with_upstream asyncPairwiseSequence "AsyncPairwiseSequenceCore" [baseElement]
    AsyncPairwiseSequence.transition AsyncPairwiseSequence.transition.swiftDenotation
    (asyncPairwiseSequenceProgram loopLimit) machine actor identifier rfl
    (fun state event => AsyncPairwiseSequence.transition.swift_validation state event) rfl
    (fun _ _ _ _ _ => rfl) (fun _ _ error _ _ => error.elim) _ rfl (by decide) 1 enough state
    (AsyncPairwiseSequence.pullsAtMost_one state) upstream

/--
We prove that generated `UnwrapResultSequence.Iterator.next(isolation:)` completes in at most 1 upstream pull and matches `callNext UnwrapResultSequence.transition 1`.

For a Swift engineer, this theorem guarantees that `UnwrapResultSequence` unwraps `.success` elements, throws `.failure` errors, finishes permanently afterward, and never hangs.
The theorem assumes `Swift.Interpreter` sequential semantics, `2 ≤ loopLimit`, and trusted Swift `await` suspension on `upstream.next(isolation:)`.
-/
theorem unwrapResultSequence_next_refines_callNext {Success Failure UpstreamFailure : Type} [Encode Success]
    [Encode Failure] [Encode UpstreamFailure] (loopLimit : Nat) (enough : 2 ≤ loopLimit) (machine : Machine)
    (actor : Value) (identifier : Nat) (state : UnwrapResultSequence.State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure) :
    ∃ result finalState finalUpstream pulls,
      callNext UnwrapResultSequence.transition 1 state upstream = .completed result finalState finalUpstream pulls ∧
      NextRefines unwrapResultSequence machine actor identifier result finalState finalUpstream
        (runBody (unwrapResultSequenceProgram loopLimit) (.lines unwrapResultSequence.nextBody)
          (nextMachine unwrapResultSequence machine actor state identifier upstream)) :=
  next_refines_callNext_within_budget_with_upstream unwrapResultSequence "UnwrapResultSequenceCore"
    ["Success", "Failure"] UnwrapResultSequence.transition UnwrapResultSequence.transition.swiftDenotation
    (unwrapResultSequenceProgram loopLimit) machine actor identifier rfl
    (fun state event => UnwrapResultSequence.transition.swift_validation state event) rfl
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) _ rfl (by decide) 1 enough state
    (UnwrapResultSequence.pullsAtMost_one state) upstream

end Refinement
