import Refinement.IteratorDriver
import Derived.FinishedSequence
import Derived.AsyncSingleSequence
import Derived.AsyncPairwiseSequence
import Derived.UnwrapResultSequence
import Operators.FinishedSequence.Theorems
import Operators.AsyncSingleSequence.Theorems
import Operators.AsyncPairwiseSequence.Theorems
import Operators.UnwrapResultSequence.Theorems

open Swift Transpiler Primitives Shells

namespace Refinement

def finishedSequenceProgram (loopLimit : Nat) : Program :=
  { functions := [("FinishedSequenceCore.transition", FinishedSequence.transition.swiftDenotation)],
    loopLimit := loopLimit }

def asyncSingleSequenceProgram (loopLimit : Nat) : Program :=
  { functions := [("AsyncSingleSequenceCore.transition", AsyncSingleSequence.transition.swiftDenotation)],
    loopLimit := loopLimit }

def asyncPairwiseSequenceProgram (loopLimit : Nat) : Program :=
  { functions := [("AsyncPairwiseSequenceCore.transition", AsyncPairwiseSequence.transition.swiftDenotation)],
    loopLimit := loopLimit }

def unwrapResultSequenceProgram (loopLimit : Nat) : Program :=
  { functions := [("UnwrapResultSequenceCore.transition", UnwrapResultSequence.transition.swiftDenotation)],
    loopLimit := loopLimit }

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
