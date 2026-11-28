import Primitives.IteratorStateMachine.Theorems
import Operators.AsyncSingleSequence.Model

open Primitives

namespace AsyncSingleSequence

variable {Element UpstreamFailure : Type}

theorem pullsAtMost_zero (event : IteratorEvent Empty) (state : State Element) :
    PullsAtMost transition 0 event state := by
  apply pullsAtMost_of_not_pull transition
  cases event with
  | next =>
    simp only [transition]
    split <;> simp
  | pulled element => simp [transition]

theorem callNext_of_not_done (pullLimit : Nat) (element : Element) (upstream : AsyncIterator Empty UpstreamFailure) :
    callNext transition pullLimit { done := false, element := element } upstream =
      .completed (.element element) { done := true, element := element } upstream 0 :=
  drive_of_emit transition pullLimit 0 upstream rfl

theorem callNext_of_done (pullLimit : Nat) (element : Element) (upstream : AsyncIterator Empty UpstreamFailure) :
    callNext transition pullLimit { done := true, element := element } upstream =
      .completed .finished { done := true, element := element } upstream 0 :=
  drive_of_finish transition pullLimit 0 upstream rfl

theorem results_of_done (pullLimit count : Nat) (element : Element) (upstream : AsyncIterator Empty UpstreamFailure) :
    results (callStep transition pullLimit) count ({ done := true, element := element }, upstream) =
      List.replicate count (some .finished) := by
  induction count with
  | zero => rfl
  | succ count induction =>
    rw [results, callStep_of_completed transition (callNext_of_done pullLimit element upstream), induction,
      List.replicate_succ]

theorem results_of_initial_state (pullLimit count : Nat) (element : Element)
    (upstream : AsyncIterator Empty UpstreamFailure) :
    results (callStep transition pullLimit) (count + 1) ({ element := element }, upstream) =
      some (.element element) :: List.replicate count (some .finished) := by
  rw [results, callStep_of_completed transition (callNext_of_not_done pullLimit element upstream), results_of_done]

theorem emitted_exactly_once (pullLimit count : Nat) (element : Element)
    (upstream : AsyncIterator Empty UpstreamFailure) :
    emittedOutputs (results (callStep transition pullLimit) (count + 1) ({ element := element }, upstream)) =
      [element] := by
  rw [results_of_initial_state]
  simp [emittedOutputs, IterationStep.elementValue?, List.filterMap_replicate]

theorem emitted_at_most_once (pullLimit count : Nat) (state : State Element)
    (upstream : AsyncIterator Empty UpstreamFailure) :
    (emittedOutputs (results (callStep transition pullLimit) count (state, upstream))).length ≤ 1 := by
  obtain ⟨done, element⟩ := state
  cases count with
  | zero => simp [results, emittedOutputs]
  | succ count =>
    cases done
    · rw [emitted_exactly_once]
      simp
    · simp [results_of_done, emittedOutputs, List.filterMap_replicate, IterationStep.elementValue?]

theorem results_never_fail (pullLimit count : Nat) (state : State Element)
    (upstream : AsyncIterator Empty UpstreamFailure) (error : CallFailure Empty UpstreamFailure) :
    some (.failure error) ∉ results (callStep transition pullLimit) count (state, upstream) := by
  obtain ⟨done, element⟩ := state
  cases count with
  | zero => simp [results]
  | succ count =>
    cases done
    · rw [results_of_initial_state]
      simp [List.mem_replicate]
    · rw [results_of_done]
      simp [List.mem_replicate]

theorem results_never_pull_limit_exceeded (pullLimit count : Nat) (state : State Element)
    (upstream : AsyncIterator Empty UpstreamFailure) :
    none ∉ results (callStep transition pullLimit) count (state, upstream) := by
  obtain ⟨done, element⟩ := state
  cases count with
  | zero => simp [results]
  | succ count =>
    cases done
    · rw [results_of_initial_state]
      simp [List.mem_replicate]
    · rw [results_of_done]
      simp [List.mem_replicate]

end AsyncSingleSequence
