import Primitives.IteratorStateMachine.Theorems
import Operators.AsyncSingleSequence.Model

/-!
# Async Single Sequence Theorems

In this file, we prove the single-emission and non-failure laws for `AsyncSingleSequence`.

Main laws:
- The state machine obeys `PullsAtMost` with pull budget `0` and never exceeds any pull limit.
- From the initial state (`done = false`), the iterator yields `element` once and returns `.finished` on all later calls.
- From any state, the iterator emits at most one element and never produces a failure.
-/

open Primitives

namespace AsyncSingleSequence

variable {Element UpstreamFailure : Type}

/--
For every event and state, the state machine obeys `PullsAtMost` with budget `0` because it never returns `.pull`.
-/
theorem pullsAtMost_zero (event : IteratorEvent Empty) (state : State Element) :
    PullsAtMost transition 0 event state := by
  apply pullsAtMost_of_not_pull transition
  cases event with
  | next =>
    simp only [transition]
    split <;> simp
  | pulled element => simp [transition]

/--
When `done` is `false`, the driver emits `element` in zero pulls and sets `done := true`.
-/
theorem callNext_of_not_done (pullLimit : Nat) (element : Element) (upstream : AsyncIterator Empty UpstreamFailure) :
    callNext transition pullLimit { done := false, element := element } upstream =
      .completed (.element element) { done := true, element := element } upstream 0 :=
  drive_of_emit transition pullLimit 0 upstream rfl

/--
When `done` is `true`, the driver completes `callNext` with `.finished` in zero pulls and leaves the state unchanged.
-/
theorem callNext_of_done (pullLimit : Nat) (element : Element) (upstream : AsyncIterator Empty UpstreamFailure) :
    callNext transition pullLimit { done := true, element := element } upstream =
      .completed .finished { done := true, element := element } upstream 0 :=
  drive_of_finish transition pullLimit 0 upstream rfl

/--
Once `done` is `true`, every subsequent call to `next()` produces `some .finished`.
-/
theorem results_of_done (pullLimit count : Nat) (element : Element) (upstream : AsyncIterator Empty UpstreamFailure) :
    results (callStep transition pullLimit) count ({ done := true, element := element }, upstream) =
      List.replicate count (some .finished) := by
  induction count with
  | zero => rfl
  | succ count induction =>
    rw [results, callStep_of_completed transition (callNext_of_done pullLimit element upstream), induction,
      List.replicate_succ]

/--
From the initial state, `count + 1` calls produce `some (.element element)` followed by `count` copies of `some .finished`.
-/
theorem results_of_initial_state (pullLimit count : Nat) (element : Element)
    (upstream : AsyncIterator Empty UpstreamFailure) :
    results (callStep transition pullLimit) (count + 1) ({ element := element }, upstream) =
      some (.element element) :: List.replicate count (some .finished) := by
  rw [results, callStep_of_completed transition (callNext_of_not_done pullLimit element upstream), results_of_done]

/--
For a Swift caller who calls `next()` at least once from the initial state, the iterator emits `[element]` exactly once.
-/
theorem emitted_exactly_once (pullLimit count : Nat) (element : Element)
    (upstream : AsyncIterator Empty UpstreamFailure) :
    emittedOutputs (results (callStep transition pullLimit) (count + 1) ({ element := element }, upstream)) =
      [element] := by
  rw [results_of_initial_state]
  simp [emittedOutputs, IterationStep.elementValue?, List.filterMap_replicate]

/--
From any state and for any number of calls, the iterator emits at most one element.
-/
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

/--
From any state and for any number of calls, the iterator never throws an error.
-/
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

/--
From any state and for any `pullLimit` (even `0`), the driver never returns `none` from `callStep`.
-/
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
