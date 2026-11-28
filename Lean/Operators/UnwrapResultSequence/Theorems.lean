import Primitives.IteratorStateMachine.Theorems
import Operators.UnwrapResultSequence.Model

/-!
# Unwrap Result Sequence Theorems

In this file, we prove the pull-bound, result-unwrap, completion, and failure-propagation laws for `UnwrapResultSequence`.

Main laws:
- Every call to `next()` pulls from the upstream iterator at most once, and exactly once when `pullLimit ≥ 1`.
- Each upstream `.ok value` becomes `.element value`, and each `.error error` becomes `.failure (.own error)`.
- An upstream `.finished` or `.failure` produces `.finished` or `.failure (.upstream error)`.
- Because `State` has no terminal flag, repeated `callStep` calls continue to pull and unwrap every subsequent upstream element.
-/

open Primitives

namespace UnwrapResultSequence

variable {Success Failure UpstreamFailure : Type}

/--
You use `stepOfResult` to map one `Except Failure Success` element to the expected driver `IterationStep`.
-/
def stepOfResult : Except Failure Success → IterationStep Success (CallFailure Failure UpstreamFailure)
  | .ok value => .element value
  | .error error => .failure (.own error)

/--
From any state, `.next` obeys `PullsAtMost` with pull budget `1` because `.pulled` always stops without another pull.
-/
theorem pullsAtMost_one (state : State Success Failure) : PullsAtMost transition 1 .next state := by
  unfold PullsAtMost
  intro element
  rcases element with _ | (error | value) <;> exact pullsAtMost_of_not_pull transition (by simp [transition])

/--
With `pullLimit = 0`, the driver returns `.pullLimitExceeded` from `callNext` because the state machine requests one pull on `.next`.
-/
theorem callNext_without_pull_limit (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure) :
    callNext transition 0 state upstream = .pullLimitExceeded :=
  drive_of_pull_without_remaining_pulls transition 0 upstream rfl

/--
When the upstream iterator yields `result` and `pullLimit ≥ 1`, the driver completes `callNext` with `stepOfResult result` in one pull.
-/
theorem callNext_of_upstream_element (pullLimit : Nat) (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure) (result : Except Failure Success)
    (upstreamStep : upstream.script 0 = .element result) :
    callNext transition (pullLimit + 1) state upstream = .completed (stepOfResult result) state upstream.next.2 1 := by
  rw [callNext, drive_of_pull_of_upstream_element transition _ _ _ rfl upstreamStep]
  cases result with
  | ok value => exact drive_of_emit transition _ _ _ rfl
  | error error => exact drive_of_fail transition _ _ _ rfl

/--
When the upstream iterator yields `.finished` and `pullLimit ≥ 1`, the driver completes `callNext` with `.finished` in one pull.
-/
theorem callNext_of_upstream_finished (pullLimit : Nat) (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure) (upstreamStep : upstream.script 0 = .finished) :
    callNext transition (pullLimit + 1) state upstream = .completed .finished state upstream.next.2 1 := by
  rw [callNext, drive_of_pull_of_upstream_finished transition _ _ _ rfl upstreamStep,
    drive_of_finish transition _ _ _ rfl]

/--
When the upstream iterator yields `.failure error` and `pullLimit ≥ 1`, the driver propagates `.failure (.upstream error)` in one pull.
-/
theorem callNext_of_upstream_failure (pullLimit : Nat) (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure) (error : UpstreamFailure)
    (upstreamStep : upstream.script 0 = .failure error) :
    callNext transition (pullLimit + 1) state upstream =
      .completed (.failure (.upstream error)) state upstream.next.2 1 := by
  rw [callNext, drive_of_pull_of_upstream_failure transition _ _ _ rfl upstreamStep]

/--
For any `pullLimit ≥ 1` and any upstream script, the driver completes `callNext` in one pull and advances `upstream` by one step.
-/
theorem callNext_advances_upstream_one_step (pullLimit : Nat) (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure) :
    ∃ step, callNext transition (pullLimit + 1) state upstream = .completed step state upstream.next.2 1 := by
  rcases upstreamStep : upstream.script 0 with result | _ | error
  · exact ⟨_, callNext_of_upstream_element pullLimit state upstream result upstreamStep⟩
  · exact ⟨_, callNext_of_upstream_finished pullLimit state upstream upstreamStep⟩
  · exact ⟨_, callNext_of_upstream_failure pullLimit state upstream error upstreamStep⟩

/--
Every positive pull limit gives the exact same `callNext` result as pull limit `2`.

For a Swift engineer, this confirms that the bounded-fuel Lean model matches the unbounded `while true` loop in Swift.
-/
theorem callNext_independent_of_pull_limit (pullLimit : Nat) (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure) :
    callNext transition (pullLimit + 1) state upstream = callNext transition 2 state upstream :=
  drive_independent_of_pull_limit_within_budget transition 1 _ _ 0 .next state upstream (pullsAtMost_one state)
    (by omega) (by omega)

/--
We use this helper to show that after `count` calls with `pullLimit ≥ 1`, `state` stays unchanged and `upstream` advances by `count`.
-/
theorem stateAfter_upstream (pullLimit count : Nat) (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure) :
    stateAfter (callStep transition (pullLimit + 1)) count (state, upstream) =
      (state, stateAfter AsyncIterator.next count upstream) := by
  induction count generalizing upstream with
  | zero => rfl
  | succ count induction =>
    obtain ⟨step, completed⟩ := callNext_advances_upstream_one_step pullLimit state upstream
    rw [stateAfter, callStep_of_completed transition completed, induction, stateAfter]

/--
When `upstream` satisfies `Delivers resultValues ending`, `resultValues.length` calls map each item through `stepOfResult` and leave `ending` next.
-/
theorem results_of_delivers (pullLimit : Nat) (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure) (resultValues : List (Except Failure Success))
    (ending : IterationStep (Except Failure Success) UpstreamFailure) (delivers : upstream.Delivers resultValues ending) :
    results (callStep transition (pullLimit + 1)) resultValues.length (state, upstream) =
        resultValues.map (fun result => some (stepOfResult result)) ∧
      (stateAfter (callStep transition (pullLimit + 1)) resultValues.length (state, upstream)).2.script 0 = ending := by
  induction resultValues generalizing upstream with
  | nil => exact ⟨rfl, (AsyncIterator.delivers_nil_iff _ _).mp delivers⟩
  | cons result resultValues induction =>
    obtain ⟨head, rest⟩ := (AsyncIterator.delivers_cons_iff _ _ _ _).mp delivers
    have first := callStep_of_completed transition (callNext_of_upstream_element pullLimit state upstream result head)
    obtain ⟨resultsRest, endingRest⟩ := induction _ rest
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, results, first, resultsRest, List.map_cons]
    · rw [List.length_cons, stateAfter, first]
      exact endingRest

/--
For any upstream iterator that delivers `resultValues`, the emitted outputs equal `resultValues.filterMap Except.toOption`.
-/
theorem emitted_success_values (pullLimit : Nat) (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure) (resultValues : List (Except Failure Success))
    (ending : IterationStep (Except Failure Success) UpstreamFailure) (delivers : upstream.Delivers resultValues ending) :
    emittedOutputs (results (callStep transition (pullLimit + 1)) resultValues.length (state, upstream)) =
      resultValues.filterMap Except.toOption := by
  rw [(results_of_delivers pullLimit state upstream resultValues ending delivers).1]
  clear delivers
  induction resultValues with
  | nil => rfl
  | cons result resultValues induction =>
    simp only [emittedOutputs, List.map_cons, List.filterMap_cons] at induction ⊢
    rw [induction]
    cases result <;> rfl

/--
When `upstream` delivers `values.map .ok` followed by `.error error`, the iterator emits every value and then throws `.own error`.
-/
theorem results_of_delivers_successes_then_error (pullLimit : Nat) (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure) (values : List Success) (error : Failure)
    (delivers : upstream.Delivers (values.map .ok) (.element (.error error))) :
    results (callStep transition (pullLimit + 1)) (values.length + 1) (state, upstream) =
      values.map (fun value => some (.element value)) ++ [some (.failure (.own error))] := by
  obtain ⟨emitted, ending⟩ := results_of_delivers pullLimit state upstream (values.map .ok) _ delivers
  rw [List.length_map] at emitted ending
  rw [results_succ_last, emitted, List.map_map,
    callStep_of_completed transition (callNext_of_upstream_element _ _ _ _ ending)]
  rfl

/--
When `upstream` delivers `resultValues` and `.finished`, `resultValues.length + 1` calls unwrap all items and then return `some .finished`.
-/
theorem results_of_delivers_finished (pullLimit : Nat) (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure) (resultValues : List (Except Failure Success))
    (delivers : upstream.Delivers resultValues .finished) :
    results (callStep transition (pullLimit + 1)) (resultValues.length + 1) (state, upstream) =
      resultValues.map (fun result => some (stepOfResult result)) ++ [some .finished] := by
  obtain ⟨emitted, ending⟩ := results_of_delivers pullLimit state upstream resultValues .finished delivers
  rw [results_succ_last, emitted, callStep_of_completed transition (callNext_of_upstream_finished _ _ _ ending)]

/--
When `upstream` delivers `resultValues` and `.failure error`, `resultValues.length + 1` calls unwrap all items and then propagate `.upstream error`.
-/
theorem results_of_delivers_failure (pullLimit : Nat) (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure) (resultValues : List (Except Failure Success))
    (error : UpstreamFailure) (delivers : upstream.Delivers resultValues (.failure error)) :
    results (callStep transition (pullLimit + 1)) (resultValues.length + 1) (state, upstream) =
      resultValues.map (fun result => some (stepOfResult result)) ++ [some (.failure (.upstream error))] := by
  obtain ⟨emitted, ending⟩ := results_of_delivers pullLimit state upstream resultValues (.failure error) delivers
  rw [results_succ_last, emitted, callStep_of_completed transition (callNext_of_upstream_failure _ _ _ _ ending)]

/--
We use this helper to show that if `upstream` yields `.finished` at every index, `count` calls all return `some .finished`.
-/
theorem results_always_finished (pullLimit count : Nat) (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure)
    (alwaysFinished : ∀ index, upstream.script index = .finished) :
    results (callStep transition (pullLimit + 1)) count (state, upstream) = List.replicate count (some .finished) := by
  induction count generalizing upstream with
  | zero => rfl
  | succ count induction =>
    rw [results, callStep_of_completed transition (callNext_of_upstream_finished _ _ _ (alwaysFinished 0)),
      induction _ (fun index => alwaysFinished (index + 1)), List.replicate_succ]

/--
For an `ofList resultValues .finished` upstream iterator, `resultValues.length + 1 + extra` calls unwrap all items and then yield `.finished`.
-/
theorem results_of_ofList_finished (pullLimit extra : Nat) (state : State Success Failure)
    (resultValues : List (Except Failure Success)) :
    results (callStep transition (pullLimit + 1)) (resultValues.length + 1 + extra)
        (state, (AsyncIterator.ofList resultValues .finished :
          AsyncIterator (Except Failure Success) UpstreamFailure)) =
      resultValues.map (fun result => some (stepOfResult result)) ++ [some .finished] ++
        List.replicate extra (some .finished) := by
  rw [results_add, results_of_delivers_finished pullLimit state _ resultValues (AsyncIterator.delivers_ofList _ _),
    stateAfter_upstream, results_always_finished]
  intro index
  rw [AsyncIterator.stateAfter_script, AsyncIterator.ofList_script_of_length_lt]
  omega

end UnwrapResultSequence
