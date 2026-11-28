import Primitives.IteratorStateMachine.Theorems
import Operators.UnwrapResultSequence.Model

open Primitives

namespace UnwrapResultSequence

variable {Success Failure UpstreamFailure : Type}

def stepOfResult : Except Failure Success → IterationStep Success (CallFailure Failure UpstreamFailure)
  | .ok value => .element value
  | .error error => .failure (.own error)

theorem pullsAtMost_one (state : State Success Failure) : PullsAtMost transition 1 .next state := by
  unfold PullsAtMost
  intro element
  rcases element with _ | (error | value) <;> exact pullsAtMost_of_not_pull transition (by simp [transition])

theorem callNext_without_pull_limit (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure) :
    callNext transition 0 state upstream = .pullLimitExceeded :=
  drive_of_pull_without_remaining_pulls transition 0 upstream rfl

theorem callNext_of_upstream_element (pullLimit : Nat) (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure) (result : Except Failure Success)
    (upstreamStep : upstream.script 0 = .element result) :
    callNext transition (pullLimit + 1) state upstream = .completed (stepOfResult result) state upstream.next.2 1 := by
  rw [callNext, drive_of_pull_of_upstream_element transition _ _ _ rfl upstreamStep]
  cases result with
  | ok value => exact drive_of_emit transition _ _ _ rfl
  | error error => exact drive_of_fail transition _ _ _ rfl

theorem callNext_of_upstream_finished (pullLimit : Nat) (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure) (upstreamStep : upstream.script 0 = .finished) :
    callNext transition (pullLimit + 1) state upstream = .completed .finished state upstream.next.2 1 := by
  rw [callNext, drive_of_pull_of_upstream_finished transition _ _ _ rfl upstreamStep,
    drive_of_finish transition _ _ _ rfl]

theorem callNext_of_upstream_failure (pullLimit : Nat) (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure) (error : UpstreamFailure)
    (upstreamStep : upstream.script 0 = .failure error) :
    callNext transition (pullLimit + 1) state upstream =
      .completed (.failure (.upstream error)) state upstream.next.2 1 := by
  rw [callNext, drive_of_pull_of_upstream_failure transition _ _ _ rfl upstreamStep]

theorem callNext_advances_upstream_one_step (pullLimit : Nat) (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure) :
    ∃ step, callNext transition (pullLimit + 1) state upstream = .completed step state upstream.next.2 1 := by
  rcases upstreamStep : upstream.script 0 with result | _ | error
  · exact ⟨_, callNext_of_upstream_element pullLimit state upstream result upstreamStep⟩
  · exact ⟨_, callNext_of_upstream_finished pullLimit state upstream upstreamStep⟩
  · exact ⟨_, callNext_of_upstream_failure pullLimit state upstream error upstreamStep⟩

theorem callNext_independent_of_pull_limit (pullLimit : Nat) (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure) :
    callNext transition (pullLimit + 1) state upstream = callNext transition 2 state upstream :=
  drive_independent_of_pull_limit_within_budget transition 1 _ _ 0 .next state upstream (pullsAtMost_one state)
    (by omega) (by omega)

theorem stateAfter_upstream (pullLimit count : Nat) (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure) :
    stateAfter (callStep transition (pullLimit + 1)) count (state, upstream) =
      (state, stateAfter AsyncIterator.next count upstream) := by
  induction count generalizing upstream with
  | zero => rfl
  | succ count induction =>
    obtain ⟨step, completed⟩ := callNext_advances_upstream_one_step pullLimit state upstream
    rw [stateAfter, callStep_of_completed transition completed, induction, stateAfter]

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

theorem results_of_delivers_finished (pullLimit : Nat) (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure) (resultValues : List (Except Failure Success))
    (delivers : upstream.Delivers resultValues .finished) :
    results (callStep transition (pullLimit + 1)) (resultValues.length + 1) (state, upstream) =
      resultValues.map (fun result => some (stepOfResult result)) ++ [some .finished] := by
  obtain ⟨emitted, ending⟩ := results_of_delivers pullLimit state upstream resultValues .finished delivers
  rw [results_succ_last, emitted, callStep_of_completed transition (callNext_of_upstream_finished _ _ _ ending)]

theorem results_of_delivers_failure (pullLimit : Nat) (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure) (resultValues : List (Except Failure Success))
    (error : UpstreamFailure) (delivers : upstream.Delivers resultValues (.failure error)) :
    results (callStep transition (pullLimit + 1)) (resultValues.length + 1) (state, upstream) =
      resultValues.map (fun result => some (stepOfResult result)) ++ [some (.failure (.upstream error))] := by
  obtain ⟨emitted, ending⟩ := results_of_delivers pullLimit state upstream resultValues (.failure error) delivers
  rw [results_succ_last, emitted, callStep_of_completed transition (callNext_of_upstream_failure _ _ _ _ ending)]

theorem results_always_finished (pullLimit count : Nat) (state : State Success Failure)
    (upstream : AsyncIterator (Except Failure Success) UpstreamFailure)
    (alwaysFinished : ∀ index, upstream.script index = .finished) :
    results (callStep transition (pullLimit + 1)) count (state, upstream) = List.replicate count (some .finished) := by
  induction count generalizing upstream with
  | zero => rfl
  | succ count induction =>
    rw [results, callStep_of_completed transition (callNext_of_upstream_finished _ _ _ (alwaysFinished 0)),
      induction _ (fun index => alwaysFinished (index + 1)), List.replicate_succ]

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
