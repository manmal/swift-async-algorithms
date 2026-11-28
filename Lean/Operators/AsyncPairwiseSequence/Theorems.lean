import Primitives.IteratorStateMachine.Theorems
import Operators.AsyncPairwiseSequence.Model

/-!
# Async Pairwise Sequence Theorems

In this file, we prove the pull-bound, pair-order, completion, and failure-propagation laws for `AsyncPairwiseSequence`.

Main laws:
- Every call to `next()` pulls from the upstream iterator at most once, and exactly once when `pullLimit ≥ 1`.
- For an upstream iterator that delivers `elements`, the iterator emits pairs `(none, e₀), (some e₀, e₁), ...` in exact order.
- The second component of each emitted pair matches `elements`, and each subsequent first component equals the previous second component.
- An upstream `.finished` or `.failure` stops the call with `.finished` or `.failure (.upstream error)`.
-/

open Primitives

namespace AsyncPairwiseSequence

variable {Element UpstreamFailure : Type}

/--
From any state, `.next` obeys `PullsAtMost` with pull budget `1` because `.pulled` always stops without another pull.
-/
theorem pullsAtMost_one (state : State Element) : PullsAtMost transition 1 .next state := by
  unfold PullsAtMost
  intro element
  cases element <;> exact pullsAtMost_of_not_pull transition (by simp [transition])

/--
With `pullLimit = 0`, the driver returns `.pullLimitExceeded` from `callNext` because the state machine requests one pull on `.next`.
-/
theorem callNext_without_pull_limit (state : State Element) (upstream : AsyncIterator Element UpstreamFailure) :
    callNext transition 0 state upstream = .pullLimitExceeded :=
  drive_of_pull_without_remaining_pulls transition 0 upstream rfl

/--
When the upstream iterator yields `value` and `pullLimit ≥ 1`, the driver emits `(state.previousElement, value)` and stores `some value`.
-/
theorem callNext_of_upstream_element (pullLimit : Nat) (state : State Element)
    (upstream : AsyncIterator Element UpstreamFailure) (value : Element)
    (upstreamStep : upstream.script 0 = .element value) :
    callNext transition (pullLimit + 1) state upstream =
      .completed (.element (state.previousElement, value)) { previousElement := some value } upstream.next.2 1 := by
  rw [callNext, drive_of_pull_of_upstream_element transition _ _ _ rfl upstreamStep,
    drive_of_emit transition _ _ _ rfl]

/--
When the upstream iterator yields `.finished` and `pullLimit ≥ 1`, the driver completes `callNext` with `.finished` in one pull.
-/
theorem callNext_of_upstream_finished (pullLimit : Nat) (state : State Element)
    (upstream : AsyncIterator Element UpstreamFailure) (upstreamStep : upstream.script 0 = .finished) :
    callNext transition (pullLimit + 1) state upstream = .completed .finished state upstream.next.2 1 := by
  rw [callNext, drive_of_pull_of_upstream_finished transition _ _ _ rfl upstreamStep,
    drive_of_finish transition _ _ _ rfl]

/--
When the upstream iterator yields `.failure error` and `pullLimit ≥ 1`, the driver propagates `.failure (.upstream error)` in one pull.
-/
theorem callNext_of_upstream_failure (pullLimit : Nat) (state : State Element)
    (upstream : AsyncIterator Element UpstreamFailure) (error : UpstreamFailure)
    (upstreamStep : upstream.script 0 = .failure error) :
    callNext transition (pullLimit + 1) state upstream =
      .completed (.failure (.upstream error)) state upstream.next.2 1 := by
  rw [callNext, drive_of_pull_of_upstream_failure transition _ _ _ rfl upstreamStep]

/--
For any `pullLimit ≥ 1` and any upstream script, the driver completes `callNext` in one pull and advances `upstream` by one step.
-/
theorem callNext_advances_upstream_one_step (pullLimit : Nat) (state : State Element)
    (upstream : AsyncIterator Element UpstreamFailure) :
    ∃ step finalState, callNext transition (pullLimit + 1) state upstream = .completed step finalState upstream.next.2 1 := by
  rcases upstreamStep : upstream.script 0 with value | _ | error
  · exact ⟨_, _, callNext_of_upstream_element pullLimit state upstream value upstreamStep⟩
  · exact ⟨_, _, callNext_of_upstream_finished pullLimit state upstream upstreamStep⟩
  · exact ⟨_, _, callNext_of_upstream_failure pullLimit state upstream error upstreamStep⟩

/--
Every positive pull limit gives the exact same `callNext` result as pull limit `2`.

For a Swift engineer, this confirms that the bounded-fuel Lean model matches the unbounded `while true` loop in Swift.
-/
theorem callNext_independent_of_pull_limit (pullLimit : Nat) (state : State Element)
    (upstream : AsyncIterator Element UpstreamFailure) :
    callNext transition (pullLimit + 1) state upstream = callNext transition 2 state upstream :=
  drive_independent_of_pull_limit_within_budget transition 1 _ _ 0 .next state upstream (pullsAtMost_one state)
    (by omega) (by omega)

/--
We use this helper to show that after `count` calls with `pullLimit ≥ 1`, the upstream iterator advanced by exactly `count` steps.
-/
theorem stateAfter_upstream (pullLimit count : Nat) (state : State Element)
    (upstream : AsyncIterator Element UpstreamFailure) :
    (stateAfter (callStep transition (pullLimit + 1)) count (state, upstream)).2 =
      stateAfter AsyncIterator.next count upstream := by
  induction count generalizing state upstream with
  | zero => rfl
  | succ count induction =>
    obtain ⟨step, finalState, completed⟩ := callNext_advances_upstream_one_step pullLimit state upstream
    rw [stateAfter, callStep_of_completed transition completed, induction, stateAfter]

/--
When `upstream` satisfies `Delivers elements ending`, `elements.length` calls emit each element paired with its predecessor and leave `ending` next.

The result also tracks that `previousElement` ends at the last item of `state.previousElement :: elements.map some`.
-/
theorem results_of_delivers (pullLimit : Nat) (state : State Element)
    (upstream : AsyncIterator Element UpstreamFailure) (elements : List Element)
    (ending : IterationStep Element UpstreamFailure) (delivers : upstream.Delivers elements ending) :
    results (callStep transition (pullLimit + 1)) elements.length (state, upstream) =
        (List.zip (state.previousElement :: elements.map some) elements).map (fun pair => some (.element pair)) ∧
      (stateAfter (callStep transition (pullLimit + 1)) elements.length (state, upstream)).2.script 0 = ending ∧
      (stateAfter (callStep transition (pullLimit + 1)) elements.length (state, upstream)).1.previousElement =
        (state.previousElement :: elements.map some).getLast (by simp) := by
  induction elements generalizing state upstream with
  | nil => exact ⟨rfl, (AsyncIterator.delivers_nil_iff _ _).mp delivers, rfl⟩
  | cons element elements induction =>
    obtain ⟨head, rest⟩ := (AsyncIterator.delivers_cons_iff _ _ _ _).mp delivers
    have first := callStep_of_completed transition (callNext_of_upstream_element pullLimit state upstream element head)
    obtain ⟨resultsRest, endingRest, previousRest⟩ := induction { previousElement := some element } _ rest
    refine ⟨?_, ?_, ?_⟩
    · rw [List.length_cons, results, first, resultsRest]
      rfl
    · rw [List.length_cons, stateAfter, first]
      exact endingRest
    · rw [List.length_cons, stateAfter, first, previousRest]
      simp

/--
When `upstream` delivers `elements` and `.finished`, `elements.length + 1` calls emit all pairs and then `some .finished`.
-/
theorem results_of_delivers_finished (pullLimit : Nat) (state : State Element)
    (upstream : AsyncIterator Element UpstreamFailure) (elements : List Element)
    (delivers : upstream.Delivers elements .finished) :
    results (callStep transition (pullLimit + 1)) (elements.length + 1) (state, upstream) =
      (List.zip (state.previousElement :: elements.map some) elements).map (fun pair => some (.element pair)) ++
        [some .finished] := by
  obtain ⟨emitted, ending, _⟩ := results_of_delivers pullLimit state upstream elements .finished delivers
  rw [results_succ_last, emitted, callStep_of_completed transition (callNext_of_upstream_finished _ _ _ ending)]

/--
When `upstream` delivers `elements` and `.failure error`, `elements.length + 1` calls emit all pairs and then `.failure (.upstream error)`.
-/
theorem results_of_delivers_failure (pullLimit : Nat) (state : State Element)
    (upstream : AsyncIterator Element UpstreamFailure) (elements : List Element) (error : UpstreamFailure)
    (delivers : upstream.Delivers elements (.failure error)) :
    results (callStep transition (pullLimit + 1)) (elements.length + 1) (state, upstream) =
      (List.zip (state.previousElement :: elements.map some) elements).map (fun pair => some (.element pair)) ++
        [some (.failure (.upstream error))] := by
  obtain ⟨emitted, ending, _⟩ := results_of_delivers pullLimit state upstream elements (.failure error) delivers
  rw [results_succ_last, emitted, callStep_of_completed transition (callNext_of_upstream_failure _ _ _ _ ending)]

/--
From the default initial state (`previousElement = none`), `elements.length` calls pair the first element with `none` and each later element with its predecessor.
-/
theorem results_of_initial_state (pullLimit : Nat) (upstream : AsyncIterator Element UpstreamFailure)
    (elements : List Element) (ending : IterationStep Element UpstreamFailure)
    (delivers : upstream.Delivers elements ending) :
    results (callStep transition (pullLimit + 1)) elements.length ({}, upstream) =
      (List.zip (none :: elements.map some) elements).map (fun pair => some (.element pair)) :=
  (results_of_delivers pullLimit {} upstream elements ending delivers).1

/--
We use this helper to show that if `upstream` produces `.finished` at every index, `count` calls all return `some .finished`.
-/
theorem results_always_finished (pullLimit count : Nat) (state : State Element)
    (upstream : AsyncIterator Element UpstreamFailure) (alwaysFinished : ∀ index, upstream.script index = .finished) :
    results (callStep transition (pullLimit + 1)) count (state, upstream) = List.replicate count (some .finished) := by
  induction count generalizing upstream with
  | zero => rfl
  | succ count induction =>
    rw [results, callStep_of_completed transition (callNext_of_upstream_finished _ _ _ (alwaysFinished 0)),
      induction _ (fun index => alwaysFinished (index + 1)), List.replicate_succ]

/--
For an `ofList elements .finished` upstream iterator, `elements.length + 1 + extra` calls emit all pairs, `.finished`, and `extra` more `.finished` steps.
-/
theorem results_of_ofList_finished (pullLimit extra : Nat) (state : State Element) (elements : List Element) :
    results (callStep transition (pullLimit + 1)) (elements.length + 1 + extra)
        (state, (AsyncIterator.ofList elements .finished : AsyncIterator Element UpstreamFailure)) =
      (List.zip (state.previousElement :: elements.map some) elements).map (fun pair => some (.element pair)) ++
        [some .finished] ++ List.replicate extra (some .finished) := by
  rw [results_add, results_of_delivers_finished pullLimit state _ elements (AsyncIterator.delivers_ofList _ _)]
  congr 1
  have position := stateAfter_upstream pullLimit (elements.length + 1) state
    (AsyncIterator.ofList elements .finished : AsyncIterator Element UpstreamFailure)
  generalize stateAfter (callStep transition (pullLimit + 1)) (elements.length + 1) (state, _) = after at position ⊢
  obtain ⟨finalState, finalUpstream⟩ := after
  simp only at position
  subst position
  apply results_always_finished
  intro index
  rw [AsyncIterator.stateAfter_script, AsyncIterator.ofList_script_of_length_lt]
  omega

/--
For any upstream iterator that delivers `elements`, the second components of all emitted pairs equal `elements` in order.
-/
theorem emitted_second_components (pullLimit : Nat) (state : State Element)
    (upstream : AsyncIterator Element UpstreamFailure) (elements : List Element)
    (ending : IterationStep Element UpstreamFailure) (delivers : upstream.Delivers elements ending) :
    (emittedOutputs (results (callStep transition (pullLimit + 1)) elements.length (state, upstream))).map Prod.snd =
      elements := by
  rw [(results_of_delivers pullLimit state upstream elements ending delivers).1]
  clear delivers
  generalize state.previousElement = previous
  induction elements generalizing previous with
  | nil => rfl
  | cons element elements induction =>
    simp only [List.map_cons, List.zip_cons_cons, emittedOutputs, List.filterMap_cons, Option.bind_some,
      IterationStep.elementValue?] at induction ⊢
    rw [induction]

/--
For any upstream iterator that delivers `elements`, the first components of all emitted pairs equal `(state.previousElement :: elements.map some).dropLast`.
-/
theorem emitted_first_components (pullLimit : Nat) (state : State Element)
    (upstream : AsyncIterator Element UpstreamFailure) (elements : List Element)
    (ending : IterationStep Element UpstreamFailure) (delivers : upstream.Delivers elements ending) :
    (emittedOutputs (results (callStep transition (pullLimit + 1)) elements.length (state, upstream))).map Prod.fst =
      (state.previousElement :: elements.map some).dropLast := by
  rw [(results_of_delivers pullLimit state upstream elements ending delivers).1]
  clear delivers
  generalize state.previousElement = previous
  induction elements generalizing previous with
  | nil => rfl
  | cons element elements induction =>
    simp only [List.map_cons, List.zip_cons_cons, emittedOutputs, List.filterMap_cons, Option.bind_some,
      IterationStep.elementValue?] at induction ⊢
    rw [induction]
    simp

/--
After the first pair, the first component of every emitted pair equals `some` of the previous pair's second component.
-/
theorem emitted_first_component_is_previous_second_component (pullLimit : Nat) (state : State Element)
    (upstream : AsyncIterator Element UpstreamFailure) (elements : List Element)
    (ending : IterationStep Element UpstreamFailure) (delivers : upstream.Delivers elements ending) :
    ((emittedOutputs (results (callStep transition (pullLimit + 1)) elements.length (state, upstream))).map
        Prod.fst).tail =
      ((emittedOutputs (results (callStep transition (pullLimit + 1)) elements.length (state, upstream))).map
        Prod.snd).dropLast.map some := by
  rw [emitted_first_components pullLimit state upstream elements ending delivers,
    emitted_second_components pullLimit state upstream elements ending delivers]
  cases elements with
  | nil => rfl
  | cons element elements => simp [List.dropLast_cons_of_ne_nil, List.map_dropLast]

end AsyncPairwiseSequence
