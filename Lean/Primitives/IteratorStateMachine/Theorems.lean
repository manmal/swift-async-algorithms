import Primitives.AsyncIterator.Theorems
import Primitives.IteratorStateMachine.Driver

/-!
# Iterator State Machine Driver Theorems

In this file, we prove general laws about the iterator driver loop (`drive`, `callNext`, and `callStep`).
These laws connect the bounded-fuel Lean driver to the unbounded Swift `while true` shell.

Main laws:
- When `drive` or `callNext` completes, the driver advances the upstream iterator by the exact number of pulls performed.
- If a state machine satisfies `PullsAtMost` for `budget`, the driver always completes within `budget` pulls and ignores any higher `pullLimit`.
- If a state machine never requests `.pull`, the driver completes in zero pulls and never touches the upstream iterator.
-/

namespace Primitives

variable {State Output Failure UpstreamElement UpstreamFailure : Type}

/--
You use `PullsAtMost` to state that `transition` requests at most `budget` upstream pulls before it stops.

Because the condition checks every possible `.pulled element`, a proof of `PullsAtMost` guarantees termination for any upstream stream.
-/
def PullsAtMost (transition : Transition State UpstreamElement Output Failure) :
    Nat → IteratorEvent UpstreamElement → State → Prop
  | budget, event, state =>
    match transition state event with
    | (.emit _, _) => True
    | (.finish, _) => True
    | (.fail _, _) => True
    | (.pull, nextState) =>
      match budget with
      | 0 => False
      | remainingBudget + 1 => ∀ element, PullsAtMost transition remainingBudget (.pulled element) nextState

/--
You use `emittedOutputs` to extract every emitted `Output` value from a list of `callStep` results.
-/
def emittedOutputs {Output Failure : Type} (steps : List (Option (IterationStep Output Failure))) : List Output :=
  steps.filterMap fun step => step.bind IterationStep.elementValue?

variable (transition : Transition State UpstreamElement Output Failure)

/--
We use this step lemma to unfold `drive` when `transition` returns `.emit output`.
-/
theorem drive_of_emit {event : IteratorEvent UpstreamElement} {state nextState : State} {output : Output}
    (remainingPulls pulls : Nat) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (action : transition state event = (.emit output, nextState)) :
    drive transition remainingPulls pulls event state upstream =
      .completed (.element output) nextState upstream pulls := by
  rw [drive, action]

/--
We use this step lemma to unfold `drive` when `transition` returns `.finish`.
-/
theorem drive_of_finish {event : IteratorEvent UpstreamElement} {state nextState : State}
    (remainingPulls pulls : Nat) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (action : transition state event = (.finish, nextState)) :
    drive transition remainingPulls pulls event state upstream = .completed .finished nextState upstream pulls := by
  rw [drive, action]

/--
We use this step lemma to unfold `drive` when `transition` returns `.fail error`.
-/
theorem drive_of_fail {event : IteratorEvent UpstreamElement} {state nextState : State} {error : Failure}
    (remainingPulls pulls : Nat) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (action : transition state event = (.fail error, nextState)) :
    drive transition remainingPulls pulls event state upstream =
      .completed (.failure (.own error)) nextState upstream pulls := by
  rw [drive, action]

/--
We use this step lemma to unfold `drive` when `transition` returns `.pull` with zero `remainingPulls`.
-/
theorem drive_of_pull_without_remaining_pulls {event : IteratorEvent UpstreamElement} {state nextState : State}
    (pulls : Nat) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (action : transition state event = (.pull, nextState)) :
    drive transition 0 pulls event state upstream = .pullLimitExceeded := by
  rw [drive, action]

/--
We use this step lemma to unfold one `.pull` iteration of `drive` when the upstream iterator yields an element.
-/
theorem drive_of_pull_of_upstream_element {event : IteratorEvent UpstreamElement} {state nextState : State}
    {element : UpstreamElement} (remainingPulls pulls : Nat) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (action : transition state event = (.pull, nextState)) (upstreamStep : upstream.script 0 = .element element) :
    drive transition (remainingPulls + 1) pulls event state upstream =
      drive transition remainingPulls (pulls + 1) (.pulled (some element)) nextState upstream.next.2 := by
  rw [drive, action]
  simp only [AsyncIterator.next, upstreamStep]

/--
We use this step lemma to unfold one `.pull` iteration of `drive` when the upstream iterator yields `.finished`.
-/
theorem drive_of_pull_of_upstream_finished {event : IteratorEvent UpstreamElement} {state nextState : State}
    (remainingPulls pulls : Nat) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (action : transition state event = (.pull, nextState)) (upstreamStep : upstream.script 0 = .finished) :
    drive transition (remainingPulls + 1) pulls event state upstream =
      drive transition remainingPulls (pulls + 1) (.pulled none) nextState upstream.next.2 := by
  rw [drive, action]
  simp only [AsyncIterator.next, upstreamStep]

/--
We use this step lemma to unfold `drive` when `transition` returns `.pull` and the upstream iterator fails.
-/
theorem drive_of_pull_of_upstream_failure {event : IteratorEvent UpstreamElement} {state nextState : State}
    {error : UpstreamFailure} (remainingPulls pulls : Nat) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (action : transition state event = (.pull, nextState)) (upstreamStep : upstream.script 0 = .failure error) :
    drive transition (remainingPulls + 1) pulls event state upstream =
      .completed (.failure (.upstream error)) nextState upstream.next.2 (pulls + 1) := by
  rw [drive, action]
  simp only [AsyncIterator.next, upstreamStep]

/--
When `drive` completes, the driver performs between `0` and `remainingPulls` new pulls and advances `upstream` by that exact count.
-/
theorem drive_completed_pulls_and_upstream (remainingPulls pulls : Nat) (event : IteratorEvent UpstreamElement)
    (state : State) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (step : IterationStep Output (CallFailure Failure UpstreamFailure)) (finalState : State)
    (finalUpstream : AsyncIterator UpstreamElement UpstreamFailure) (finalPulls : Nat)
    (completed : drive transition remainingPulls pulls event state upstream =
      .completed step finalState finalUpstream finalPulls) :
    pulls ≤ finalPulls ∧ finalPulls ≤ pulls + remainingPulls ∧
      finalUpstream = stateAfter AsyncIterator.next (finalPulls - pulls) upstream := by
  induction remainingPulls generalizing pulls event state upstream with
  | zero =>
    rcases action : transition state event with ⟨kind, nextState⟩
    cases kind with
    | emit output =>
      rw [drive_of_emit transition _ _ _ action] at completed
      cases completed
      simp [stateAfter]
    | finish =>
      rw [drive_of_finish transition _ _ _ action] at completed
      cases completed
      simp [stateAfter]
    | fail error =>
      rw [drive_of_fail transition _ _ _ action] at completed
      cases completed
      simp [stateAfter]
    | pull =>
      rw [drive_of_pull_without_remaining_pulls transition _ _ action] at completed
      cases completed
  | succ remainingPulls induction =>
    rcases action : transition state event with ⟨kind, nextState⟩
    cases kind with
    | emit output =>
      rw [drive_of_emit transition _ _ _ action] at completed
      cases completed
      simp [stateAfter]
    | finish =>
      rw [drive_of_finish transition _ _ _ action] at completed
      cases completed
      simp [stateAfter]
    | fail error =>
      rw [drive_of_fail transition _ _ _ action] at completed
      cases completed
      simp [stateAfter]
    | pull =>
      rcases upstreamStep : upstream.script 0 with element | _ | error
      · rw [drive_of_pull_of_upstream_element transition _ _ _ action upstreamStep] at completed
        obtain ⟨lower, upper, position⟩ := induction _ _ _ _ completed
        refine ⟨by omega, by omega, ?_⟩
        rw [show finalPulls - pulls = (finalPulls - (pulls + 1)) + 1 by omega, stateAfter, position]
      · rw [drive_of_pull_of_upstream_finished transition _ _ _ action upstreamStep] at completed
        obtain ⟨lower, upper, position⟩ := induction _ _ _ _ completed
        refine ⟨by omega, by omega, ?_⟩
        rw [show finalPulls - pulls = (finalPulls - (pulls + 1)) + 1 by omega, stateAfter, position]
      · rw [drive_of_pull_of_upstream_failure transition _ _ _ action upstreamStep] at completed
        cases completed
        simp [stateAfter]

/--
When `callNext` completes, the driver pulls at most `pullLimit` times and advances `upstream` by `finalPulls`.
-/
theorem callNext_completed_pulls_and_upstream (pullLimit : Nat) (state : State)
    (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (step : IterationStep Output (CallFailure Failure UpstreamFailure)) (finalState : State)
    (finalUpstream : AsyncIterator UpstreamElement UpstreamFailure) (finalPulls : Nat)
    (completed : callNext transition pullLimit state upstream = .completed step finalState finalUpstream finalPulls) :
    finalPulls ≤ pullLimit ∧ finalUpstream = stateAfter AsyncIterator.next finalPulls upstream := by
  obtain ⟨_, upper, position⟩ :=
    drive_completed_pulls_and_upstream transition pullLimit 0 .next state upstream step finalState finalUpstream
      finalPulls completed
  exact ⟨by omega, by simpa using position⟩

/--
We use this helper to split a `PullsAtMost` proof when `transition` returns `.pull` into a smaller budget for every `.pulled` input.
-/
theorem pullsAtMost_of_pull {budget : Nat} {event : IteratorEvent UpstreamElement} {state nextState : State}
    (action : transition state event = (.pull, nextState)) (within : PullsAtMost transition budget event state) :
    ∃ remainingBudget, budget = remainingBudget + 1 ∧
      ∀ element, PullsAtMost transition remainingBudget (.pulled element) nextState := by
  unfold PullsAtMost at within
  rw [action] at within
  cases budget with
  | zero => exact within.elim
  | succ remainingBudget => exact ⟨remainingBudget, rfl, within⟩

/--
We use this helper to prove `PullsAtMost` for any budget when `transition` does not return `.pull`.
-/
theorem pullsAtMost_of_not_pull {budget : Nat} {event : IteratorEvent UpstreamElement} {state : State}
    (notPull : (transition state event).1 ≠ .pull) : PullsAtMost transition budget event state := by
  unfold PullsAtMost
  rcases action : transition state event with ⟨kind, nextState⟩
  rw [action] at notPull
  cases kind <;> simp_all

/--
When a state machine obeys `PullsAtMost` for `budget`, the driver returns the exact same result for any pull limit at or above `budget`.

For a Swift engineer, this law shows that the bounded-fuel Lean model agrees with the unbounded `while true` loop in Swift.
-/
theorem drive_independent_of_pull_limit_within_budget (budget : Nat) :
    ∀ (remainingPulls otherRemainingPulls pulls : Nat) (event : IteratorEvent UpstreamElement) (state : State)
      (upstream : AsyncIterator UpstreamElement UpstreamFailure),
      PullsAtMost transition budget event state → budget ≤ remainingPulls → budget ≤ otherRemainingPulls →
        drive transition remainingPulls pulls event state upstream =
          drive transition otherRemainingPulls pulls event state upstream := by
  induction budget with
  | zero =>
    intro remainingPulls otherRemainingPulls pulls event state upstream within _ _
    rcases action : transition state event with ⟨kind, nextState⟩
    cases kind with
    | emit output => rw [drive_of_emit transition _ _ _ action, drive_of_emit transition _ _ _ action]
    | finish => rw [drive_of_finish transition _ _ _ action, drive_of_finish transition _ _ _ action]
    | fail error => rw [drive_of_fail transition _ _ _ action, drive_of_fail transition _ _ _ action]
    | pull =>
      obtain ⟨_, impossible, _⟩ := pullsAtMost_of_pull transition action within
      cases impossible
  | succ budget induction =>
    intro remainingPulls otherRemainingPulls pulls event state upstream within enough otherEnough
    rcases action : transition state event with ⟨kind, nextState⟩
    cases kind with
    | emit output => rw [drive_of_emit transition _ _ _ action, drive_of_emit transition _ _ _ action]
    | finish => rw [drive_of_finish transition _ _ _ action, drive_of_finish transition _ _ _ action]
    | fail error => rw [drive_of_fail transition _ _ _ action, drive_of_fail transition _ _ _ action]
    | pull =>
      obtain ⟨remainingBudget, budgetEquality, continuation⟩ := pullsAtMost_of_pull transition action within
      cases budgetEquality
      obtain ⟨remaining, rfl⟩ : ∃ remaining, remainingPulls = remaining + 1 := ⟨remainingPulls - 1, by omega⟩
      obtain ⟨otherRemaining, rfl⟩ : ∃ otherRemaining, otherRemainingPulls = otherRemaining + 1 :=
        ⟨otherRemainingPulls - 1, by omega⟩
      rcases upstreamStep : upstream.script 0 with element | _ | error
      · rw [drive_of_pull_of_upstream_element transition _ _ _ action upstreamStep,
          drive_of_pull_of_upstream_element transition _ _ _ action upstreamStep]
        exact induction _ _ _ _ _ _ (continuation _) (by omega) (by omega)
      · rw [drive_of_pull_of_upstream_finished transition _ _ _ action upstreamStep,
          drive_of_pull_of_upstream_finished transition _ _ _ action upstreamStep]
        exact induction _ _ _ _ _ _ (continuation _) (by omega) (by omega)
      · rw [drive_of_pull_of_upstream_failure transition _ _ _ action upstreamStep,
          drive_of_pull_of_upstream_failure transition _ _ _ action upstreamStep]

/--
When a state machine obeys `PullsAtMost` for `budget` and `budget ≤ remainingPulls`, the driver always completes in at most `pulls + budget` pulls.
-/
theorem drive_completes_within_budget (budget : Nat) :
    ∀ (remainingPulls pulls : Nat) (event : IteratorEvent UpstreamElement) (state : State)
      (upstream : AsyncIterator UpstreamElement UpstreamFailure),
      PullsAtMost transition budget event state → budget ≤ remainingPulls →
        ∃ step finalState finalUpstream finalPulls,
          drive transition remainingPulls pulls event state upstream =
            .completed step finalState finalUpstream finalPulls ∧ finalPulls ≤ pulls + budget := by
  induction budget with
  | zero =>
    intro remainingPulls pulls event state upstream within _
    rcases action : transition state event with ⟨kind, nextState⟩
    cases kind with
    | emit output => exact ⟨_, _, _, _, drive_of_emit transition _ _ _ action, by omega⟩
    | finish => exact ⟨_, _, _, _, drive_of_finish transition _ _ _ action, by omega⟩
    | fail error => exact ⟨_, _, _, _, drive_of_fail transition _ _ _ action, by omega⟩
    | pull =>
      obtain ⟨_, impossible, _⟩ := pullsAtMost_of_pull transition action within
      cases impossible
  | succ budget induction =>
    intro remainingPulls pulls event state upstream within enough
    rcases action : transition state event with ⟨kind, nextState⟩
    cases kind with
    | emit output => exact ⟨_, _, _, _, drive_of_emit transition _ _ _ action, by omega⟩
    | finish => exact ⟨_, _, _, _, drive_of_finish transition _ _ _ action, by omega⟩
    | fail error => exact ⟨_, _, _, _, drive_of_fail transition _ _ _ action, by omega⟩
    | pull =>
      obtain ⟨remainingBudget, budgetEquality, continuation⟩ := pullsAtMost_of_pull transition action within
      cases budgetEquality
      obtain ⟨remaining, rfl⟩ : ∃ remaining, remainingPulls = remaining + 1 := ⟨remainingPulls - 1, by omega⟩
      rcases upstreamStep : upstream.script 0 with element | _ | error
      · rw [drive_of_pull_of_upstream_element transition _ _ _ action upstreamStep]
        obtain ⟨step, finalState, finalUpstream, finalPulls, completed, bounded⟩ :=
          induction remaining (pulls + 1) _ _ upstream.next.2 (continuation _) (by omega)
        exact ⟨step, finalState, finalUpstream, finalPulls, completed, by omega⟩
      · rw [drive_of_pull_of_upstream_finished transition _ _ _ action upstreamStep]
        obtain ⟨step, finalState, finalUpstream, finalPulls, completed, bounded⟩ :=
          induction remaining (pulls + 1) _ _ upstream.next.2 (continuation _) (by omega)
        exact ⟨step, finalState, finalUpstream, finalPulls, completed, by omega⟩
      · rw [drive_of_pull_of_upstream_failure transition _ _ _ action upstreamStep]
        exact ⟨_, _, _, _, rfl, by omega⟩

/--
When `PullsAtMost` holds with budget `0`, the driver completes immediately and leaves any upstream iterator untouched.
-/
theorem drive_never_touches_upstream_without_pull_budget (event : IteratorEvent UpstreamElement) (state : State)
    (within : PullsAtMost transition 0 event state) :
    ∃ (step : IterationStep Output (CallFailure Failure UpstreamFailure)) (finalState : State),
      ∀ (remainingPulls pulls : Nat) (upstream : AsyncIterator UpstreamElement UpstreamFailure),
        drive transition remainingPulls pulls event state upstream = .completed step finalState upstream pulls := by
  rcases action : transition state event with ⟨kind, nextState⟩
  cases kind with
  | emit output => exact ⟨_, _, fun _ _ _ => drive_of_emit transition _ _ _ action⟩
  | finish => exact ⟨_, _, fun _ _ _ => drive_of_finish transition _ _ _ action⟩
  | fail error => exact ⟨_, _, fun _ _ _ => drive_of_fail transition _ _ _ action⟩
  | pull =>
    obtain ⟨_, impossible, _⟩ := pullsAtMost_of_pull transition action within
    cases impossible

/--
If a state machine never returns `.pull`, then `callNext` always completes in zero pulls for every `pullLimit` and every `upstream`.
-/
theorem callNext_never_touches_upstream_of_never_pull (state : State)
    (neverPull : ∀ (anyState : State) (event : IteratorEvent UpstreamElement), (transition anyState event).1 ≠ .pull) :
    ∃ (step : IterationStep Output (CallFailure Failure UpstreamFailure)) (finalState : State),
      ∀ (pullLimit : Nat) (upstream : AsyncIterator UpstreamElement UpstreamFailure),
        callNext transition pullLimit state upstream = .completed step finalState upstream 0 := by
  obtain ⟨step, finalState, unchanged⟩ := drive_never_touches_upstream_without_pull_budget transition .next state
    (pullsAtMost_of_not_pull transition (neverPull state .next))
  exact ⟨step, finalState, fun pullLimit upstream => unchanged pullLimit 0 upstream⟩

/--
We use this helper to rewrite `callStep` when `callNext` returns `.completed`.
-/
theorem callStep_of_completed {pullLimit : Nat} {state : State} {upstream : AsyncIterator UpstreamElement UpstreamFailure}
    {step : IterationStep Output (CallFailure Failure UpstreamFailure)} {finalState : State}
    {finalUpstream : AsyncIterator UpstreamElement UpstreamFailure} {finalPulls : Nat}
    (completed : callNext transition pullLimit state upstream = .completed step finalState finalUpstream finalPulls) :
    callStep transition pullLimit (state, upstream) = (some step, (finalState, finalUpstream)) := by
  simp [callStep, completed]

/--
We use this helper to rewrite `callStep` when `callNext` returns `.pullLimitExceeded`.
-/
theorem callStep_of_pullLimitExceeded {pullLimit : Nat} {state : State}
    {upstream : AsyncIterator UpstreamElement UpstreamFailure}
    (exceeded : callNext transition pullLimit state upstream = .pullLimitExceeded) :
    callStep transition pullLimit (state, upstream) = (none, (state, upstream)) := by
  simp [callStep, exceeded]

end Primitives
