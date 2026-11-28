import Primitives.AsyncIterator.Theorems
import Primitives.IteratorStateMachine.Driver

namespace Primitives

variable {State Output Failure UpstreamElement UpstreamFailure : Type}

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

def emittedOutputs {Output Failure : Type} (steps : List (Option (IterationStep Output Failure))) : List Output :=
  steps.filterMap fun step => step.bind IterationStep.elementValue?

variable (transition : Transition State UpstreamElement Output Failure)

theorem drive_of_emit {event : IteratorEvent UpstreamElement} {state nextState : State} {output : Output}
    (remainingPulls pulls : Nat) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (action : transition state event = (.emit output, nextState)) :
    drive transition remainingPulls pulls event state upstream =
      .completed (.element output) nextState upstream pulls := by
  rw [drive, action]

theorem drive_of_finish {event : IteratorEvent UpstreamElement} {state nextState : State}
    (remainingPulls pulls : Nat) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (action : transition state event = (.finish, nextState)) :
    drive transition remainingPulls pulls event state upstream = .completed .finished nextState upstream pulls := by
  rw [drive, action]

theorem drive_of_fail {event : IteratorEvent UpstreamElement} {state nextState : State} {error : Failure}
    (remainingPulls pulls : Nat) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (action : transition state event = (.fail error, nextState)) :
    drive transition remainingPulls pulls event state upstream =
      .completed (.failure (.own error)) nextState upstream pulls := by
  rw [drive, action]

theorem drive_of_pull_without_remaining_pulls {event : IteratorEvent UpstreamElement} {state nextState : State}
    (pulls : Nat) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (action : transition state event = (.pull, nextState)) :
    drive transition 0 pulls event state upstream = .pullLimitExceeded := by
  rw [drive, action]

theorem drive_of_pull_of_upstream_element {event : IteratorEvent UpstreamElement} {state nextState : State}
    {element : UpstreamElement} (remainingPulls pulls : Nat) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (action : transition state event = (.pull, nextState)) (upstreamStep : upstream.script 0 = .element element) :
    drive transition (remainingPulls + 1) pulls event state upstream =
      drive transition remainingPulls (pulls + 1) (.pulled (some element)) nextState upstream.next.2 := by
  rw [drive, action]
  simp only [AsyncIterator.next, upstreamStep]

theorem drive_of_pull_of_upstream_finished {event : IteratorEvent UpstreamElement} {state nextState : State}
    (remainingPulls pulls : Nat) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (action : transition state event = (.pull, nextState)) (upstreamStep : upstream.script 0 = .finished) :
    drive transition (remainingPulls + 1) pulls event state upstream =
      drive transition remainingPulls (pulls + 1) (.pulled none) nextState upstream.next.2 := by
  rw [drive, action]
  simp only [AsyncIterator.next, upstreamStep]

theorem drive_of_pull_of_upstream_failure {event : IteratorEvent UpstreamElement} {state nextState : State}
    {error : UpstreamFailure} (remainingPulls pulls : Nat) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (action : transition state event = (.pull, nextState)) (upstreamStep : upstream.script 0 = .failure error) :
    drive transition (remainingPulls + 1) pulls event state upstream =
      .completed (.failure (.upstream error)) nextState upstream.next.2 (pulls + 1) := by
  rw [drive, action]
  simp only [AsyncIterator.next, upstreamStep]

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

theorem pullsAtMost_of_pull {budget : Nat} {event : IteratorEvent UpstreamElement} {state nextState : State}
    (action : transition state event = (.pull, nextState)) (within : PullsAtMost transition budget event state) :
    ∃ remainingBudget, budget = remainingBudget + 1 ∧
      ∀ element, PullsAtMost transition remainingBudget (.pulled element) nextState := by
  unfold PullsAtMost at within
  rw [action] at within
  cases budget with
  | zero => exact within.elim
  | succ remainingBudget => exact ⟨remainingBudget, rfl, within⟩

theorem pullsAtMost_of_not_pull {budget : Nat} {event : IteratorEvent UpstreamElement} {state : State}
    (notPull : (transition state event).1 ≠ .pull) : PullsAtMost transition budget event state := by
  unfold PullsAtMost
  rcases action : transition state event with ⟨kind, nextState⟩
  rw [action] at notPull
  cases kind <;> simp_all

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

theorem callNext_never_touches_upstream_of_never_pull (state : State)
    (neverPull : ∀ (anyState : State) (event : IteratorEvent UpstreamElement), (transition anyState event).1 ≠ .pull) :
    ∃ (step : IterationStep Output (CallFailure Failure UpstreamFailure)) (finalState : State),
      ∀ (pullLimit : Nat) (upstream : AsyncIterator UpstreamElement UpstreamFailure),
        callNext transition pullLimit state upstream = .completed step finalState upstream 0 := by
  obtain ⟨step, finalState, unchanged⟩ := drive_never_touches_upstream_without_pull_budget transition .next state
    (pullsAtMost_of_not_pull transition (neverPull state .next))
  exact ⟨step, finalState, fun pullLimit upstream => unchanged pullLimit 0 upstream⟩

theorem callStep_of_completed {pullLimit : Nat} {state : State} {upstream : AsyncIterator UpstreamElement UpstreamFailure}
    {step : IterationStep Output (CallFailure Failure UpstreamFailure)} {finalState : State}
    {finalUpstream : AsyncIterator UpstreamElement UpstreamFailure} {finalPulls : Nat}
    (completed : callNext transition pullLimit state upstream = .completed step finalState finalUpstream finalPulls) :
    callStep transition pullLimit (state, upstream) = (some step, (finalState, finalUpstream)) := by
  simp [callStep, completed]

theorem callStep_of_pullLimitExceeded {pullLimit : Nat} {state : State}
    {upstream : AsyncIterator UpstreamElement UpstreamFailure}
    (exceeded : callNext transition pullLimit state upstream = .pullLimitExceeded) :
    callStep transition pullLimit (state, upstream) = (none, (state, upstream)) := by
  simp [callStep, exceeded]

end Primitives
