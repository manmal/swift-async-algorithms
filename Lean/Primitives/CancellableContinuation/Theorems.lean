import Primitives.CancellableContinuation.Model

namespace CancellableContinuation

variable {Raw Success : Type}

def run : State Raw Success → List (Event Raw Success) → List (Action Raw Success) × State Raw Success
  | state, [] => ([], state)
  | state, event :: rest =>
    ((transition state event).1 :: (run (transition state event).2 rest).1,
      (run (transition state event).2 rest).2)

def State.waited : State Raw Success → Bool
  | .waiting _ | .delivered | .thrown | .finished => true
  | _ => false

def State.resumeArrived : State Raw Success → Bool
  | .resumed _ | .delivered | .refused | .finished => true
  | _ => false

def State.cancelWon : State Raw Success → Bool
  | .cancelled | .thrown | .refused | .finished => true
  | _ => false

def State.settled : State Raw Success → Bool
  | .delivered | .thrown | .finished => true
  | _ => false

def State.committed : State Raw Success → Bool
  | .resumed _ | .delivered => true
  | _ => false

def State.isDelivered : State Raw Success → Bool
  | .delivered => true
  | _ => false

def Event.isWait : Event Raw Success → Bool
  | .wait _ => true
  | _ => false

def Event.isResume : Event Raw Success → Bool
  | .resume _ => true
  | _ => false

def Event.isCancel : Event Raw Success → Bool
  | .cancel => true
  | _ => false

def Action.resumedRaw : Action Raw Success → Option Raw
  | .resume (.returning raw _) | .resume (.throwing raw) | .deliver raw _ => some raw
  | _ => none

def Action.returnedValue : Action Raw Success → Option Success
  | .resume (.returning _ value) | .deliver _ value => some value
  | _ => none

def Action.resumesRaw (action : Action Raw Success) : Bool := action.resumedRaw.isSome

def Action.returnsValue (action : Action Raw Success) : Bool := action.returnedValue.isSome

def Action.throws : Action Raw Success → Bool
  | .resume (.throwing _) => true
  | _ => false

def Action.reportsDelivered : Action Raw Success → Bool
  | .report delivered => delivered
  | .deliver _ _ => true
  | _ => false

def Action.reportsRefused : Action Raw Success → Bool
  | .report delivered => !delivered
  | _ => false

def Action.isTrap : Action Raw Success → Bool
  | .trap _ => true
  | _ => false

def count (flag : Bool) : Nat := if flag then 1 else 0

def respectsProtocol (events : List (Event Raw Success)) : Prop :=
  events.countP Event.isWait = 1 ∧ events.countP Event.isResume ≤ 1

theorem countP_cons_count {Element : Type} (predicate : Element → Bool) (head : Element)
    (tail : List Element) :
    (head :: tail).countP predicate = tail.countP predicate + count (predicate head) := by
  simp [List.countP_cons, count]

theorem settled_iff_waited_and_decided (state : State Raw Success) :
    state.settled = (state.waited && (state.resumeArrived || state.cancelWon)) := by
  cases state <;> rfl

theorem committed_and_waited_iff_delivered (state : State Raw Success) :
    (state.committed && state.waited) = state.isDelivered := by
  cases state <;> rfl

theorem transition_resumes_raw_exactly_when_it_settles (state : State Raw Success)
    (event : Event Raw Success) :
    count (transition state event).1.resumesRaw + count state.settled =
      count (transition state event).2.settled := by
  cases state <;> cases event <;> rfl

theorem transition_reports_delivered_exactly_when_it_commits (state : State Raw Success)
    (event : Event Raw Success) :
    count (transition state event).1.reportsDelivered + count state.committed =
      count (transition state event).2.committed := by
  cases state <;> cases event <;> rfl

theorem transition_returns_value_exactly_when_it_delivers (state : State Raw Success)
    (event : Event Raw Success) :
    count (transition state event).1.returnsValue + count state.isDelivered =
      count (transition state event).2.isDelivered := by
  cases state <;> cases event <;> rfl

theorem run_resumes_raw_exactly_when_it_settles (state : State Raw Success)
    (events : List (Event Raw Success)) :
    (run state events).1.countP Action.resumesRaw + count state.settled =
      count (run state events).2.settled := by
  induction events generalizing state with
  | nil => simp [run]
  | cons event rest induction =>
    have step := transition_resumes_raw_exactly_when_it_settles state event
    have continued := induction (transition state event).2
    simp only [run, countP_cons_count]
    omega

theorem run_reports_delivered_exactly_when_it_commits (state : State Raw Success)
    (events : List (Event Raw Success)) :
    (run state events).1.countP Action.reportsDelivered + count state.committed =
      count (run state events).2.committed := by
  induction events generalizing state with
  | nil => simp [run]
  | cons event rest induction =>
    have step := transition_reports_delivered_exactly_when_it_commits state event
    have continued := induction (transition state event).2
    simp only [run, countP_cons_count]
    omega

theorem run_returns_value_exactly_when_it_delivers (state : State Raw Success)
    (events : List (Event Raw Success)) :
    (run state events).1.countP Action.returnsValue + count state.isDelivered =
      count (run state events).2.isDelivered := by
  induction events generalizing state with
  | nil => simp [run]
  | cons event rest induction =>
    have step := transition_returns_value_exactly_when_it_delivers state event
    have continued := induction (transition state event).2
    simp only [run, countP_cons_count]
    omega

theorem run_waited (state : State Raw Success) (events : List (Event Raw Success)) :
    (run state events).2.waited = (state.waited || events.any Event.isWait) := by
  induction events generalizing state with
  | nil => simp [run]
  | cons event rest induction =>
    simp only [run, induction, List.any_cons]
    cases state <;> cases event <;> simp [transition, State.waited, Event.isWait]

theorem run_decided (state : State Raw Success) (events : List (Event Raw Success)) :
    ((run state events).2.resumeArrived || (run state events).2.cancelWon) =
      (state.resumeArrived || state.cancelWon ||
        events.any (fun event => event.isResume || event.isCancel)) := by
  induction events generalizing state with
  | nil => simp [run]
  | cons event rest induction =>
    simp only [run, induction, List.any_cons]
    cases state <;> cases event <;>
      simp [transition, State.resumeArrived, State.cancelWon, Event.isResume, Event.isCancel]

theorem run_resume_arrived (state : State Raw Success) (events : List (Event Raw Success)) :
    (run state events).2.resumeArrived = (state.resumeArrived || events.any Event.isResume) := by
  induction events generalizing state with
  | nil => simp [run]
  | cons event rest induction =>
    simp only [run, induction, List.any_cons]
    cases state <;> cases event <;> simp [transition, State.resumeArrived, Event.isResume]

theorem run_cancel_won_without_resume (state : State Raw Success) (events : List (Event Raw Success))
    (noResume : events.any Event.isResume = false) (notArrived : state.resumeArrived = false) :
    (run state events).2.cancelWon = (state.cancelWon || events.any Event.isCancel) := by
  induction events generalizing state with
  | nil => simp [run]
  | cons event rest induction =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at noResume
    have arrived : (transition state event).2.resumeArrived = false := by
      cases state <;> cases event <;> simp_all [transition, State.resumeArrived, Event.isResume]
    simp only [run, induction _ noResume.2 arrived, List.any_cons]
    cases state <;> cases event <;>
      simp_all [transition, State.cancelWon, State.resumeArrived, Event.isCancel, Event.isResume]

theorem raw_continuation_resumed_at_most_once (events : List (Event Raw Success)) :
    (run .idle events).1.countP Action.resumesRaw ≤ 1 := by
  have law := run_resumes_raw_exactly_when_it_settles (.idle : State Raw Success) events
  have bound : count (run (.idle : State Raw Success) events).2.settled ≤ 1 := by
    simp only [count]; split <;> omega
  simp only [count, State.settled] at law bound ⊢
  omega

theorem raw_continuation_resumed_once_exactly_when_wait_meets_resume_or_cancel
    (events : List (Event Raw Success)) :
    (run .idle events).1.countP Action.resumesRaw = 1 ↔
      (events.any Event.isWait ∧
        events.any (fun event => event.isResume || event.isCancel)) := by
  have law := run_resumes_raw_exactly_when_it_settles (.idle : State Raw Success) events
  have waited := run_waited (.idle : State Raw Success) events
  have decided := run_decided (.idle : State Raw Success) events
  have final := settled_iff_waited_and_decided (run (.idle : State Raw Success) events).2
  rw [waited, decided] at final
  rw [final] at law
  simp only [count, State.settled, State.waited, State.resumeArrived, State.cancelWon,
    Bool.false_or] at law
  cases wait : events.any Event.isWait <;>
    cases signal : events.any (fun event => event.isResume || event.isCancel) <;>
    simp only [wait, signal, Bool.and_self, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero, and_false, and_true,
      iff_false, iff_true] at law ⊢ <;> omega

theorem resume_reports_delivered_exactly_when_waiter_returns_value (events : List (Event Raw Success))
    (hasWait : events.any Event.isWait) :
    (run .idle events).1.any Action.reportsDelivered = (run .idle events).1.any Action.returnsValue := by
  have reported := run_reports_delivered_exactly_when_it_commits (.idle : State Raw Success) events
  have returned := run_returns_value_exactly_when_it_delivers (.idle : State Raw Success) events
  have waited := run_waited (.idle : State Raw Success) events
  have both := committed_and_waited_iff_delivered (run (.idle : State Raw Success) events).2
  simp only [hasWait, Bool.or_true] at waited
  rw [waited, Bool.and_true] at both
  rw [both] at reported
  simp only [count, State.committed, State.isDelivered, Bool.false_eq_true, ↓reduceIte,
    Nat.add_zero] at reported returned
  have equal : (run .idle events).1.countP Action.reportsDelivered =
      (run .idle events).1.countP Action.returnsValue := by omega
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true, ← List.countP_pos_iff,
    ← List.countP_pos_iff, equal]

theorem cancel_changes_nothing_after_commitment (state : State Raw Success)
    (committed : state.committed = true) :
    transition state .cancel = (.nothing, state) := by
  cases state <;> simp_all [State.committed, transition]

theorem cancel_changes_nothing_after_delivered_report (state : State Raw Success) (value : Success)
    (delivered : (transition state (.resume value)).1.reportsDelivered = true) :
    transition (transition state (.resume value)).2 .cancel = (.nothing, (transition state (.resume value)).2) := by
  cases state <;> simp_all [transition, Action.reportsDelivered]

theorem cancels_change_nothing_after_commitment (state : State Raw Success) (count : Nat)
    (committed : state.committed = true) :
    run state (List.replicate count .cancel) =
      (List.replicate count .nothing, state) := by
  induction count with
  | zero => rfl
  | succ count induction =>
    simp [List.replicate_succ, run, cancel_changes_nothing_after_commitment state committed, induction]

theorem no_misuse_trap_within_budget (state : State Raw Success) (events : List (Event Raw Success))
    (waitBudget : events.countP Event.isWait + count state.waited ≤ 1)
    (resumeBudget : events.countP Event.isResume + count state.resumeArrived ≤ 1) :
    ∀ action ∈ (run state events).1, action.isTrap = false := by
  induction events generalizing state with
  | nil => simp [run]
  | cons event rest induction =>
    intro action member
    simp only [run, List.mem_cons] at member
    simp only [List.countP_cons] at waitBudget resumeBudget
    rcases member with head | tail
    · subst head
      cases state <;> cases event <;>
        simp_all [transition, Action.isTrap, count, State.waited, State.resumeArrived,
          Event.isWait, Event.isResume]
    · apply induction _ _ _ action tail
      · cases state <;> cases event <;>
          simp_all [transition, count, State.waited, Event.isWait] <;> omega
      · cases state <;> cases event <;>
          simp_all [transition, count, State.resumeArrived, Event.isResume] <;> omega

theorem no_misuse_trap_under_protocol (events : List (Event Raw Success))
    (protocol : respectsProtocol events) :
    ∀ action ∈ (run .idle events).1, action.isTrap = false :=
  no_misuse_trap_within_budget _ _ (by simp [count, State.waited, protocol.1])
    (by simp [count, State.resumeArrived]; exact protocol.2)

theorem returned_value_comes_from_resume (state : State Raw Success)
    (events : List (Event Raw Success)) (action : Action Raw Success) (value : Success)
    (member : action ∈ (run state events).1) (returned : action.returnedValue = some value) :
    state = .resumed value ∨ Event.resume value ∈ events := by
  induction events generalizing state with
  | nil => simp [run] at member
  | cons event rest induction =>
    simp only [run, List.mem_cons] at member
    rcases member with head | tail
    · subst head
      cases state <;> cases event <;> simp_all [transition, Action.returnedValue]
    · rcases induction _ tail with stored | later
      · cases state <;> cases event <;> simp_all [transition]
      · exact Or.inr (List.mem_cons_of_mem _ later)

theorem resumed_raw_comes_from_wait (state : State Raw Success)
    (events : List (Event Raw Success)) (action : Action Raw Success) (raw : Raw)
    (member : action ∈ (run state events).1) (resumed : action.resumedRaw = some raw) :
    state = .waiting raw ∨ Event.wait raw ∈ events := by
  induction events generalizing state with
  | nil => simp [run] at member
  | cons event rest induction =>
    simp only [run, List.mem_cons] at member
    rcases member with head | tail
    · subst head
      cases state <;> cases event <;> simp_all [transition, Action.resumedRaw]
    · rcases induction _ tail with stored | later
      · cases state <;> cases event <;> simp_all [transition]
      · exact Or.inr (List.mem_cons_of_mem _ later)

theorem waiter_receives_the_resumed_value (events : List (Event Raw Success))
    (action : Action Raw Success) (value : Success)
    (member : action ∈ (run .idle events).1) (returned : action.returnedValue = some value) :
    Event.resume value ∈ events := by
  rcases returned_value_comes_from_resume _ _ _ _ member returned with stored | later
  · cases stored
  · exact later

theorem only_the_waiter_is_resumed (events : List (Event Raw Success))
    (action : Action Raw Success) (raw : Raw)
    (member : action ∈ (run .idle events).1) (resumed : action.resumedRaw = some raw) :
    Event.wait raw ∈ events := by
  rcases resumed_raw_comes_from_wait _ _ _ _ member resumed with stored | later
  · cases stored
  · exact later

theorem resume_delivers_exactly_when_no_cancel_came_first (before : List (Event Raw Success))
    (value : Success) (noResume : before.any Event.isResume = false) :
    (transition (run .idle before).2 (.resume value)).1.reportsDelivered =
      !(before.any Event.isCancel) := by
  have arrived := run_resume_arrived (.idle : State Raw Success) before
  have won := run_cancel_won_without_resume (.idle : State Raw Success) before noResume rfl
  simp only [noResume, State.resumeArrived, Bool.or_false] at arrived
  simp only [State.cancelWon, Bool.false_or] at won
  rw [← won]
  clear won
  generalize (run .idle before).2 = state at arrived ⊢
  cases state <;> simp_all [transition, Action.reportsDelivered]

theorem resume_reports_refused_exactly_when_cancel_won (state : State Raw Success) (value : Success)
    (notArrived : state.resumeArrived = false) :
    (transition state (.resume value)).1.reportsRefused = state.cancelWon := by
  cases state <;> simp_all [transition, Action.reportsRefused, State.cancelWon, State.resumeArrived]

theorem waiter_throws_exactly_when_cancel_won (state : State Raw Success) (raw : Raw)
    (notWaited : state.waited = false) :
    (transition state (.wait raw)).1.throws = state.cancelWon := by
  cases state <;> simp_all [transition, Action.throws, State.cancelWon, State.waited]

theorem wait_after_resume_returns_at_once (value : Success) (raw : Raw) :
    transition (.resumed value : State Raw Success) (.wait raw) =
      (.resume (.returning raw value), .delivered) := rfl

theorem wait_after_cancel_throws_at_once (raw : Raw) :
    transition (.cancelled : State Raw Success) (.wait raw) = (.resume (.throwing raw), .thrown) := rfl

theorem cancel_while_waiting_throws (raw : Raw) :
    transition (.waiting raw : State Raw Success) .cancel = (.resume (.throwing raw), .thrown) := rfl

theorem resume_after_cancel_reports_refused (value : Success) :
    transition (.thrown : State Raw Success) (.resume value) = (.report false, .finished) ∧
      transition (.cancelled : State Raw Success) (.resume value) = (.report false, .refused) :=
  ⟨rfl, rfl⟩

theorem resume_while_waiting_delivers (raw : Raw) (value : Success) :
    transition (.waiting raw : State Raw Success) (.resume value) = (.deliver raw value, .delivered) :=
  rfl

end CancellableContinuation
