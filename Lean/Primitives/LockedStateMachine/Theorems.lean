import Primitives.LockedStateMachine.Driver

/-!
# Locked State Machine Driver Theorems

In this file, we prove component-independent laws for any `LockedStateMachine` driver execution.
Every component built on `LockedStateMachine` (such as `AsyncMutex`) inherits these guarantees directly.

Main laws:
- In every reachable state, `system.rawResumes handle` equals `1` if the continuation for `handle` is settled, and `0` otherwise.
- For any component and any client protocol `permitted`, the driver resumes the raw continuation of every handle at most once.
-/

namespace LockedStateMachine

open CancellableContinuation (count)

variable {State Event Output Failure Context : Type}

/--
We use this simp lemma to simplify a lookup at the exact index updated by `updateAt`.
-/
@[simp] theorem updateAt_same {Value : Type} (function : Nat → Value) (index : Nat) (value : Value) :
    updateAt function index value index = value := by
  simp [updateAt]

/--
We use this simp lemma to drop `updateAt` when you read an index different from the updated index.
-/
@[simp] theorem updateAt_other {Value : Type} (function : Nat → Value) (index other : Nat)
    (value : Value) (different : other ≠ index) :
    updateAt function index value other = function other := by
  simp [updateAt, different]

/--
We use this helper to connect `rawResumption` in the driver to `Action.resumesRaw` in `CancellableContinuation`.
-/
theorem rawResumption_isSome (action : CancellableContinuation.Action Nat Unit) :
    (rawResumption action).isSome = action.resumesRaw := by
  cases action <;> try rfl
  rename_i resumption
  cases resumption <;> rfl

/--
We use this step lemma to prove that `System.signal` preserves the invariant that `rawResumes` equals `count settled` for every handle.
-/
theorem signal_counts_raw_resumes (system : System State Event Output Failure Context) (handle : Nat)
    (event : CancellableContinuation.Event Nat Unit)
    (counted : ∀ other, system.rawResumes other = count (system.continuations other).settled) :
    ∀ other, (system.signal handle event).2.rawResumes other =
      count ((system.signal handle event).2.continuations other).settled := by
  intro other
  have law := CancellableContinuation.transition_resumes_raw_exactly_when_it_settles
    (system.continuations handle) event
  have some := rawResumption_isSome
    (CancellableContinuation.transition (system.continuations handle) event).1
  unfold System.signal
  split
  · rename_i none
    rw [none] at some
    rw [← some] at law
    by_cases same : other = handle
    · subst same
      simp only [updateAt_same]
      rw [counted]
      simp only [Option.isSome_none, count, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at law
      simp only [count]
      omega
    · simp [updateAt_other _ _ _ _ same, counted]
  · rename_i raw outcome found
    rw [found] at some
    rw [← some] at law
    by_cases same : other = handle
    · subst same
      simp only [updateAt_same]
      rw [counted]
      simp only [Option.isSome_some, count, ↓reduceIte] at law
      simp only [count]
      omega
    · simp [updateAt_other _ _ _ _ same, counted]

/--
We use this helper to show that `System.settle` leaves both `rawResumes` and `continuations` unchanged.
-/
theorem settle_keeps_raw_resumes (system : System State Event Output Failure Context) (task : Nat)
    (action : CancellableContinuation.Action Nat Unit) (phase : Phase Event Context) :
    (system.settle task action phase).rawResumes = system.rawResumes ∧
      (system.settle task action phase).continuations = system.continuations := by
  unfold System.settle
  split <;> simp [System.setTask]

/--
In every reachable state of any locked state machine, `rawResumes handle` equals `count (continuations handle).settled`.
-/
theorem raw_resumes_count_settled_continuations
    {component : Component State Event Output Failure Context}
    {permitted : System State Event Output Failure Context → Nat → Event → Prop}
    {system : System State Event Output Failure Context}
    (reachable : Reachable component permitted system) :
    ∀ handle, system.rawResumes handle = count (system.continuations handle).settled := by
  induction reachable with
  | initial => intro handle; rfl
  | step _ step counted =>
    cases step with
    | start => exact counted
    | transition => exact counted
    | create => exact counted
    | cancelTask => exact counted
    | wake => exact counted
    | wait system task handle cancellable context =>
      unfold System.afterWait
      rw [(settle_keeps_raw_resumes _ _ _ _).1, (settle_keeps_raw_resumes _ _ _ _).2]
      exact signal_counts_raw_resumes _ _ _ counted
    | resume system task handle context =>
      unfold System.afterResume
      rw [(settle_keeps_raw_resumes _ _ _ _).1, (settle_keeps_raw_resumes _ _ _ _).2]
      exact signal_counts_raw_resumes _ _ _ counted
    | cancel system task handle =>
      unfold System.afterCancel
      rw [(settle_keeps_raw_resumes _ _ _ _).1, (settle_keeps_raw_resumes _ _ _ _).2]
      exact signal_counts_raw_resumes _ _ _ counted

/--
In every reachable state of any locked state machine, the driver resumes the raw continuation of each handle at most once.

This guarantee requires no assumption on the component state machine or client protocol because `CancellableContinuation` enforces single resumption itself.
-/
theorem raw_continuation_resumed_at_most_once_per_handle
    {component : Component State Event Output Failure Context}
    {permitted : System State Event Output Failure Context → Nat → Event → Prop}
    {system : System State Event Output Failure Context}
    (reachable : Reachable component permitted system) (handle : Nat) :
    system.rawResumes handle ≤ 1 := by
  rw [raw_resumes_count_settled_continuations reachable]
  simp only [count]
  split <;> omega

end LockedStateMachine
