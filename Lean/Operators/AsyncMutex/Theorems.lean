import Operators.AsyncMutex.Model
import Primitives.LockedStateMachine.Theorems

/-!
# Async Mutex Theorems

In this file, we prove the concurrent safety, FIFO queue-order, cancellation-race, and no-trap laws for `AsyncMutex`.
The proofs instantiate `LockedStateMachine.Driver` with `AsyncMutex.component` and the client protocol `permitted`, where only the current holder can call `unlock`.
A single inductive `Invariant` tracks lock ownership, waiter queue integrity, continuation consistency, and absence of traps across every reachable state.

Main laws:
- Mutual exclusion (`mutual_exclusion`, `at_most_one_owner`): at most one task holds the mutex or owns an in-flight handoff at any time.
- Lock conservation (`locked_exactly_when_held_or_handoff_in_flight`, `unlocked_mutex_has_no_waiters`): `isLocked` is `true` if and only if one task owns the mutex, and an unlocked mutex has no waiters.
- FIFO queue order (`queue_identifiers_increase_from_oldest`, `unlock_resumes_oldest_waiter`, `waiter_joins_at_the_end`, `cancellation_removes_exactly_that_waiter`): waiters enter at the tail with strictly ordered identifiers and leave from the head on `unlock`.
- Race resolution (`grant_is_never_revoked`, `cancellation_is_never_overturned`, `refused_handoff_passes_on`): once a handoff commits, cancellation cannot overturn it. Once cancellation wins, the waiter fails and `unlock` passes ownership to the next waiter.
- No traps or continuation misuse (`no_task_traps`, `transition_never_traps`, `raw_continuation_resumed_at_most_once`): under `permitted`, no task ever traps or double-resumes a raw continuation.
-/

namespace AsyncMutex

open LockedStateMachine

/--
You use `MutexSystem` as shorthand for the concurrent driver `System` instantiated with `AsyncMutex`.
-/
abbrev MutexSystem := System (State Nat) (Event Nat) Bool (Failure Nat) (Context Nat)
/--
You use `MutexPhase` as shorthand for the driver `Phase` specialized to `AsyncMutex` events and contexts.
-/
abbrev MutexPhase := Phase (Event Nat) (Context Nat)
/--
You use `MutexTask` as shorthand for the driver `Task` specialized to `AsyncMutex`.
-/
abbrev MutexTask := Task (Event Nat) Bool (Failure Nat) (Context Nat)
/--
You use `MutexContinuation` as shorthand for `CancellableContinuation.State Nat Unit`, where `Nat` is the waiter task index.
-/
abbrev MutexContinuation := CancellableContinuation.State Nat Unit

/--
The driver uses `component` to wire `AsyncMutex.transition` and its feedback-event constructors into `LockedStateMachine`.
-/
def component : Component (State Nat) (Event Nat) Bool (Failure Nat) (Context Nat) where
  initial := {}
  transition := transition
  created := .created
  waited := .waited
  resumed := .resumed

/--
You use `holdsAfter` to read a task's completion history (newest first) and check whether the task currently holds the mutex.

A completed `lock` or `tryLock` that returned `true` grants ownership, a completed `unlock` ends ownership, and failed or `false` calls preserve prior ownership.
-/
def holdsAfter : List (Option (Event Nat) × Completion Bool (Failure Nat)) → Bool
  | [] => false
  | (some (.lock _), .returned true) :: _ => true
  | (some .tryLock, .returned true) :: _ => true
  | (some .unlock, _) :: _ => false
  | _ :: rest => holdsAfter rest

/--
You use `isReleasing` to check whether a task is currently in the `.resuming` or `.running (.resumed ...)` part of an `unlock` handoff.
-/
def isReleasing : MutexPhase → Bool
  | .resuming _ _ => true
  | .running (.resumed _ _ _) => true
  | _ => false

/--
You use `carriesHandoff` to check whether an unlocker currently carries an in-flight mutex handoff (before `resume` succeeds).
-/
def carriesHandoff : MutexPhase → Bool
  | .resuming _ _ => true
  | .running (.resumed _ false _) => true
  | _ => false

/--
You use `waiterHandle` to extract the continuation handle attached to a task during the waiter lifecycle (`.created`, `.entering`, `.suspended`, or `.waited`).
-/
def waiterHandle : MutexPhase → Option Nat
  | .running (.created handle _) => some handle
  | .entering handle _ _ => some handle
  | .suspended handle _ _ _ => some handle
  | .running (.waited handle _ _) => some handle
  | _ => none

/--
You use `queuedIdentifier` to extract the queue waiter identifier attached to a task once `enqueue` puts it in `.entering`, `.suspended`, or `.waited`.
-/
def queuedIdentifier : MutexPhase → Option Nat
  | .entering _ _ (.queued identifier) => some identifier
  | .suspended _ _ (.queued identifier) _ => some identifier
  | .running (.waited _ _ (.queued identifier)) => some identifier
  | _ => none

/--
You use `pendingWait` to check that a waiter phase and continuation state still have no `resume` arrival (`.idle`, `.waiting`, or canceled before resume).
-/
def pendingWait (task : Nat) : MutexPhase → MutexContinuation → Bool
  | .entering _ _ _, .idle => true
  | .entering _ _ _, .cancelled => true
  | .suspended _ _ _ none, .waiting raw => raw == task
  | .suspended _ _ _ (some .cancelled), .thrown => true
  | .running (.waited _ .cancelled _), .thrown => true
  | _, _ => false

/--
You use `grantedWait` to check that a waiter phase and continuation state agree on a committed handoff (`.resumed` or `.delivered`).
-/
def grantedWait : MutexPhase → MutexContinuation → Bool
  | .entering _ _ _, .resumed _ => true
  | .suspended _ _ _ (some .resumed), .delivered => true
  | .running (.waited _ .resumed _), .delivered => true
  | _, _ => false

/--
You use `refusedWait` to check that a waiter phase and continuation state agree on a canceled wait whose handoff was refused (`.refused` or `.finished`).
-/
def refusedWait : MutexPhase → MutexContinuation → Bool
  | .entering _ _ _, .refused => true
  | .suspended _ _ _ (some .cancelled), .finished => true
  | .running (.waited _ .cancelled _), .finished => true
  | _, _ => false

/--
You use `committed` to check whether a continuation state committed mutex delivery (`.resumed` or `.delivered`).
-/
def committed : MutexContinuation → Bool
  | .resumed _ | .delivered => true
  | _ => false

/--
You use `pendingContinuation` to check that no `.resume` event reached the continuation yet (`.idle`, `.cancelled`, `.waiting`, or `.thrown`).
-/
def pendingContinuation : MutexContinuation → Bool
  | .idle | .cancelled | .waiting _ | .thrown => true
  | _ => false

/--
You use `holds` to state that `task` holds the mutex: its last lock-relevant completion acquired the mutex and it is not in a release handoff.
-/
def holds (tasks : Nat → MutexTask) (task : Nat) : Prop :=
  holdsAfter (tasks task).completed = true ∧ isReleasing (tasks task).phase = false

/--
You use `receivesHandoff` to state that `task` is attached to a waiter handle whose continuation committed delivery.
-/
def receivesHandoff (continuations : Nat → MutexContinuation) (tasks : Nat → MutexTask) (task : Nat) : Prop :=
  ∃ handle, waiterHandle (tasks task).phase = some handle ∧ committed (continuations handle) = true

/--
You use `ownsMutex` to state that `task` owns the single mutex token: it either `holds` the mutex, `carriesHandoff`, or `receivesHandoff`.
-/
def ownsMutex (continuations : Nat → MutexContinuation) (tasks : Nat → MutexTask) (task : Nat) : Prop :=
  holds tasks task ∨ carriesHandoff (tasks task).phase = true ∨ receivesHandoff continuations tasks task

/--
You use `permitted` to define the client protocol for `AsyncMutex`: any task can call `lock` or `tryLock`, and only a task that `holds` the mutex can call `unlock`.
-/
def permitted (system : MutexSystem) (task : Nat) : Event Nat → Prop
  | .lock _ => True
  | .tryLock => True
  | .unlock => holds system.tasks task
  | _ => False

/--
You use `runningValid` to state that a `.running event` phase matches the task's `call`, ownership status, and expected `Context`.
-/
def runningValid (task : MutexTask) : Event Nat → Prop
  | .lock cancellable => task.call = some (.lock cancellable)
  | .tryLock => task.call = some .tryLock
  | .unlock => task.call = some .unlock ∧ holdsAfter task.completed = true
  | .created _ context => ∃ cancellable, context = .acquiring cancellable ∧ task.call = some (.lock cancellable)
  | .waited _ _ context => ∃ identifier, context = .queued identifier
  | .resumed _ _ context => context = .releasing ∧ task.call = some .unlock

/--
You use `queuedHandle` to state that `handle` currently appears in some waiter entry of `state.waiters`.
-/
def queuedHandle (state : State Nat) (handle : Nat) : Prop :=
  ∃ waiter ∈ state.waiters, waiter.handle = handle

/--
You use `waitConsistent` to state that a queued waiter's phase and continuation fall into one of the three valid classes: `pendingWait`, `grantedWait`, or `refusedWait`.
-/
def waitConsistent (task : Nat) (phase : MutexPhase) (continuation : MutexContinuation) : Bool :=
  pendingWait task phase continuation || grantedWait phase continuation || refusedWait phase continuation

/--
We maintain `Invariant` across every driver step to prove mutual exclusion, queue integrity, continuation safety, and absence of traps.
-/
structure Invariant (state : State Nat) (continuations : Nat → MutexContinuation) (nextHandle : Nat)
    (creators : Nat → Nat) (tasks : Nat → MutexTask) : Prop where
  /-- No task is in a `.trapped` phase. -/
  noTrap : ∀ task message, (tasks task).phase ≠ .trapped message
  /-- Every `.creating` task carries `.acquiring cancellable` for an active `.lock cancellable` call. -/
  creatingValid : ∀ task context, (tasks task).phase = .creating context →
    ∃ cancellable, context = .acquiring cancellable ∧ (tasks task).call = some (.lock cancellable)
  /-- Every `.running event` task satisfies `runningValid`. -/
  runningEventValid : ∀ task event, (tasks task).phase = .running event → runningValid (tasks task) event
  /-- Every `.resuming` task is an `.unlock` handoff for a popped, allocated, unresumed handle whose waiter is still attached unless already `.thrown`. -/
  resumingValid : ∀ task handle context, (tasks task).phase = .resuming handle context →
    context = .releasing ∧ (tasks task).call = some .unlock ∧ ¬queuedHandle state handle ∧
      handle < nextHandle ∧ pendingContinuation (continuations handle) = true ∧
      (continuations handle = .thrown ∨
        (waiterHandle (tasks (creators handle)).phase = some handle ∧
          (queuedIdentifier (tasks (creators handle)).phase).isSome = true))
  /-- Every task attached to a waiter handle owns an allocated handle (`< nextHandle`) that it created itself. -/
  waiterValid : ∀ task handle, waiterHandle (tasks task).phase = some handle →
    handle < nextHandle ∧ creators handle = task
  /-- Every `.entering` or `.suspended` task carries a `.queued identifier` context. -/
  waitingQueued : ∀ task handle cancellable context outcome,
    ((tasks task).phase = .entering handle cancellable context ∨
      (tasks task).phase = .suspended handle cancellable context outcome) →
    ∃ identifier, context = .queued identifier
  /-- Every freshly allocated handle in `.running (.created ...)` starts `.idle` and is not in `state.waiters`. -/
  createdValid : ∀ task handle context, (tasks task).phase = .running (.created handle context) →
    continuations handle = .idle ∧ ¬queuedHandle state handle
  /-- Every queued waiter task has a fresh identifier, a `.lock` call, a `waitConsistent` continuation, one handle per identifier, and `pendingWait` while queued. -/
  queuedValid : ∀ task handle identifier, waiterHandle (tasks task).phase = some handle →
    queuedIdentifier (tasks task).phase = some identifier →
    identifier < state.nextIdentifier ∧ (∃ cancellable, (tasks task).call = some (.lock cancellable)) ∧
      waitConsistent task (tasks task).phase (continuations handle) = true ∧
      (∀ waiter ∈ state.waiters, waiter.identifier = identifier → waiter.handle = handle) ∧
      (queuedHandle state handle →
        ⟨identifier, handle⟩ ∈ state.waiters ∧ pendingWait task (tasks task).phase (continuations handle) = true)
  /-- Every entry in `state.waiters` points to a creator task still attached to that exact handle and identifier. -/
  queueEntries : ∀ waiter ∈ state.waiters,
    waiterHandle (tasks (creators waiter.handle)).phase = some waiter.handle ∧
      queuedIdentifier (tasks (creators waiter.handle)).phase = some waiter.identifier
  /-- Every waiter identifier in `state.waiters` is strictly less than `state.nextIdentifier`. -/
  queueFresh : ∀ waiter ∈ state.waiters, waiter.identifier < state.nextIdentifier
  /-- Waiter identifiers in `state.waiters` strictly ascend from oldest (head) to newest (tail). -/
  queueSorted : state.waiters.Pairwise (fun first second => first.identifier < second.identifier)
  /-- Every unallocated handle at or above `nextHandle` remains in `.idle`. -/
  freshContinuations : ∀ handle, nextHandle ≤ handle → continuations handle = .idle
  /-- When the mutex is unlocked (`isLocked = false`), the waiter queue `state.waiters` is empty so no waiter is stranded. -/
  noStrandedWaiter : state.isLocked = false → state.waiters = []
  /-- At most one task satisfies `ownsMutex` at any time. -/
  ownerUnique : ∀ first second, ownsMutex continuations tasks first →
    ownsMutex continuations tasks second → first = second
  /-- The lock flag `isLocked` is `true` if and only if some task satisfies `ownsMutex`. -/
  lockedIffOwned : state.isLocked = true ↔ ∃ task, ownsMutex continuations tasks task

/--
You use `SystemInvariant` to unpack `Invariant` for a whole `MutexSystem`.
-/
def SystemInvariant (system : MutexSystem) : Prop :=
  Invariant system.component system.continuations system.nextHandle system.creators system.tasks

/--
You use `Reachable` as shorthand for `LockedStateMachine.Reachable component permitted`.
-/
abbrev Reachable (system : MutexSystem) : Prop :=
  LockedStateMachine.Reachable component permitted system

/--
We use this base-case lemma to prove that `System.initial component` satisfies `SystemInvariant`.
-/
theorem invariant_initial : SystemInvariant (System.initial component) := by
  constructor <;>
    simp [System.initial, component, waiterHandle, queuedIdentifier, ownsMutex, holds, holdsAfter,
      carriesHandoff, receivesHandoff, runningValid, queuedHandle]

/--
We use this helper to unfold `updateAt` into its `if`-expression during invariant proofs.
-/
theorem updateAt_apply {Value : Type} (function : Nat → Value) (index other : Nat) (value : Value) :
    updateAt function index value other = if other = index then value else function other := rfl

/--
We use this helper to transfer `ownsMutex` when two task maps agree on a task's completion history and ownership projections.
-/
theorem ownsMutex_of_same_view (continuations : Nat → MutexContinuation) (tasks : Nat → MutexTask)
    (updated : Nat → MutexTask) (task : Nat)
    (sameCompleted : (updated task).completed = (tasks task).completed)
    (sameReleasing : isReleasing (updated task).phase = isReleasing (tasks task).phase)
    (sameHandoff : carriesHandoff (updated task).phase = carriesHandoff (tasks task).phase)
    (sameWaiter : waiterHandle (updated task).phase = waiterHandle (tasks task).phase) :
    ownsMutex continuations updated task ↔ ownsMutex continuations tasks task := by
  simp only [ownsMutex, holds, receivesHandoff, sameCompleted, sameReleasing, sameHandoff, sameWaiter]

/--
We use this helper to carry `ownerUnique` and `lockedIffOwned` across any task update that keeps `ownsMutex` unchanged for every task.
-/
theorem invariant_of_same_owners {state : State Nat} {continuations : Nat → MutexContinuation}
    {tasks updated : Nat → MutexTask}
    (same : ∀ task, ownsMutex continuations updated task ↔ ownsMutex continuations tasks task)
    (ownerUnique : ∀ first second, ownsMutex continuations tasks first →
      ownsMutex continuations tasks second → first = second)
    (lockedIffOwned : state.isLocked = true ↔ ∃ task, ownsMutex continuations tasks task) :
    (∀ first second, ownsMutex continuations updated first →
      ownsMutex continuations updated second → first = second) ∧
    (state.isLocked = true ↔ ∃ task, ownsMutex continuations updated task) := by
  simp only [same]
  exact ⟨ownerUnique, lockedIffOwned⟩

/--
We use this congruence lemma to preserve `Invariant` when an update changes only task fields outside `phase`, `call`, and `completed` (such as `cancelled` or `cancelSent`).
-/
theorem invariant_congr_tasks {state : State Nat} {continuations : Nat → MutexContinuation}
    {nextHandle : Nat} {creators : Nat → Nat} {tasks updated : Nat → MutexTask}
    (samePhase : ∀ task, (updated task).phase = (tasks task).phase)
    (sameCall : ∀ task, (updated task).call = (tasks task).call)
    (sameCompleted : ∀ task, (updated task).completed = (tasks task).completed)
    (invariant : Invariant state continuations nextHandle creators tasks) :
    Invariant state continuations nextHandle creators updated := by
  have owners : ∀ task, ownsMutex continuations updated task ↔ ownsMutex continuations tasks task := by
    intro task
    apply ownsMutex_of_same_view <;> simp [samePhase, sameCompleted]
  have valid : ∀ task event, runningValid (updated task) event ↔ runningValid (tasks task) event := by
    intro task event
    cases event <;> simp [runningValid, sameCall, sameCompleted]
  obtain ⟨noTrap, creatingValid, runningEventValid, resumingValid, waiterValid, waitingQueued, createdValid,
    queuedValid, queueEntries, queueFresh, queueSorted, freshContinuations, noStrandedWaiter, ownerUnique,
    lockedIffOwned⟩ := invariant
  obtain ⟨updatedOwnerUnique, updatedLockedIffOwned⟩ := invariant_of_same_owners owners ownerUnique lockedIffOwned
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, queueFresh, queueSorted, freshContinuations, noStrandedWaiter,
    updatedOwnerUnique, updatedLockedIffOwned⟩ <;> simp only [samePhase, sameCall, valid]
  · exact noTrap
  · exact creatingValid
  · exact runningEventValid
  · exact resumingValid
  · exact waiterValid
  · exact waitingQueued
  · exact createdValid
  · exact queuedValid
  · exact queueEntries

/--
We use this preservation lemma to prove that `Step.start` keeps `SystemInvariant` under `permitted`.
-/
theorem invariant_start (system : MutexSystem) (task : Nat) (event : Event Nat)
    (invariant : SystemInvariant system) (idle : (system.tasks task).phase = .idle)
    (allowed : permitted system task event) :
    SystemInvariant (system.setTask task { system.tasks task with call := some event, phase := .running event }) := by
  obtain ⟨noTrap, creatingValid, runningEventValid, resumingValid, waiterValid, waitingQueued, createdValid,
    queuedValid, queueEntries, queueFresh, queueSorted, freshContinuations, noStrandedWaiter, ownerUnique,
    lockedIffOwned⟩ := invariant
  have publicCall : waiterHandle (.running event : MutexPhase) = none ∧
      queuedIdentifier (.running event : MutexPhase) = none ∧
      isReleasing (.running event : MutexPhase) = false ∧ carriesHandoff (.running event : MutexPhase) = false := by
    cases event <;> (try simp only [permitted] at allowed) <;>
      simp [waiterHandle, queuedIdentifier, isReleasing, carriesHandoff]
  have notWaiter : ∀ handle, waiterHandle (system.tasks task).phase ≠ some handle := by
    simp [idle, waiterHandle]
  unfold SystemInvariant System.setTask
  simp only
  have owners : ∀ other, ownsMutex system.continuations
      (updateAt system.tasks task { system.tasks task with call := some event, phase := .running event })
      other ↔ ownsMutex system.continuations system.tasks other := by
    intro other
    by_cases same : other = task
    · subst same
      apply ownsMutex_of_same_view <;> simp only [updateAt_same, idle, publicCall] <;> rfl
    · apply ownsMutex_of_same_view <;> simp [same]
  obtain ⟨updatedOwnerUnique, updatedLockedIffOwned⟩ := invariant_of_same_owners owners ownerUnique lockedIffOwned
  constructor
  · intro other message
    by_cases same : other = task
    · subst same; simp
    · simp [same, noTrap]
  · intro other context creating
    by_cases same : other = task
    · subst same; simp at creating
    · simp only [updateAt_apply, same, ↓reduceIte] at creating ⊢; exact creatingValid other context creating
  · intro other otherEvent running
    by_cases same : other = task
    · subst same
      simp only [updateAt_same, Phase.running.injEq] at running ⊢
      subst running
      cases event <;> simp only [permitted, holds] at allowed <;> simp [runningValid, allowed]
    · simp only [updateAt_apply, same, ↓reduceIte] at running ⊢
      exact runningEventValid other otherEvent running
  · intro other handle context resuming
    by_cases same : other = task
    · subst same; simp at resuming
    · simp only [updateAt_apply, same, ↓reduceIte] at resuming ⊢
      obtain ⟨one, two, three, four, five, six⟩ := resumingValid other handle context resuming
      refine ⟨one, two, three, four, five, ?_⟩
      rcases six with thrown | ⟨attached, identified⟩
      · exact Or.inl thrown
      · have different : system.creators handle ≠ task := by
          intro equal; rw [equal] at attached; exact notWaiter _ attached
        simp only [different, ↓reduceIte]
        exact Or.inr ⟨attached, identified⟩
  · intro other handle attached
    by_cases same : other = task
    · subst same; simp [publicCall] at attached
    · simp only [updateAt_apply, same, ↓reduceIte] at attached; exact waiterValid other handle attached
  · intro other handle cancellable context outcome waiting
    by_cases same : other = task
    · subst same; simp at waiting
    · simp only [updateAt_apply, same, ↓reduceIte] at waiting
      exact waitingQueued other handle cancellable context outcome waiting
  · intro other handle context created
    by_cases same : other = task
    · subst same; simp only [updateAt_same] at created; simp [created, waiterHandle] at publicCall
    · simp only [updateAt_apply, same, ↓reduceIte] at created; exact createdValid other handle context created
  · intro other handle identifier attached identified
    by_cases same : other = task
    · subst same; simp [publicCall] at attached
    · simp only [updateAt_apply, same, ↓reduceIte] at attached identified ⊢
      exact queuedValid other handle identifier attached identified
  · intro waiter member
    obtain ⟨attached, identified⟩ := queueEntries waiter member
    have different : system.creators waiter.handle ≠ task := by
      intro equal; rw [equal] at attached; exact notWaiter _ attached
    simp only [updateAt_apply, different, ↓reduceIte]
    exact ⟨attached, identified⟩
  · exact queueFresh
  · exact queueSorted
  · exact freshContinuations
  · exact noStrandedWaiter
  · exact updatedOwnerUnique
  · exact updatedLockedIffOwned

/--
We use this preservation lemma to prove that `Step.cancelTask` keeps `SystemInvariant` because it changes only `cancelled`.
-/
theorem invariant_cancel_task (system : MutexSystem) (task : Nat) (invariant : SystemInvariant system) :
    SystemInvariant (system.setTask task { system.tasks task with cancelled := true }) := by
  apply invariant_congr_tasks _ _ _ invariant <;> intro other <;> by_cases same : other = task <;>
    simp [System.setTask, same]

/--
We use this preservation lemma to prove that `Step.wake` keeps `SystemInvariant` when a `.suspended` waiter moves to `.running (.waited ...)`.
-/
theorem invariant_wake (system : MutexSystem) (task handle : Nat) (cancellable : Bool)
    (context : Context Nat) (outcome : WaitOutcome) (invariant : SystemInvariant system)
    (woken : (system.tasks task).phase = .suspended handle cancellable context (some outcome)) :
    SystemInvariant (system.setTask task
      { system.tasks task with phase := .running (component.waited handle outcome context) }) := by
  obtain ⟨noTrap, creatingValid, runningEventValid, resumingValid, waiterValid, waitingQueued, createdValid,
    queuedValid, queueEntries, queueFresh, queueSorted, freshContinuations, noStrandedWaiter, ownerUnique,
    lockedIffOwned⟩ := invariant
  obtain ⟨identifier, queued⟩ := waitingQueued task handle cancellable context (some outcome) (Or.inr woken)
  subst queued
  have sameWaiter : waiterHandle (.running (.waited handle outcome (.queued identifier)) : MutexPhase) =
      waiterHandle (system.tasks task).phase := by simp [woken, waiterHandle]
  have sameIdentifier : queuedIdentifier (.running (.waited handle outcome (.queued identifier)) : MutexPhase) =
      queuedIdentifier (system.tasks task).phase := by simp [woken, queuedIdentifier]
  have sameClass : ∀ continuation,
      pendingWait task (.running (.waited handle outcome (.queued identifier))) continuation =
        pendingWait task (system.tasks task).phase continuation ∧
      grantedWait (.running (.waited handle outcome (.queued identifier))) continuation =
        grantedWait (system.tasks task).phase continuation ∧
      refusedWait (.running (.waited handle outcome (.queued identifier))) continuation =
        refusedWait (system.tasks task).phase continuation := by
    intro continuation
    rw [woken]
    cases outcome <;> cases continuation <;> simp [pendingWait, grantedWait, refusedWait]
  unfold SystemInvariant System.setTask
  simp only [component]
  have owners : ∀ other, ownsMutex system.continuations
      (updateAt system.tasks task
        { system.tasks task with phase := .running (.waited handle outcome (.queued identifier)) })
      other ↔ ownsMutex system.continuations system.tasks other := by
    intro other
    by_cases same : other = task
    · subst same
      apply ownsMutex_of_same_view <;> simp only [updateAt_same, woken, sameWaiter] <;> rfl
    · apply ownsMutex_of_same_view <;> simp [same]
  obtain ⟨updatedOwnerUnique, updatedLockedIffOwned⟩ := invariant_of_same_owners owners ownerUnique lockedIffOwned
  have view : ∀ other, waiterHandle (updateAt system.tasks task
        { system.tasks task with phase := .running (.waited handle outcome (.queued identifier)) } other).phase =
        waiterHandle (system.tasks other).phase ∧
      queuedIdentifier (updateAt system.tasks task
        { system.tasks task with phase := .running (.waited handle outcome (.queued identifier)) } other).phase =
        queuedIdentifier (system.tasks other).phase := by
    intro other
    by_cases same : other = task
    · subst same; simp [sameWaiter, sameIdentifier]
    · simp [same]
  constructor
  · intro other message
    by_cases same : other = task
    · subst same; simp
    · simp [same, noTrap]
  · intro other context creating
    by_cases same : other = task
    · subst same; simp at creating
    · simp only [updateAt_apply, same, ↓reduceIte] at creating ⊢; exact creatingValid other context creating
  · intro other otherEvent running
    by_cases same : other = task
    · subst same
      simp only [updateAt_same, Phase.running.injEq] at running ⊢
      subst running
      simp [runningValid]
    · simp only [updateAt_apply, same, ↓reduceIte] at running ⊢
      exact runningEventValid other otherEvent running
  · intro other otherHandle otherContext resuming
    by_cases same : other = task
    · subst same; simp at resuming
    · simp only [updateAt_apply, same, ↓reduceIte] at resuming
      simp only [(view _).1, (view _).2]
      simp only [updateAt_apply, same, ↓reduceIte]
      exact resumingValid other otherHandle otherContext resuming
  · intro other otherHandle attached
    rw [(view other).1] at attached
    exact waiterValid other otherHandle attached
  · intro other otherHandle otherCancellable otherContext otherOutcome waiting
    by_cases same : other = task
    · subst same; simp at waiting
    · simp only [updateAt_apply, same, ↓reduceIte] at waiting
      exact waitingQueued other otherHandle otherCancellable otherContext otherOutcome waiting
  · intro other otherHandle otherContext created
    by_cases same : other = task
    · subst same; simp at created
    · simp only [updateAt_apply, same, ↓reduceIte] at created
      exact createdValid other otherHandle otherContext created
  · intro other otherHandle otherIdentifier attached identified
    by_cases same : other = task
    · subst same
      simp only [updateAt_same] at attached identified ⊢
      rw [sameWaiter] at attached
      rw [sameIdentifier] at identified
      obtain ⟨one, two, three, four, five⟩ := queuedValid other otherHandle otherIdentifier attached identified
      simp only [waitConsistent, (sameClass _).1, (sameClass _).2.1, (sameClass _).2.2] at three ⊢
      exact ⟨one, two, three, four, five⟩
    · simp only [updateAt_apply, same, ↓reduceIte] at attached identified ⊢
      exact queuedValid other otherHandle otherIdentifier attached identified
  · intro waiter member
    simp only [(view _).1, (view _).2]
    exact queueEntries waiter member
  · exact queueFresh
  · exact queueSorted
  · exact freshContinuations
  · exact noStrandedWaiter
  · exact updatedOwnerUnique
  · exact updatedLockedIffOwned

/--
We use this helper to show that a phase with no `waiterHandle` also has no `queuedIdentifier`.
-/
theorem queuedIdentifier_none_of_waiterHandle_none (phase : MutexPhase)
    (detached : waiterHandle phase = none) : queuedIdentifier phase = none := by
  rcases phase with _ | event | _ | _ | _ | _ | _
  all_goals try rfl
  all_goals try simp [waiterHandle] at detached
  cases event <;> simp_all [queuedIdentifier]

/--
We use this helper to extract `waiterHandle phase = some handle` from either an `.entering` or a `.suspended` phase.
-/
theorem waiterHandle_of_waiting (phase : MutexPhase) (handle : Nat) (cancellable : Bool)
    (context : Context Nat) (outcome : Option WaitOutcome)
    (waiting : phase = .entering handle cancellable context ∨ phase = .suspended handle cancellable context outcome) :
    waiterHandle phase = some handle := by
  rcases waiting with waiting | waiting <;> simp [waiting, waiterHandle]

/--
We use this preservation lemma for single-task transitions that leave the component state, waiter attachment, and ownership set unchanged.
-/
theorem invariant_neutral_update {state : State Nat} {continuations : Nat → MutexContinuation}
    {nextHandle : Nat} {creators : Nat → Nat} {tasks : Nat → MutexTask} (task : Nat) (value : MutexTask)
    (invariant : Invariant state continuations nextHandle creators tasks)
    (oldDetached : waiterHandle (tasks task).phase = none)
    (newDetached : waiterHandle value.phase = none)
    (newNotResuming : ∀ handle context, value.phase ≠ .resuming handle context)
    (newNotTrapped : ∀ message, value.phase ≠ .trapped message)
    (newCreating : ∀ context, value.phase = .creating context →
      ∃ cancellable, context = .acquiring cancellable ∧ value.call = some (.lock cancellable))
    (newRunning : ∀ event, value.phase = .running event → runningValid value event)
    (sameOwner : ownsMutex continuations (updateAt tasks task value) task ↔
      ownsMutex continuations tasks task) :
    Invariant state continuations nextHandle creators (updateAt tasks task value) := by
  obtain ⟨noTrap, creatingValid, runningEventValid, resumingValid, waiterValid, waitingQueued, createdValid,
    queuedValid, queueEntries, queueFresh, queueSorted, freshContinuations, noStrandedWaiter, ownerUnique,
    lockedIffOwned⟩ := invariant
  have owners : ∀ other, ownsMutex continuations (updateAt tasks task value) other ↔
      ownsMutex continuations tasks other := by
    intro other
    by_cases same : other = task
    · subst same; exact sameOwner
    · apply ownsMutex_of_same_view <;> simp [same]
  obtain ⟨updatedOwnerUnique, updatedLockedIffOwned⟩ := invariant_of_same_owners owners ownerUnique lockedIffOwned
  have notCreator : ∀ handle, waiterHandle (tasks (creators handle)).phase = some handle →
      creators handle ≠ task := by
    intro handle attached equal; rw [equal, oldDetached] at attached; cases attached
  constructor
  · intro other message
    by_cases same : other = task
    · subst same; simpa using newNotTrapped message
    · simp [same, noTrap]
  · intro other context creating
    by_cases same : other = task
    · subst same; simp only [updateAt_same] at creating ⊢; exact newCreating context creating
    · simp only [updateAt_apply, same, ↓reduceIte] at creating ⊢; exact creatingValid other context creating
  · intro other event running
    by_cases same : other = task
    · subst same; simp only [updateAt_same] at running ⊢; exact newRunning event running
    · simp only [updateAt_apply, same, ↓reduceIte] at running ⊢; exact runningEventValid other event running
  · intro other handle context resuming
    by_cases same : other = task
    · subst same; simp only [updateAt_same] at resuming; exact absurd resuming (newNotResuming handle context)
    · simp only [updateAt_apply, same, ↓reduceIte] at resuming ⊢
      obtain ⟨one, two, three, four, five, six⟩ := resumingValid other handle context resuming
      refine ⟨one, two, three, four, five, ?_⟩
      rcases six with thrown | ⟨attached, identified⟩
      · exact Or.inl thrown
      · simp only [notCreator handle attached, ↓reduceIte]
        exact Or.inr ⟨attached, identified⟩
  · intro other handle attached
    by_cases same : other = task
    · subst same; simp only [updateAt_same, newDetached] at attached; cases attached
    · simp only [updateAt_apply, same, ↓reduceIte] at attached; exact waiterValid other handle attached
  · intro other handle cancellable context outcome waiting
    by_cases same : other = task
    · subst same
      simp only [updateAt_same] at waiting
      have := waiterHandle_of_waiting _ _ _ _ _ waiting
      rw [newDetached] at this; cases this
    · simp only [updateAt_apply, same, ↓reduceIte] at waiting
      exact waitingQueued other handle cancellable context outcome waiting
  · intro other handle context created
    by_cases same : other = task
    · subst same
      simp only [updateAt_same] at created
      simp [created, waiterHandle] at newDetached
    · simp only [updateAt_apply, same, ↓reduceIte] at created; exact createdValid other handle context created
  · intro other handle identifier attached identified
    by_cases same : other = task
    · subst same; simp only [updateAt_same, newDetached] at attached; cases attached
    · simp only [updateAt_apply, same, ↓reduceIte] at attached identified ⊢
      exact queuedValid other handle identifier attached identified
  · intro waiter member
    obtain ⟨attached, identified⟩ := queueEntries waiter member
    simp only [updateAt_apply, notCreator _ attached, ↓reduceIte]
    exact ⟨attached, identified⟩
  · exact queueFresh
  · exact queueSorted
  · exact freshContinuations
  · exact noStrandedWaiter
  · exact updatedOwnerUnique
  · exact updatedLockedIffOwned

/--
We use this helper to deduce from `Invariant` that no task owns the mutex when `state.isLocked` is `false`.
-/
theorem no_owner_when_unlocked {state : State Nat} {continuations : Nat → MutexContinuation}
    {nextHandle : Nat} {creators : Nat → Nat} {tasks : Nat → MutexTask}
    (invariant : Invariant state continuations nextHandle creators tasks) (unlocked : state.isLocked = false)
    (task : Nat) : ¬ownsMutex continuations tasks task := by
  intro owns
  have := invariant.lockedIffOwned.2 ⟨task, owns⟩
  rw [unlocked] at this; cases this

/--
We use this helper to show that no task can be in `.resuming` while `state.isLocked` is `false`.
-/
theorem not_resuming_when_unlocked {state : State Nat} {continuations : Nat → MutexContinuation}
    {nextHandle : Nat} {creators : Nat → Nat} {tasks : Nat → MutexTask}
    (invariant : Invariant state continuations nextHandle creators tasks) (unlocked : state.isLocked = false)
    (task handle : Nat) (context : Context Nat) : (tasks task).phase ≠ .resuming handle context := by
  intro resuming
  apply no_owner_when_unlocked invariant unlocked task
  exact Or.inr (Or.inl (by simp [resuming, carriesHandoff]))

/--
We use this preservation lemma when a task acquires an unlocked mutex directly (via `lock`, `tryLock`, or `created`) and becomes the unique owner.
-/
theorem invariant_acquire {state : State Nat} {continuations : Nat → MutexContinuation}
    {nextHandle : Nat} {creators : Nat → Nat} {tasks : Nat → MutexTask} (task : Nat) (value : MutexTask)
    (invariant : Invariant state continuations nextHandle creators tasks)
    (unlocked : state.isLocked = false)
    (newIdle : value.phase = .idle) (newHolds : holdsAfter value.completed = true)
    (oldPhase : waiterHandle (tasks task).phase = none ∨
      ∃ handle context, (tasks task).phase = .running (.created handle context)) :
    Invariant { state with isLocked := true } continuations nextHandle creators (updateAt tasks task value) := by
  have empty := invariant.noStrandedWaiter unlocked
  have noOwner := no_owner_when_unlocked invariant unlocked
  have noResuming := not_resuming_when_unlocked invariant unlocked
  obtain ⟨noTrap, creatingValid, runningEventValid, resumingValid, waiterValid, waitingQueued, createdValid,
    queuedValid, queueEntries, queueFresh, queueSorted, freshContinuations, noStrandedWaiter, ownerUnique,
    lockedIffOwned⟩ := invariant
  have newOwner : ownsMutex continuations (updateAt tasks task value) task :=
    Or.inl ⟨by simp [newHolds], by simp [newIdle, isReleasing]⟩
  have others : ∀ other, other ≠ task → ¬ownsMutex continuations (updateAt tasks task value) other := by
    intro other different owns
    apply noOwner other
    have same : updateAt tasks task value other = tasks other := by simp [different]
    simpa only [ownsMutex, holds, receivesHandoff, same] using owns
  constructor
  · intro other message
    by_cases same : other = task
    · subst same; simp [newIdle]
    · simp [same, noTrap]
  · intro other context creating
    by_cases same : other = task
    · subst same; simp [newIdle] at creating
    · simp only [updateAt_apply, same, ↓reduceIte] at creating ⊢; exact creatingValid other context creating
  · intro other event running
    by_cases same : other = task
    · subst same; simp [newIdle] at running
    · simp only [updateAt_apply, same, ↓reduceIte] at running ⊢; exact runningEventValid other event running
  · intro other handle context resuming
    by_cases same : other = task
    · subst same; simp [newIdle] at resuming
    · simp only [updateAt_apply, same, ↓reduceIte] at resuming
      exact absurd resuming (noResuming other handle context)
  · intro other handle attached
    by_cases same : other = task
    · subst same; simp [newIdle, waiterHandle] at attached
    · simp only [updateAt_apply, same, ↓reduceIte] at attached; exact waiterValid other handle attached
  · intro other handle cancellable context outcome waiting
    by_cases same : other = task
    · subst same; simp [newIdle] at waiting
    · simp only [updateAt_apply, same, ↓reduceIte] at waiting
      exact waitingQueued other handle cancellable context outcome waiting
  · intro other handle context created
    by_cases same : other = task
    · subst same; simp [newIdle] at created
    · simp only [updateAt_apply, same, ↓reduceIte] at created
      simpa [queuedHandle, empty] using createdValid other handle context created
  · intro other handle identifier attached identified
    by_cases same : other = task
    · subst same; simp [newIdle, waiterHandle] at attached
    · simp only [updateAt_apply, same, ↓reduceIte] at attached identified ⊢
      simpa [queuedHandle, empty] using queuedValid other handle identifier attached identified
  · simp [empty]
  · simp [empty]
  · simp [empty]
  · exact freshContinuations
  · simp
  · intro first second firstOwns secondOwns
    by_cases firstSame : first = task
    · by_cases secondSame : second = task
      · rw [firstSame, secondSame]
      · exact absurd secondOwns (others second secondSame)
    · exact absurd firstOwns (others first firstSame)
  · simp only [true_iff]; exact ⟨task, newOwner⟩

/--
We use this helper to confirm that every waiter handle in `state.waiters` is strictly less than `nextHandle`.
-/
theorem queue_handle_below_next {state : State Nat} {continuations : Nat → MutexContinuation}
    {nextHandle : Nat} {creators : Nat → Nat} {tasks : Nat → MutexTask}
    (invariant : Invariant state continuations nextHandle creators tasks) :
    ∀ waiter ∈ state.waiters, waiter.handle < nextHandle := by
  intro waiter member
  exact (invariant.waiterValid _ _ (invariant.queueEntries waiter member).1).1

/--
We use this preservation lemma to prove that `Step.create` keeps `SystemInvariant` when a `.creating` task allocates a fresh handle.
-/
theorem invariant_create (system : MutexSystem) (task : Nat) (context : Context Nat)
    (invariant : SystemInvariant system) (creating : (system.tasks task).phase = .creating context) :
    SystemInvariant ({ system with
        nextHandle := system.nextHandle + 1
        creators := updateAt system.creators system.nextHandle task }.setTask task
      { system.tasks task with phase := .running (component.created system.nextHandle context) }) := by
  have belowNext := queue_handle_below_next invariant
  obtain ⟨noTrap, creatingValid, runningEventValid, resumingValid, waiterValid, waitingQueued, createdValid,
    queuedValid, queueEntries, queueFresh, queueSorted, freshContinuations, noStrandedWaiter, ownerUnique,
    lockedIffOwned⟩ := invariant
  obtain ⟨cancellable, acquiring, call⟩ := creatingValid task context creating
  subst acquiring
  unfold SystemInvariant System.setTask
  simp only [component]
  have fresh := freshContinuations system.nextHandle (Nat.le_refl _)
  have notCreator : ∀ handle, waiterHandle (system.tasks (system.creators handle)).phase = some handle →
      system.creators handle ≠ task := by
    intro handle attached equal; rw [equal, creating] at attached; cases attached
  have oldCreator : ∀ handle, handle < system.nextHandle →
      updateAt system.creators system.nextHandle task handle = system.creators handle := by
    intro handle below; simp [Nat.ne_of_lt below]
  have owners : ∀ other, ownsMutex system.continuations
      (updateAt system.tasks task
        { system.tasks task with phase := .running (.created system.nextHandle (.acquiring cancellable)) })
      other ↔ ownsMutex system.continuations system.tasks other := by
    intro other
    by_cases same : other = task
    · subst same
      simp only [ownsMutex, holds, receivesHandoff, updateAt_same, creating, isReleasing, carriesHandoff,
        waiterHandle, Option.some.injEq, exists_eq_left', fresh, committed]
      simp
    · apply ownsMutex_of_same_view <;> simp [same]
  obtain ⟨updatedOwnerUnique, updatedLockedIffOwned⟩ := invariant_of_same_owners owners ownerUnique lockedIffOwned
  constructor
  · intro other message
    by_cases same : other = task
    · subst same; simp
    · simp [same, noTrap]
  · intro other otherContext otherCreating
    by_cases same : other = task
    · subst same; simp at otherCreating
    · simp only [updateAt_apply, same, ↓reduceIte] at otherCreating ⊢
      exact creatingValid other otherContext otherCreating
  · intro other event running
    by_cases same : other = task
    · subst same
      simp only [updateAt_same, Phase.running.injEq] at running ⊢
      subst running
      exact ⟨cancellable, rfl, call⟩
    · simp only [updateAt_apply, same, ↓reduceIte] at running ⊢; exact runningEventValid other event running
  · intro other handle otherContext resuming
    by_cases same : other = task
    · subst same; simp at resuming
    · simp only [updateAt_apply, same, ↓reduceIte] at resuming
      obtain ⟨one, two, three, four, five, six⟩ := resumingValid other handle otherContext resuming
      simp only [updateAt_apply, same, ↓reduceIte, Nat.ne_of_lt four]
      refine ⟨one, two, three, Nat.lt_succ_of_lt four, five, ?_⟩
      rcases six with thrown | ⟨attached, identified⟩
      · exact Or.inl thrown
      · simp only [notCreator handle attached, ↓reduceIte]
        exact Or.inr ⟨attached, identified⟩
  · intro other handle attached
    by_cases same : other = task
    · subst same
      simp [waiterHandle] at attached
      subst attached
      simp
    · simp only [updateAt_apply, same, ↓reduceIte] at attached
      obtain ⟨below, creator⟩ := waiterValid other handle attached
      exact ⟨Nat.lt_succ_of_lt below, by simp [Nat.ne_of_lt below, creator]⟩
  · intro other handle otherCancellable otherContext outcome waiting
    by_cases same : other = task
    · subst same; simp at waiting
    · simp only [updateAt_apply, same, ↓reduceIte] at waiting
      exact waitingQueued other handle otherCancellable otherContext outcome waiting
  · intro other handle otherContext created
    by_cases same : other = task
    · subst same
      simp only [updateAt_same, Phase.running.injEq, Event.created.injEq] at created
      obtain ⟨handleEqual, _⟩ := created
      subst handleEqual
      refine ⟨fresh, ?_⟩
      rintro ⟨waiter, member, equal⟩
      have := belowNext waiter member
      omega
    · simp only [updateAt_apply, same, ↓reduceIte] at created
      exact createdValid other handle otherContext created
  · intro other handle identifier attached identified
    by_cases same : other = task
    · subst same; simp [queuedIdentifier] at identified
    · simp only [updateAt_apply, same, ↓reduceIte] at attached identified ⊢
      exact queuedValid other handle identifier attached identified
  · intro waiter member
    obtain ⟨attached, identified⟩ := queueEntries waiter member
    rw [oldCreator _ (belowNext waiter member)]
    simp only [updateAt_apply, notCreator _ attached, ↓reduceIte]
    exact ⟨attached, identified⟩
  · exact queueFresh
  · exact queueSorted
  · intro handle above
    exact freshContinuations handle (Nat.le_of_succ_le above)
  · exact noStrandedWaiter
  · exact updatedOwnerUnique
  · exact updatedLockedIffOwned

/--
We use this helper to deduce `pendingContinuation` from `pendingWait`.
-/
theorem pendingContinuation_of_pendingWait (task : Nat) (phase : MutexPhase)
    (continuation : MutexContinuation) (pending : pendingWait task phase continuation = true) :
    pendingContinuation continuation = true := by
  unfold pendingWait at pending
  split at pending <;> simp_all [pendingContinuation]

/--
We use this helper to prove that any queued waiter entry with `handle` must also have the task's `queuedIdentifier`.
-/
theorem queued_waiter_matches {state : State Nat} {continuations : Nat → MutexContinuation}
    {nextHandle : Nat} {creators : Nat → Nat} {tasks : Nat → MutexTask}
    (invariant : Invariant state continuations nextHandle creators tasks) (task handle identifier : Nat)
    (attached : waiterHandle (tasks task).phase = some handle)
    (identified : queuedIdentifier (tasks task).phase = some identifier)
    (waiter : Waiter Nat) (member : waiter ∈ state.waiters) (same : waiter.handle = handle) :
    waiter = ⟨identifier, handle⟩ := by
  obtain ⟨_, waiterIdentified⟩ := invariant.queueEntries waiter member
  rw [same, (invariant.waiterValid task handle attached).2, identified] at waiterIdentified
  cases waiter
  simp_all

/--
We use this helper to prove that once `release` pops the head waiter, its handle does not appear again in `remaining`.
-/
theorem popped_waiter_not_queued {state : State Nat} {continuations : Nat → MutexContinuation}
    {nextHandle : Nat} {creators : Nat → Nat} {tasks : Nat → MutexTask}
    (invariant : Invariant state continuations nextHandle creators tasks) (waiter : Waiter Nat)
    (remaining : List (Waiter Nat)) (queue : state.waiters = waiter :: remaining) :
    ¬∃ other ∈ remaining, other.handle = waiter.handle := by
  rintro ⟨other, member, same⟩
  have sorted := invariant.queueSorted
  rw [queue, List.pairwise_cons] at sorted
  have head : waiter ∈ state.waiters := by simp [queue]
  have tail : other ∈ state.waiters := by simp [queue, member]
  obtain ⟨attached, identified⟩ := invariant.queueEntries waiter head
  have first := queued_waiter_matches invariant _ _ _ attached identified waiter head rfl
  have second := queued_waiter_matches invariant _ _ _ attached identified other tail same
  have := sorted.1 other member
  rw [← second] at first
  rw [first] at this
  omega

/--
We use this preservation lemma when `release` finds an empty waiter queue, sets `isLocked := false`, and completes the unlocker.
-/
theorem invariant_release_empty {state : State Nat} {continuations : Nat → MutexContinuation}
    {nextHandle : Nat} {creators : Nat → Nat} {tasks : Nat → MutexTask} (task : Nat) (value : MutexTask)
    (invariant : Invariant state continuations nextHandle creators tasks)
    (owner : ownsMutex continuations tasks task) (empty : state.waiters = [])
    (oldDetached : waiterHandle (tasks task).phase = none)
    (newIdle : value.phase = .idle) (newReleased : holdsAfter value.completed = false) :
    Invariant { state with isLocked := false } continuations nextHandle creators (updateAt tasks task value) := by
  have unique := invariant.ownerUnique
  obtain ⟨noTrap, creatingValid, runningEventValid, resumingValid, waiterValid, waitingQueued, createdValid,
    queuedValid, queueEntries, queueFresh, queueSorted, freshContinuations, noStrandedWaiter, ownerUnique,
    lockedIffOwned⟩ := invariant
  have notOwner : ∀ other, ¬ownsMutex continuations (updateAt tasks task value) other := by
    intro other owns
    by_cases same : other = task
    · subst same
      simp [ownsMutex, holds, receivesHandoff, newIdle, newReleased, carriesHandoff, waiterHandle] at owns
    · have sameTask : updateAt tasks task value other = tasks other := by simp [same]
      have before : ownsMutex continuations tasks other := by
        simpa only [ownsMutex, holds, receivesHandoff, sameTask] using owns
      exact same (unique other task before owner)
  have notResuming : ∀ other handle context, other ≠ task → (tasks other).phase ≠ .resuming handle context := by
    intro other handle context different resuming
    exact different (unique other task (Or.inr (Or.inl (by simp [resuming, carriesHandoff]))) owner)
  constructor
  · intro other message
    by_cases same : other = task
    · subst same; simp [newIdle]
    · simp [same, noTrap]
  · intro other context creating
    by_cases same : other = task
    · subst same; simp [newIdle] at creating
    · simp only [updateAt_apply, same, ↓reduceIte] at creating ⊢; exact creatingValid other context creating
  · intro other event running
    by_cases same : other = task
    · subst same; simp [newIdle] at running
    · simp only [updateAt_apply, same, ↓reduceIte] at running ⊢; exact runningEventValid other event running
  · intro other handle context resuming
    by_cases same : other = task
    · subst same; simp [newIdle] at resuming
    · simp only [updateAt_apply, same, ↓reduceIte] at resuming
      exact absurd resuming (notResuming other handle context same)
  · intro other handle attached
    by_cases same : other = task
    · subst same; simp [newIdle, waiterHandle] at attached
    · simp only [updateAt_apply, same, ↓reduceIte] at attached; exact waiterValid other handle attached
  · intro other handle cancellable context outcome waiting
    by_cases same : other = task
    · subst same; simp [newIdle] at waiting
    · simp only [updateAt_apply, same, ↓reduceIte] at waiting
      exact waitingQueued other handle cancellable context outcome waiting
  · intro other handle context created
    by_cases same : other = task
    · subst same; simp [newIdle] at created
    · simp only [updateAt_apply, same, ↓reduceIte] at created
      simpa [queuedHandle, empty] using createdValid other handle context created
  · intro other handle identifier attached identified
    by_cases same : other = task
    · subst same; simp [newIdle, waiterHandle] at attached
    · simp only [updateAt_apply, same, ↓reduceIte] at attached identified ⊢
      simpa [queuedHandle, empty] using queuedValid other handle identifier attached identified
  · simp [empty]
  · simp [empty]
  · simp [empty]
  · exact freshContinuations
  · intro _; exact empty
  · intro first _ firstOwns; exact absurd firstOwns (notOwner first)
  · simp only [Bool.false_eq_true, false_iff, not_exists]; exact notOwner

/--
We use this preservation lemma when `release` pops the head waiter, keeps `isLocked = true`, and moves the unlocker to `.resuming`.
-/
theorem invariant_release_handoff {state : State Nat} {continuations : Nat → MutexContinuation}
    {nextHandle : Nat} {creators : Nat → Nat} {tasks : Nat → MutexTask} (task : Nat) (value : MutexTask)
    (waiter : Waiter Nat) (remaining : List (Waiter Nat))
    (invariant : Invariant state continuations nextHandle creators tasks)
    (owner : ownsMutex continuations tasks task) (queue : state.waiters = waiter :: remaining)
    (oldDetached : waiterHandle (tasks task).phase = none)
    (newResuming : value.phase = .resuming waiter.handle .releasing)
    (newCall : value.call = some .unlock) :
    Invariant { state with waiters := remaining } continuations nextHandle creators (updateAt tasks task value) := by
  have unique := invariant.ownerUnique
  have notQueued := popped_waiter_not_queued invariant waiter remaining queue
  have matching := queued_waiter_matches invariant
  have head : waiter ∈ state.waiters := by simp [queue]
  have locked : state.isLocked = true := invariant.lockedIffOwned.2 ⟨task, owner⟩
  obtain ⟨noTrap, creatingValid, runningEventValid, resumingValid, waiterValid, waitingQueued, createdValid,
    queuedValid, queueEntries, queueFresh, queueSorted, freshContinuations, noStrandedWaiter, ownerUnique,
    lockedIffOwned⟩ := invariant
  have notCreator : ∀ handle, waiterHandle (tasks (creators handle)).phase = some handle →
      creators handle ≠ task := by
    intro handle attached equal; rw [equal, oldDetached] at attached; cases attached
  have subset : ∀ other ∈ remaining, other ∈ state.waiters := by
    intro other member; simp [queue, member]
  have owners : ∀ other, ownsMutex continuations (updateAt tasks task value) other ↔
      ownsMutex continuations tasks other := by
    intro other
    by_cases same : other = task
    · subst same
      simp only [iff_true_intro owner, iff_true]
      exact Or.inr (Or.inl (by simp [newResuming, carriesHandoff]))
    · apply ownsMutex_of_same_view <;> simp [same]
  obtain ⟨updatedOwnerUnique, updatedLockedIffOwned⟩ := invariant_of_same_owners owners ownerUnique lockedIffOwned
  have notResuming : ∀ other handle context, other ≠ task → (tasks other).phase ≠ .resuming handle context := by
    intro other handle context different resuming
    exact different (unique other task (Or.inr (Or.inl (by simp [resuming, carriesHandoff]))) owner)
  obtain ⟨waiterAttached, waiterIdentified⟩ := queueEntries waiter head
  constructor
  · intro other message
    by_cases same : other = task
    · subst same; simp [newResuming]
    · simp [same, noTrap]
  · intro other context creating
    by_cases same : other = task
    · subst same; simp [newResuming] at creating
    · simp only [updateAt_apply, same, ↓reduceIte] at creating ⊢; exact creatingValid other context creating
  · intro other event running
    by_cases same : other = task
    · subst same; simp [newResuming] at running
    · simp only [updateAt_apply, same, ↓reduceIte] at running ⊢; exact runningEventValid other event running
  · intro other handle context resuming
    by_cases same : other = task
    · subst same
      simp only [updateAt_same, newResuming, Phase.resuming.injEq] at resuming
      obtain ⟨handleEqual, contextEqual⟩ := resuming
      subst handleEqual contextEqual
      obtain ⟨_, _, _, consistent, entryQueued⟩ :=
        queuedValid _ _ _ waiterAttached waiterIdentified
      obtain ⟨_, pending⟩ := entryQueued ⟨waiter, head, rfl⟩
      refine ⟨rfl, by simp [newCall], notQueued, (waiterValid _ _ waiterAttached).1,
        pendingContinuation_of_pendingWait _ _ _ pending, Or.inr ?_⟩
      simp only [updateAt_apply, notCreator _ waiterAttached, ↓reduceIte, waiterAttached, waiterIdentified]
      simp
    · simp only [updateAt_apply, same, ↓reduceIte] at resuming
      exact absurd resuming (notResuming other handle context same)
  · intro other handle attached
    by_cases same : other = task
    · subst same; simp [newResuming, waiterHandle] at attached
    · simp only [updateAt_apply, same, ↓reduceIte] at attached; exact waiterValid other handle attached
  · intro other handle cancellable context outcome waiting
    by_cases same : other = task
    · subst same; simp [newResuming] at waiting
    · simp only [updateAt_apply, same, ↓reduceIte] at waiting
      exact waitingQueued other handle cancellable context outcome waiting
  · intro other handle context created
    by_cases same : other = task
    · subst same; simp [newResuming] at created
    · simp only [updateAt_apply, same, ↓reduceIte] at created
      obtain ⟨idle, notQueuedBefore⟩ := createdValid other handle context created
      refine ⟨idle, ?_⟩
      rintro ⟨entry, member, equal⟩
      exact notQueuedBefore ⟨entry, subset entry member, equal⟩
  · intro other handle identifier attached identified
    by_cases same : other = task
    · subst same; simp [newResuming, waiterHandle] at attached
    · simp only [updateAt_apply, same, ↓reduceIte] at attached identified ⊢
      obtain ⟨one, two, three, four, five⟩ := queuedValid other handle identifier attached identified
      refine ⟨one, two, three, fun entry member => four entry (subset entry member), ?_⟩
      rintro ⟨entry, member, equal⟩
      obtain ⟨_, pending⟩ := five ⟨entry, subset entry member, equal⟩
      refine ⟨?_, pending⟩
      have := matching other handle identifier attached identified entry (subset entry member) equal
      rw [← this]; exact member
  · intro entry member
    obtain ⟨attached, identified⟩ := queueEntries entry (subset entry member)
    simp only [updateAt_apply, notCreator _ attached, ↓reduceIte]
    exact ⟨attached, identified⟩
  · intro entry member; exact queueFresh entry (subset entry member)
  · rw [queue] at queueSorted; exact (List.pairwise_cons.1 queueSorted).2
  · exact freshContinuations
  · intro unlocked; simp [locked] at unlocked
  · exact updatedOwnerUnique
  · exact updatedLockedIffOwned

/--
We use this preservation lemma when `enqueue` sees `isLocked = true`, appends a new waiter with `nextIdentifier`, and moves the caller to `.entering`.
-/
theorem invariant_enqueue {state : State Nat} {continuations : Nat → MutexContinuation}
    {nextHandle : Nat} {creators : Nat → Nat} {tasks : Nat → MutexTask} (task handle : Nat)
    (cancellable : Bool)
    (invariant : Invariant state continuations nextHandle creators tasks)
    (locked : state.isLocked = true)
    (created : (tasks task).phase = .running (.created handle (.acquiring cancellable))) :
    Invariant
      { state with
        waiters := state.waiters ++ [⟨state.nextIdentifier, handle⟩]
        nextIdentifier := state.nextIdentifier + 1 }
      continuations nextHandle creators
      (updateAt tasks task
        { tasks task with
          phase := .entering handle cancellable (.queued state.nextIdentifier), cancelSent := false }) := by
  obtain ⟨noTrap, creatingValid, runningEventValid, resumingValid, waiterValid, waitingQueued, createdValid,
    queuedValid, queueEntries, queueFresh, queueSorted, freshContinuations, noStrandedWaiter, ownerUnique,
    lockedIffOwned⟩ := invariant
  have attachedHere : waiterHandle (tasks task).phase = some handle := by simp [created, waiterHandle]
  have creator := (waiterValid task handle attachedHere).2
  obtain ⟨idle, notQueued⟩ := createdValid task handle _ created
  obtain ⟨cancellableCall, callEqual⟩ : ∃ value, (tasks task).call = some (.lock value) := by
    obtain ⟨value, contextEqual, call⟩ := runningEventValid task _ created
    exact ⟨value, call⟩
  have notCreator : ∀ other, waiterHandle (tasks (creators other)).phase = some other →
      creators other ≠ task → True := fun _ _ _ => trivial
  have handleOwner : ∀ other otherHandle, waiterHandle (tasks other).phase = some otherHandle →
      other ≠ task → otherHandle ≠ handle := by
    intro other otherHandle attached different equal
    subst equal
    exact different ((waiterValid other _ attached).2.symm.trans creator)
  have owners : ∀ other, ownsMutex continuations
      (updateAt tasks task
        { tasks task with
          phase := .entering handle cancellable (.queued state.nextIdentifier), cancelSent := false })
      other ↔ ownsMutex continuations tasks other := by
    intro other
    by_cases same : other = task
    · subst same
      apply ownsMutex_of_same_view <;> simp only [updateAt_same, created] <;> rfl
    · apply ownsMutex_of_same_view <;> simp [same]
  obtain ⟨updatedOwnerUnique, updatedLockedIffOwned⟩ := invariant_of_same_owners owners ownerUnique lockedIffOwned
  have newMember : ∀ entry, entry ∈ state.waiters ++ [⟨state.nextIdentifier, handle⟩] ↔
      entry ∈ state.waiters ∨ entry = ⟨state.nextIdentifier, handle⟩ := by
    intro entry; simp
  constructor
  · intro other message
    by_cases same : other = task
    · subst same; simp
    · simp [same, noTrap]
  · intro other context creating
    by_cases same : other = task
    · subst same; simp at creating
    · simp only [updateAt_apply, same, ↓reduceIte] at creating ⊢; exact creatingValid other context creating
  · intro other event running
    by_cases same : other = task
    · subst same; simp at running
    · simp only [updateAt_apply, same, ↓reduceIte] at running ⊢; exact runningEventValid other event running
  · intro other otherHandle context resuming
    by_cases same : other = task
    · subst same; simp at resuming
    · simp only [updateAt_apply, same, ↓reduceIte] at resuming
      obtain ⟨one, two, three, four, five, six⟩ := resumingValid other otherHandle context resuming
      have different : otherHandle ≠ handle := by
        intro equal; subst equal
        rcases six with thrown | ⟨_, identified⟩
        · rw [idle] at thrown; cases thrown
        · rw [creator, created] at identified; simp [queuedIdentifier] at identified
      refine ⟨one, by simp [same, two], ?_, four, five, ?_⟩
      · rintro ⟨entry, member, equal⟩
        rcases (newMember entry).1 member with old | new
        · exact three ⟨entry, old, equal⟩
        · subst new; exact different equal.symm
      · rcases six with thrown | ⟨attached, identified⟩
        · exact Or.inl thrown
        · have notTask : creators otherHandle ≠ task := by
            intro equal; rw [equal] at attached; rw [attachedHere] at attached
            exact different (Option.some.inj attached).symm
          simp only [updateAt_apply, notTask, ↓reduceIte]
          exact Or.inr ⟨attached, identified⟩
  · intro other otherHandle attached
    by_cases same : other = task
    · subst same
      simp [waiterHandle] at attached
      subst attached
      exact waiterValid other handle attachedHere
    · simp only [updateAt_apply, same, ↓reduceIte] at attached; exact waiterValid other otherHandle attached
  · intro other otherHandle otherCancellable context outcome waiting
    by_cases same : other = task
    · subst same
      simp only [updateAt_same] at waiting
      rcases waiting with waiting | waiting <;> simp at waiting
      exact ⟨_, waiting.2.2.symm⟩
    · simp only [updateAt_apply, same, ↓reduceIte] at waiting
      exact waitingQueued other otherHandle otherCancellable context outcome waiting
  · intro other otherHandle context otherCreated
    by_cases same : other = task
    · subst same; simp at otherCreated
    · simp only [updateAt_apply, same, ↓reduceIte] at otherCreated
      obtain ⟨otherIdle, otherNotQueued⟩ := createdValid other otherHandle context otherCreated
      have different := handleOwner other otherHandle (by simp [otherCreated, waiterHandle]) same
      refine ⟨otherIdle, ?_⟩
      rintro ⟨entry, member, equal⟩
      rcases (newMember entry).1 member with old | new
      · exact otherNotQueued ⟨entry, old, equal⟩
      · subst new; exact different equal.symm
  · intro other otherHandle identifier attached identified
    by_cases same : other = task
    · subst same
      simp [waiterHandle] at attached
      subst attached
      simp [queuedIdentifier] at identified
      subst identified
      refine ⟨Nat.lt_succ_self _, ⟨cancellableCall, by simp [callEqual]⟩, by simp [idle, waitConsistent, pendingWait], ?_, ?_⟩
      · intro entry member equal
        rcases (newMember entry).1 member with old | new
        · have := queueFresh entry old; omega
        · subst new; rfl
      · intro _
        exact ⟨by simp, by simp [idle, pendingWait]⟩
    · simp only [updateAt_apply, same, ↓reduceIte] at attached identified ⊢
      obtain ⟨one, two, three, four, five⟩ := queuedValid other otherHandle identifier attached identified
      have different := handleOwner other otherHandle attached same
      refine ⟨Nat.lt_succ_of_lt one, two, three, ?_, ?_⟩
      · intro entry member equal
        rcases (newMember entry).1 member with old | new
        · exact four entry old equal
        · subst new; simp at equal; omega
      · rintro ⟨entry, member, equal⟩
        rcases (newMember entry).1 member with old | new
        · obtain ⟨inside, pending⟩ := five ⟨entry, old, equal⟩
          exact ⟨(newMember _).2 (Or.inl inside), pending⟩
        · subst new; exact absurd equal.symm different
  · intro entry member
    rcases (newMember entry).1 member with old | new
    · obtain ⟨attached, identified⟩ := queueEntries entry old
      have notTask : creators entry.handle ≠ task := by
        intro equal
        rw [equal, attachedHere] at attached
        exact notQueued ⟨entry, old, (Option.some.inj attached).symm⟩
      simp only [updateAt_apply, notTask, ↓reduceIte]
      exact ⟨attached, identified⟩
    · subst new
      simp [creator, waiterHandle, queuedIdentifier]
  · intro entry member
    rcases (newMember entry).1 member with old | new
    · exact Nat.lt_succ_of_lt (queueFresh entry old)
    · subst new; exact Nat.lt_succ_self _
  · rw [List.pairwise_append]
    refine ⟨queueSorted, by simp, ?_⟩
    intro first firstMember second secondMember
    simp at secondMember
    subst secondMember
    exact queueFresh first firstMember
  · exact freshContinuations
  · intro unlocked; simp [locked] at unlocked
  · exact updatedOwnerUnique
  · exact updatedLockedIffOwned

/--
We use this helper to deduce that a consistent `.running (.waited _ .resumed _)` phase must have continuation `.delivered`.
-/
theorem grantedWait_of_waited_resumed (task handle identifier : Nat) (continuation : MutexContinuation)
    (consistent : waitConsistent task (.running (.waited handle .resumed (.queued identifier))) continuation = true) :
    continuation = .delivered := by
  cases continuation <;> simp_all [waitConsistent, pendingWait, grantedWait, refusedWait]

/--
We use this helper to deduce that a consistent `.running (.waited _ .cancelled _)` phase must have continuation `.thrown` or `.finished`.
-/
theorem cancelled_wait_continuation (task handle identifier : Nat) (continuation : MutexContinuation)
    (consistent : waitConsistent task (.running (.waited handle .cancelled (.queued identifier))) continuation = true) :
    continuation = .thrown ∨ continuation = .finished := by
  cases continuation <;> simp_all [waitConsistent, pendingWait, grantedWait, refusedWait]

/--
We use this preservation lemma when a granted waiter completes `.waited _ .resumed`, transfers ownership from `receivesHandoff` to `holds`, and returns to `.idle`.
-/
theorem invariant_granted_completion {state : State Nat} {continuations : Nat → MutexContinuation}
    {nextHandle : Nat} {creators : Nat → Nat} {tasks : Nat → MutexTask} (task handle identifier : Nat)
    (invariant : Invariant state continuations nextHandle creators tasks)
    (running : (tasks task).phase = .running (.waited handle .resumed (.queued identifier))) :
    Invariant state continuations nextHandle creators
      (updateAt tasks task
        { tasks task with
          phase := .idle
          completed := ((tasks task).call, .returned true) :: (tasks task).completed }) := by
  obtain ⟨noTrap, creatingValid, runningEventValid, resumingValid, waiterValid, waitingQueued, createdValid,
    queuedValid, queueEntries, queueFresh, queueSorted, freshContinuations, noStrandedWaiter, ownerUnique,
    lockedIffOwned⟩ := invariant
  have attachedHere : waiterHandle (tasks task).phase = some handle := by simp [running, waiterHandle]
  have identifiedHere : queuedIdentifier (tasks task).phase = some identifier := by
    simp [running, queuedIdentifier]
  have creator := (waiterValid task handle attachedHere).2
  obtain ⟨_, ⟨cancellable, call⟩, consistent, _, entryQueued⟩ :=
    queuedValid task handle identifier attachedHere identifiedHere
  rw [running] at consistent entryQueued
  have delivered := grantedWait_of_waited_resumed _ _ _ _ consistent
  have notQueued : ¬queuedHandle state handle := by
    intro queued
    have := (entryQueued queued).2
    simp [pendingWait] at this
  have notCreator : ∀ other, waiterHandle (tasks (creators other)).phase = some other →
      creators other = task → other = handle := by
    intro other attached equal
    rw [equal, attachedHere] at attached
    exact (Option.some.inj attached).symm
  have owners : ∀ other, ownsMutex continuations
      (updateAt tasks task
        { tasks task with
          phase := .idle
          completed := ((tasks task).call, .returned true) :: (tasks task).completed })
      other ↔ ownsMutex continuations tasks other := by
    intro other
    by_cases same : other = task
    · subst same
      constructor
      · intro _
        exact Or.inr (Or.inr ⟨handle, attachedHere, by simp [delivered, committed]⟩)
      · intro _
        exact Or.inl ⟨by simp [call, holdsAfter], by simp [isReleasing]⟩
    · apply ownsMutex_of_same_view <;> simp [same]
  obtain ⟨updatedOwnerUnique, updatedLockedIffOwned⟩ := invariant_of_same_owners owners ownerUnique lockedIffOwned
  constructor
  · intro other message
    by_cases same : other = task
    · subst same; simp
    · simp [same, noTrap]
  · intro other context creating
    by_cases same : other = task
    · subst same; simp at creating
    · simp only [updateAt_apply, same, ↓reduceIte] at creating ⊢; exact creatingValid other context creating
  · intro other event otherRunning
    by_cases same : other = task
    · subst same; simp at otherRunning
    · simp only [updateAt_apply, same, ↓reduceIte] at otherRunning ⊢
      exact runningEventValid other event otherRunning
  · intro other otherHandle context resuming
    by_cases same : other = task
    · subst same; simp at resuming
    · simp only [updateAt_apply, same, ↓reduceIte] at resuming ⊢
      obtain ⟨one, two, three, four, five, six⟩ := resumingValid other otherHandle context resuming
      refine ⟨one, two, three, four, five, ?_⟩
      rcases six with thrown | ⟨attached, identified⟩
      · exact Or.inl thrown
      · by_cases equal : creators otherHandle = task
        · have := notCreator otherHandle attached equal
          subst this
          simp [delivered, pendingContinuation] at five
        · simp only [equal, ↓reduceIte]
          exact Or.inr ⟨attached, identified⟩
  · intro other otherHandle attached
    by_cases same : other = task
    · subst same; simp [waiterHandle] at attached
    · simp only [updateAt_apply, same, ↓reduceIte] at attached; exact waiterValid other otherHandle attached
  · intro other otherHandle cancellable context outcome waiting
    by_cases same : other = task
    · subst same; simp at waiting
    · simp only [updateAt_apply, same, ↓reduceIte] at waiting
      exact waitingQueued other otherHandle cancellable context outcome waiting
  · intro other otherHandle context created
    by_cases same : other = task
    · subst same; simp at created
    · simp only [updateAt_apply, same, ↓reduceIte] at created
      exact createdValid other otherHandle context created
  · intro other otherHandle otherIdentifier attached identified
    by_cases same : other = task
    · subst same; simp [waiterHandle] at attached
    · simp only [updateAt_apply, same, ↓reduceIte] at attached identified ⊢
      exact queuedValid other otherHandle otherIdentifier attached identified
  · intro entry member
    obtain ⟨attached, identified⟩ := queueEntries entry member
    by_cases equal : creators entry.handle = task
    · have := notCreator entry.handle attached equal
      exact absurd ⟨entry, member, this⟩ notQueued
    · simp only [updateAt_apply, equal, ↓reduceIte]
      exact ⟨attached, identified⟩
  · exact queueFresh
  · exact queueSorted
  · exact freshContinuations
  · exact noStrandedWaiter
  · exact updatedOwnerUnique
  · exact updatedLockedIffOwned

/--
We use this preservation lemma when a canceled waiter completes `.waited _ .cancelled`, filters its identifier from `waiters`, and fails with `.cancelled`.
-/
theorem invariant_cancelled_completion {state : State Nat} {continuations : Nat → MutexContinuation}
    {nextHandle : Nat} {creators : Nat → Nat} {tasks : Nat → MutexTask} (task handle identifier : Nat)
    (invariant : Invariant state continuations nextHandle creators tasks)
    (running : (tasks task).phase = .running (.waited handle .cancelled (.queued identifier))) :
    Invariant
      { state with waiters := List.filter (fun waiter => !(waiter.identifier == identifier)) state.waiters }
      continuations nextHandle creators
      (updateAt tasks task
        { tasks task with
          phase := .idle
          completed := ((tasks task).call, .threw .cancelled) :: (tasks task).completed }) := by
  obtain ⟨noTrap, creatingValid, runningEventValid, resumingValid, waiterValid, waitingQueued, createdValid,
    queuedValid, queueEntries, queueFresh, queueSorted, freshContinuations, noStrandedWaiter, ownerUnique,
    lockedIffOwned⟩ := invariant
  have attachedHere : waiterHandle (tasks task).phase = some handle := by simp [running, waiterHandle]
  have identifiedHere : queuedIdentifier (tasks task).phase = some identifier := by
    simp [running, queuedIdentifier]
  have creator := (waiterValid task handle attachedHere).2
  obtain ⟨_, ⟨cancellable, call⟩, consistent, sameIdentifier, _⟩ :=
    queuedValid task handle identifier attachedHere identifiedHere
  rw [running] at consistent
  have thrownOrFinished := cancelled_wait_continuation _ _ _ _ consistent
  have notCreator : ∀ other, waiterHandle (tasks (creators other)).phase = some other →
      creators other = task → other = handle := by
    intro other attached equal
    rw [equal, attachedHere] at attached
    exact (Option.some.inj attached).symm
  have member_filter : ∀ entry, entry ∈ List.filter (fun waiter => !(waiter.identifier == identifier))
      state.waiters ↔ entry ∈ state.waiters ∧ entry.identifier ≠ identifier := by
    intro entry; simp
  have owners : ∀ other, ownsMutex continuations
      (updateAt tasks task
        { tasks task with
          phase := .idle
          completed := ((tasks task).call, .threw .cancelled) :: (tasks task).completed })
      other ↔ ownsMutex continuations tasks other := by
    intro other
    by_cases same : other = task
    · subst same
      have notCommitted : committed (continuations handle) = false := by
        rcases thrownOrFinished with equal | equal <;> simp [equal, committed]
      simp only [ownsMutex, holds, receivesHandoff, updateAt_same, running, call, isReleasing,
        carriesHandoff, waiterHandle, holdsAfter, Option.some.injEq, exists_eq_left', notCommitted]
      simp
    · apply ownsMutex_of_same_view <;> simp [same]
  obtain ⟨updatedOwnerUnique, updatedLockedIffOwned⟩ := invariant_of_same_owners owners ownerUnique lockedIffOwned
  constructor
  · intro other message
    by_cases same : other = task
    · subst same; simp
    · simp [same, noTrap]
  · intro other context creating
    by_cases same : other = task
    · subst same; simp at creating
    · simp only [updateAt_apply, same, ↓reduceIte] at creating ⊢; exact creatingValid other context creating
  · intro other event otherRunning
    by_cases same : other = task
    · subst same; simp at otherRunning
    · simp only [updateAt_apply, same, ↓reduceIte] at otherRunning ⊢
      exact runningEventValid other event otherRunning
  · intro other otherHandle context resuming
    by_cases same : other = task
    · subst same; simp at resuming
    · simp only [updateAt_apply, same, ↓reduceIte] at resuming ⊢
      obtain ⟨one, two, three, four, five, six⟩ := resumingValid other otherHandle context resuming
      refine ⟨one, two, ?_, four, five, ?_⟩
      · rintro ⟨entry, member, equal⟩
        exact three ⟨entry, ((member_filter entry).1 member).1, equal⟩
      · rcases six with thrown | ⟨attached, identified⟩
        · exact Or.inl thrown
        · by_cases equal : creators otherHandle = task
          · have := notCreator otherHandle attached equal
            subst this
            rcases thrownOrFinished with thrown | finished
            · exact Or.inl thrown
            · simp [finished, pendingContinuation] at five
          · simp only [equal, ↓reduceIte]
            exact Or.inr ⟨attached, identified⟩
  · intro other otherHandle attached
    by_cases same : other = task
    · subst same; simp [waiterHandle] at attached
    · simp only [updateAt_apply, same, ↓reduceIte] at attached; exact waiterValid other otherHandle attached
  · intro other otherHandle otherCancellable context outcome waiting
    by_cases same : other = task
    · subst same; simp at waiting
    · simp only [updateAt_apply, same, ↓reduceIte] at waiting
      exact waitingQueued other otherHandle otherCancellable context outcome waiting
  · intro other otherHandle context created
    by_cases same : other = task
    · subst same; simp at created
    · simp only [updateAt_apply, same, ↓reduceIte] at created
      obtain ⟨idle, notQueued⟩ := createdValid other otherHandle context created
      refine ⟨idle, ?_⟩
      rintro ⟨entry, member, equal⟩
      exact notQueued ⟨entry, ((member_filter entry).1 member).1, equal⟩
  · intro other otherHandle otherIdentifier attached identified
    by_cases same : other = task
    · subst same; simp [waiterHandle] at attached
    · simp only [updateAt_apply, same, ↓reduceIte] at attached identified ⊢
      obtain ⟨one, two, three, four, five⟩ := queuedValid other otherHandle otherIdentifier attached identified
      have handleDifferent : otherHandle ≠ handle := by
        intro equal; subst equal
        exact same ((waiterValid other _ attached).2.symm.trans creator)
      refine ⟨one, two, three, fun entry member => four entry ((member_filter entry).1 member).1, ?_⟩
      rintro ⟨entry, member, equal⟩
      obtain ⟨inside, pending⟩ := five ⟨entry, ((member_filter entry).1 member).1, equal⟩
      refine ⟨(member_filter _).2 ⟨inside, ?_⟩, pending⟩
      intro identifierEqual
      exact handleDifferent ((sameIdentifier _ inside identifierEqual).symm ▸ rfl)
  · intro entry member
    obtain ⟨inside, different⟩ := (member_filter entry).1 member
    obtain ⟨attached, identified⟩ := queueEntries entry inside
    by_cases equal : creators entry.handle = task
    · rw [equal, identifiedHere] at identified
      exact absurd (Option.some.inj identified).symm different
    · simp only [updateAt_apply, equal, ↓reduceIte]
      exact ⟨attached, identified⟩
  · intro entry member; exact queueFresh entry ((member_filter entry).1 member).1
  · exact List.Pairwise.filter _ queueSorted
  · exact freshContinuations
  · intro unlocked; simp [noStrandedWaiter unlocked]
  · exact updatedOwnerUnique
  · exact updatedLockedIffOwned

/--
We use this preservation lemma to prove that `Step.transition` keeps `SystemInvariant` across every `AsyncMutex.Event` arm.
-/
theorem invariant_transition (system : MutexSystem) (task : Nat) (event : Event Nat)
    (invariant : SystemInvariant system) (running : (system.tasks task).phase = .running event) :
    SystemInvariant ({ system with component := (component.transition system.component event).2 }.setTask task
      ((system.tasks task).perform (component.transition system.component event).1)) := by
  have valid := invariant.runningEventValid task event running
  simp only [runningValid] at valid
  unfold SystemInvariant at invariant ⊢
  unfold System.setTask
  simp only [component]
  cases event with
  | lock cancellable =>
    cases locked : system.component.isLocked
    · simp only [transition, locked, Bool.false_eq_true, ↓reduceIte, Task.perform]
      refine invariant_acquire task _ invariant locked rfl ?_ (Or.inl ?_)
      · simp [valid, holdsAfter]
      · simp [running, waiterHandle]
    · simp only [transition, locked, ↓reduceIte, Task.perform]
      apply invariant_neutral_update task _ invariant (by simp [running, waiterHandle])
        (by simp [waiterHandle]) (by simp) (by simp) (by simp [valid]) (by simp)
      apply ownsMutex_of_same_view <;> simp [running, isReleasing, carriesHandoff, waiterHandle]
  | tryLock =>
    cases locked : system.component.isLocked
    · simp only [transition, locked, Bool.false_eq_true, ↓reduceIte, Task.perform]
      refine invariant_acquire task _ invariant locked rfl ?_ (Or.inl ?_)
      · simp [valid, holdsAfter]
      · simp [running, waiterHandle]
    · simp only [transition, locked, ↓reduceIte, Task.perform]
      apply invariant_neutral_update task _ invariant (by simp [running, waiterHandle])
        (by simp [waiterHandle]) (by simp) (by simp) (by simp) (by simp)
      simp [ownsMutex, holds, receivesHandoff, running, isReleasing, carriesHandoff, waiterHandle, valid,
        holdsAfter]
  | unlock =>
    have owner : ownsMutex system.continuations system.tasks task :=
      Or.inl ⟨valid.2, by simp [running, isReleasing]⟩
    have locked : system.component.isLocked = true := invariant.lockedIffOwned.2 ⟨task, owner⟩
    cases queue : system.component.waiters with
    | nil =>
      simp only [transition, locked, ↓reduceIte, release, queue, Task.perform]
      have result := invariant_release_empty task
        { system.tasks task with
          phase := .idle
          completed := ((system.tasks task).call, .returned true) :: (system.tasks task).completed }
        invariant owner queue (by simp [running, waiterHandle]) rfl (by simp [valid, holdsAfter])
      simp only [queue] at result
      exact result
    | cons waiter remaining =>
      simp only [transition, locked, ↓reduceIte, release, queue, Task.perform]
      have result := invariant_release_handoff task
        { system.tasks task with phase := .resuming waiter.handle .releasing }
        waiter remaining invariant owner queue (by simp [running, waiterHandle]) rfl valid.1
      simp only [locked] at result
      exact result
  | created handle context =>
    obtain ⟨cancellable, acquiring, call⟩ := valid
    subst acquiring
    cases locked : system.component.isLocked
    · simp only [transition, enqueue, locked, Bool.false_eq_true, ↓reduceIte, Task.perform]
      refine invariant_acquire task _ invariant locked rfl ?_ (Or.inr ⟨handle, _, running⟩)
      simp [call, holdsAfter]
    · simp only [transition, enqueue, locked, ↓reduceIte, Task.perform]
      have result := invariant_enqueue task handle cancellable invariant locked running
      rw [locked] at result
      exact result
  | waited handle outcome context =>
    obtain ⟨identifier, queued⟩ := valid
    subst queued
    cases outcome
    · simp only [transition, Task.perform]
      exact invariant_granted_completion task handle identifier invariant running
    · simp only [transition, Task.perform]
      exact invariant_cancelled_completion task handle identifier invariant running
  | resumed handle delivered context =>
    obtain ⟨releasing, call⟩ := valid
    subst releasing
    cases delivered
    · have owner : ownsMutex system.continuations system.tasks task :=
        Or.inr (Or.inl (by simp [running, carriesHandoff]))
      cases queue : system.component.waiters with
      | nil =>
        simp only [transition, release, queue, Task.perform]
        have result := invariant_release_empty task
          { system.tasks task with
            phase := .idle
            completed := ((system.tasks task).call, .returned true) :: (system.tasks task).completed }
          invariant owner queue (by simp [running, waiterHandle]) rfl (by simp [call, holdsAfter])
        simp only [queue] at result
        exact result
      | cons waiter remaining =>
        simp only [transition, release, queue, Task.perform]
        have result := invariant_release_handoff task
          { system.tasks task with phase := .resuming waiter.handle .releasing }
          waiter remaining invariant owner queue (by simp [running, waiterHandle]) rfl call
        exact result
    · simp only [transition, Task.perform]
      apply invariant_neutral_update task _ invariant (by simp [running, waiterHandle])
        (by simp [waiterHandle]) (by simp) (by simp) (by simp) (by simp)
      simp [ownsMutex, holds, receivesHandoff, running, isReleasing, carriesHandoff, waiterHandle, call,
        holdsAfter]

/--
We use this preservation lemma when `Step.wait` or `Step.cancel` updates one waiter's phase and continuation without change to ownership.
-/
theorem invariant_waiter_update {state : State Nat} {continuations : Nat → MutexContinuation}
    {nextHandle : Nat} {creators : Nat → Nat} {tasks : Nat → MutexTask} (task handle identifier : Nat)
    (value : MutexTask) (continuation : MutexContinuation)
    (invariant : Invariant state continuations nextHandle creators tasks)
    (attached : waiterHandle (tasks task).phase = some handle)
    (identified : queuedIdentifier (tasks task).phase = some identifier)
    (newWaiting : ∃ cancellable, value.phase = .entering handle cancellable (.queued identifier) ∨
      ∃ outcome, value.phase = .suspended handle cancellable (.queued identifier) outcome)
    (sameCall : value.call = (tasks task).call) (sameCompleted : value.completed = (tasks task).completed)
    (consistent : waitConsistent task value.phase continuation = true)
    (queuedPending : queuedHandle state handle → pendingWait task value.phase continuation = true)
    (sameCommitted : committed continuation = committed (continuations handle))
    (releaserPending : ∀ releaser context, (tasks releaser).phase = .resuming handle context →
      pendingContinuation continuation = true) :
    Invariant state (updateAt continuations handle continuation) nextHandle creators (updateAt tasks task value) := by
  obtain ⟨noTrap, creatingValid, runningEventValid, resumingValid, waiterValid, waitingQueued, createdValid,
    queuedValid, queueEntries, queueFresh, queueSorted, freshContinuations, noStrandedWaiter, ownerUnique,
    lockedIffOwned⟩ := invariant
  obtain ⟨cancellable, newPhase⟩ := newWaiting
  have newAttached : waiterHandle value.phase = some handle := by
    rcases newPhase with equal | ⟨outcome, equal⟩ <;> simp [equal, waiterHandle]
  have newIdentified : queuedIdentifier value.phase = some identifier := by
    rcases newPhase with equal | ⟨outcome, equal⟩ <;> simp [equal, queuedIdentifier]
  have newReleasing : isReleasing value.phase = false ∧ carriesHandoff value.phase = false := by
    rcases newPhase with equal | ⟨outcome, equal⟩ <;> simp [equal, isReleasing, carriesHandoff]
  have oldReleasing : isReleasing (tasks task).phase = false ∧ carriesHandoff (tasks task).phase = false := by
    revert attached identified
    rcases (tasks task).phase with _ | event | _ | _ | _ | _ | _ <;>
      simp [waiterHandle, queuedIdentifier, isReleasing, carriesHandoff]
    cases event <;> simp
  have creator := (waiterValid task handle attached).2
  have below := (waiterValid task handle attached).1
  have handleDiffers : ∀ other otherHandle, waiterHandle (tasks other).phase = some otherHandle →
      other ≠ task → otherHandle ≠ handle := by
    intro other otherHandle otherAttached different equal
    subst equal
    exact different ((waiterValid other _ otherAttached).2.symm.trans creator)
  have owners : ∀ other, ownsMutex (updateAt continuations handle continuation) (updateAt tasks task value) other ↔
      ownsMutex continuations tasks other := by
    intro other
    by_cases same : other = task
    · subst same
      simp only [ownsMutex, holds, receivesHandoff, updateAt_same, sameCompleted, newReleasing.1,
        newReleasing.2, oldReleasing.1, oldReleasing.2, newAttached, attached, Option.some.injEq,
        exists_eq_left', sameCommitted]
    · have sameTask : updateAt tasks task value other = tasks other := by simp [same]
      simp only [ownsMutex, holds, receivesHandoff, sameTask]
      constructor
      · rintro (holding | handoff | ⟨attachedHandle, otherAttached, otherCommitted⟩)
        · exact Or.inl holding
        · exact Or.inr (Or.inl handoff)
        · refine Or.inr (Or.inr ⟨attachedHandle, otherAttached, ?_⟩)
          simpa [updateAt_apply, handleDiffers other attachedHandle otherAttached same] using otherCommitted
      · rintro (holding | handoff | ⟨attachedHandle, otherAttached, otherCommitted⟩)
        · exact Or.inl holding
        · exact Or.inr (Or.inl handoff)
        · refine Or.inr (Or.inr ⟨attachedHandle, otherAttached, ?_⟩)
          simpa [updateAt_apply, handleDiffers other attachedHandle otherAttached same] using otherCommitted
  have updatedOwnerUnique : ∀ first second, ownsMutex (updateAt continuations handle continuation)
      (updateAt tasks task value) first → ownsMutex (updateAt continuations handle continuation)
      (updateAt tasks task value) second → first = second := by
    intro first second firstOwns secondOwns
    exact ownerUnique first second ((owners first).1 firstOwns) ((owners second).1 secondOwns)
  have updatedLockedIffOwned : state.isLocked = true ↔ ∃ other, ownsMutex (updateAt continuations handle continuation)
      (updateAt tasks task value) other := by
    simp only [owners]; exact lockedIffOwned
  constructor
  · intro other message
    by_cases same : other = task
    · subst same; simp only [updateAt_same]; rcases newPhase with equal | ⟨_, equal⟩ <;> simp [equal]
    · simp [same, noTrap]
  · intro other context creating
    by_cases same : other = task
    · subst same; simp only [updateAt_same] at creating
      rcases newPhase with equal | ⟨_, equal⟩ <;> simp [equal] at creating
    · simp only [updateAt_apply, same, ↓reduceIte] at creating ⊢; exact creatingValid other context creating
  · intro other event running
    by_cases same : other = task
    · subst same; simp only [updateAt_same] at running
      rcases newPhase with equal | ⟨_, equal⟩ <;> simp [equal] at running
    · simp only [updateAt_apply, same, ↓reduceIte] at running ⊢; exact runningEventValid other event running
  · intro other otherHandle context resuming
    by_cases same : other = task
    · subst same; simp only [updateAt_same] at resuming
      rcases newPhase with equal | ⟨_, equal⟩ <;> simp [equal] at resuming
    · simp only [updateAt_apply, same, ↓reduceIte] at resuming ⊢
      obtain ⟨one, two, three, four, five, six⟩ := resumingValid other otherHandle context resuming
      by_cases equal : otherHandle = handle
      · subst equal
        simp only [↓reduceIte, creator]
        refine ⟨one, two, three, four, releaserPending other context resuming, Or.inr ?_⟩
        simp [newAttached, newIdentified]
      · simp only [equal, ↓reduceIte]
        refine ⟨one, two, three, four, five, ?_⟩
        rcases six with thrown | ⟨otherAttached, otherIdentified⟩
        · exact Or.inl thrown
        · have notTask : creators otherHandle ≠ task := by
            intro creatorEqual
            rw [creatorEqual, attached] at otherAttached
            exact equal (Option.some.inj otherAttached).symm
          simp only [notTask, ↓reduceIte]
          exact Or.inr ⟨otherAttached, otherIdentified⟩
  · intro other otherHandle otherAttached
    by_cases same : other = task
    · subst same
      simp only [updateAt_same, newAttached, Option.some.injEq] at otherAttached
      subst otherAttached
      exact ⟨below, creator⟩
    · simp only [updateAt_apply, same, ↓reduceIte] at otherAttached
      exact waiterValid other otherHandle otherAttached
  · intro other otherHandle otherCancellable context outcome waiting
    by_cases same : other = task
    · subst same
      simp only [updateAt_same] at waiting
      rcases newPhase with equal | ⟨_, equal⟩ <;> rw [equal] at waiting <;>
        rcases waiting with waiting | waiting <;> cases waiting <;> exact ⟨identifier, rfl⟩
    · simp only [updateAt_apply, same, ↓reduceIte] at waiting
      exact waitingQueued other otherHandle otherCancellable context outcome waiting
  · intro other otherHandle context created
    by_cases same : other = task
    · subst same; simp only [updateAt_same] at created
      rcases newPhase with equal | ⟨_, equal⟩ <;> simp [equal] at created
    · simp only [updateAt_apply, same, ↓reduceIte] at created
      have different := handleDiffers other otherHandle (by simp [created, waiterHandle]) same
      simp only [updateAt_apply, different, ↓reduceIte]
      exact createdValid other otherHandle context created
  · intro other otherHandle otherIdentifier otherAttached otherIdentified
    by_cases same : other = task
    · subst same
      simp only [updateAt_same, newAttached, newIdentified, Option.some.injEq] at otherAttached otherIdentified ⊢
      subst otherAttached otherIdentified
      obtain ⟨one, two, _, four, five⟩ := queuedValid other _ _ attached identified
      refine ⟨one, by simpa [sameCall] using two, by simpa using consistent, four, ?_⟩
      intro queued
      exact ⟨(five queued).1, by simpa using queuedPending queued⟩
    · simp only [updateAt_apply, same, ↓reduceIte] at otherAttached otherIdentified ⊢
      have different := handleDiffers other otherHandle otherAttached same
      simp only [different, ↓reduceIte]
      exact queuedValid other otherHandle otherIdentifier otherAttached otherIdentified
  · intro entry member
    obtain ⟨entryAttached, entryIdentified⟩ := queueEntries entry member
    by_cases equal : creators entry.handle = task
    · simp only [updateAt_apply, equal, ↓reduceIte]
      rw [equal, attached] at entryAttached
      rw [equal, identified] at entryIdentified
      rw [newAttached, newIdentified]
      exact ⟨entryAttached, entryIdentified⟩
    · simp only [updateAt_apply, equal, ↓reduceIte]
      exact ⟨entryAttached, entryIdentified⟩
  · exact queueFresh
  · exact queueSorted
  · intro otherHandle above
    have different : otherHandle ≠ handle := by omega
    simp only [updateAt_apply, different, ↓reduceIte]
    exact freshContinuations otherHandle above
  · exact noStrandedWaiter
  · exact updatedOwnerUnique
  · exact updatedLockedIffOwned

/--
We use this simp lemma to collapse two back-to-back `updateAt` calls on the same index into the second update.
-/
@[simp] theorem updateAt_updateAt_same {Value : Type} (function : Nat → Value) (index : Nat)
    (first second : Value) : updateAt (updateAt function index first) index second = updateAt function index second := by
  funext other; by_cases same : other = index <;> simp [updateAt, same]

/--
We use this simp lemma to drop a no-op `updateAt` that writes `function index` back at `index`.
-/
@[simp] theorem updateAt_self {Value : Type} (function : Nat → Value) (index : Nat) :
    updateAt function index (function index) = function := by
  funext other; by_cases same : other = index <;> simp [updateAt, same]

/--
We use this helper to list the four continuation states possible when a consistent waiter is still in `.entering`: `.idle`, `.cancelled`, `.resumed ()`, or `.refused`.
-/
theorem entering_continuation (task handle identifier : Nat) (cancellable : Bool) (continuation : MutexContinuation)
    (consistent : waitConsistent task (.entering handle cancellable (.queued identifier)) continuation = true) :
    continuation = .idle ∨ continuation = .cancelled ∨ continuation = .resumed () ∨ continuation = .refused := by
  cases continuation <;> simp_all [waitConsistent, pendingWait, grantedWait, refusedWait]

/--
We use this preservation lemma to prove that `Step.wait` keeps `SystemInvariant` across all four `.entering` continuation cases.
-/
theorem invariant_wait (system : MutexSystem) (task handle : Nat) (cancellable : Bool) (context : Context Nat)
    (invariant : SystemInvariant system)
    (entering : (system.tasks task).phase = .entering handle cancellable context) :
    SystemInvariant (system.afterWait task handle cancellable context) := by
  obtain ⟨identifier, queued⟩ := invariant.waitingQueued task handle cancellable context none (Or.inl entering)
  subst queued
  have attached : waiterHandle (system.tasks task).phase = some handle := by simp [entering, waiterHandle]
  have identified : queuedIdentifier (system.tasks task).phase = some identifier := by
    simp [entering, queuedIdentifier]
  obtain ⟨_, _, consistent, _, queuedPending⟩ := invariant.queuedValid task handle identifier attached identified
  rw [entering] at consistent queuedPending
  have notReleased : ∀ releaser context, (system.tasks releaser).phase = .resuming handle context →
      pendingContinuation (system.continuations handle) = true := by
    intro releaser releaserContext resuming
    exact (invariant.resumingValid releaser handle releaserContext resuming).2.2.2.2.1
  unfold SystemInvariant at invariant ⊢
  unfold System.afterWait System.signal System.settle System.setTask
  rcases entering_continuation _ _ _ _ _ consistent with idle | cancelled | resumed | refused
  · have result := invariant_waiter_update task handle identifier
      { system.tasks task with phase := .suspended handle cancellable (.queued identifier) none }
      (.waiting task) invariant attached identified ⟨cancellable, Or.inr ⟨none, rfl⟩⟩ rfl rfl
      (by simp [waitConsistent, pendingWait]) (by simp [pendingWait]) (by simp [idle, committed])
      (by simp [pendingContinuation])
    simp [idle, CancellableContinuation.transition, rawResumption]
    exact result
  · have result := invariant_waiter_update task handle identifier
      { system.tasks task with phase := .suspended handle cancellable (.queued identifier) (some .cancelled) }
      .thrown invariant attached identified ⟨cancellable, Or.inr ⟨_, rfl⟩⟩ rfl rfl
      (by simp [waitConsistent, pendingWait]) (by simp [pendingWait]) (by simp [cancelled, committed])
      (by simp [pendingContinuation])
    simp [cancelled, CancellableContinuation.transition, rawResumption, Phase.receive]
    exact result
  · have result := invariant_waiter_update task handle identifier
      { system.tasks task with phase := .suspended handle cancellable (.queued identifier) (some .resumed) }
      .delivered invariant attached identified ⟨cancellable, Or.inr ⟨_, rfl⟩⟩ rfl rfl
      (by simp [waitConsistent, pendingWait, grantedWait])
      (by intro queued; have := queuedPending queued; simp [resumed, pendingWait] at this)
      (by simp [resumed, committed])
      (by intro releaser releaserContext resuming
          have := notReleased releaser releaserContext resuming
          simp [resumed, pendingContinuation] at this)
    simp [resumed, CancellableContinuation.transition, rawResumption, Phase.receive]
    exact result
  · have result := invariant_waiter_update task handle identifier
      { system.tasks task with phase := .suspended handle cancellable (.queued identifier) (some .cancelled) }
      .finished invariant attached identified ⟨cancellable, Or.inr ⟨_, rfl⟩⟩ rfl rfl
      (by simp [waitConsistent, pendingWait, grantedWait, refusedWait])
      (by intro queued; have := queuedPending queued; simp [refused, pendingWait] at this)
      (by simp [refused, committed])
      (by intro releaser releaserContext resuming
          have := notReleased releaser releaserContext resuming
          simp [refused, pendingContinuation] at this)
    simp [refused, CancellableContinuation.transition, rawResumption, Phase.receive]
    exact result

/--
We use this preservation lemma to prove that `Step.cancel` keeps `SystemInvariant` for every possible continuation state.
-/
theorem invariant_cancel (system : MutexSystem) (task handle : Nat) (context : Context Nat)
    (outcome : Option WaitOutcome) (invariant : SystemInvariant system)
    (waiting : (system.tasks task).phase = .entering handle true context ∨
      (system.tasks task).phase = .suspended handle true context outcome) :
    SystemInvariant (system.afterCancel task handle) := by
  obtain ⟨identifier, queued⟩ := invariant.waitingQueued task handle true context outcome waiting
  subst queued
  have attached : waiterHandle (system.tasks task).phase = some handle :=
    waiterHandle_of_waiting _ _ _ _ _ waiting
  have identified : queuedIdentifier (system.tasks task).phase = some identifier := by
    rcases waiting with equal | equal <;> simp [equal, queuedIdentifier]
  obtain ⟨_, _, consistent, _, queuedPending⟩ := invariant.queuedValid task handle identifier attached identified
  unfold SystemInvariant at invariant ⊢
  unfold System.afterCancel System.signal System.settle System.setTask
  have congruent : Invariant system.component system.continuations system.nextHandle system.creators
      (updateAt system.tasks task { system.tasks task with cancelSent := true }) := by
    apply invariant_congr_tasks _ _ _ invariant <;> intro other <;> by_cases same : other = task <;>
      simp [same]
  cases continuation : system.continuations handle with
  | idle =>
    have entering : (system.tasks task).phase = .entering handle true (.queued identifier) := by
      rcases waiting with equal | equal
      · exact equal
      · rw [equal, continuation] at consistent
        cases outcome <;> simp [waitConsistent, pendingWait, grantedWait, refusedWait] at consistent
    have result := invariant_waiter_update task handle identifier
      { system.tasks task with cancelSent := true } .cancelled invariant attached identified
      ⟨true, Or.inl entering⟩ rfl rfl (by simp [entering, waitConsistent, pendingWait])
      (by simp [entering, pendingWait]) (by simp [continuation, committed]) (by simp [pendingContinuation])
    simp [CancellableContinuation.transition, rawResumption, continuation]
    exact result
  | waiting raw =>
    have suspended : (system.tasks task).phase = .suspended handle true (.queued identifier) none ∧ raw = task := by
      rcases waiting with equal | equal
      · rw [equal, continuation] at consistent
        simp [waitConsistent, pendingWait, grantedWait, refusedWait] at consistent
      · rw [equal, continuation] at consistent
        cases outcome
        · simp [waitConsistent, pendingWait, grantedWait, refusedWait] at consistent
          exact ⟨equal, consistent⟩
        · rename_i value
          cases value <;> simp [waitConsistent, pendingWait, grantedWait, refusedWait] at consistent
    obtain ⟨phaseEqual, rawEqual⟩ := suspended
    subst rawEqual
    have result := invariant_waiter_update raw handle identifier
      { system.tasks raw with
        cancelSent := true
        phase := .suspended handle true (.queued identifier) (some .cancelled) }
      .thrown invariant attached identified ⟨true, Or.inr ⟨_, rfl⟩⟩ rfl rfl
      (by simp [waitConsistent, pendingWait]) (by simp [pendingWait]) (by simp [continuation, committed])
      (by simp [pendingContinuation])
    simp [CancellableContinuation.transition, rawResumption, Phase.receive, phaseEqual, continuation]
    exact result
  | resumed value =>
    have same : updateAt system.continuations handle (.resumed value) = system.continuations := by
      rw [← continuation, updateAt_self]
    simp [CancellableContinuation.transition, rawResumption, continuation, same]
    exact congruent
  | delivered =>
    have same : updateAt system.continuations handle .delivered = system.continuations := by
      rw [← continuation, updateAt_self]
    simp [CancellableContinuation.transition, rawResumption, continuation, same]
    exact congruent
  | cancelled =>
    have same : updateAt system.continuations handle .cancelled = system.continuations := by
      rw [← continuation, updateAt_self]
    simp [CancellableContinuation.transition, rawResumption, continuation, same]
    exact congruent
  | thrown =>
    have same : updateAt system.continuations handle .thrown = system.continuations := by
      rw [← continuation, updateAt_self]
    simp [CancellableContinuation.transition, rawResumption, continuation, same]
    exact congruent
  | refused =>
    have same : updateAt system.continuations handle .refused = system.continuations := by
      rw [← continuation, updateAt_self]
    simp [CancellableContinuation.transition, rawResumption, continuation, same]
    exact congruent
  | finished =>
    have same : updateAt system.continuations handle .finished = system.continuations := by
      rw [← continuation, updateAt_self]
    simp [CancellableContinuation.transition, rawResumption, continuation, same]
    exact congruent

/--
We use this preservation lemma when `Step.resume` hits a `.thrown` continuation whose canceled waiter already detached and returned to `.idle`.
-/
theorem invariant_resume_unattached {state : State Nat} {continuations : Nat → MutexContinuation}
    {nextHandle : Nat} {creators : Nat → Nat} {tasks : Nat → MutexTask} (task handle : Nat)
    (invariant : Invariant state continuations nextHandle creators tasks)
    (resuming : (tasks task).phase = .resuming handle .releasing)
    (thrown : continuations handle = .thrown)
    (unattached : ∀ other, waiterHandle (tasks other).phase ≠ some handle) :
    Invariant state (updateAt continuations handle .finished) nextHandle creators
      (updateAt tasks task { tasks task with phase := .running (.resumed handle false .releasing) }) := by
  have owner : ownsMutex continuations tasks task := Or.inr (Or.inl (by simp [resuming, carriesHandoff]))
  have unique := invariant.ownerUnique
  obtain ⟨noTrap, creatingValid, runningEventValid, resumingValid, waiterValid, waitingQueued, createdValid,
    queuedValid, queueEntries, queueFresh, queueSorted, freshContinuations, noStrandedWaiter, ownerUnique,
    lockedIffOwned⟩ := invariant
  obtain ⟨_, call, _, below, _, _⟩ := resumingValid task handle .releasing resuming
  have notResuming : ∀ other otherHandle context, other ≠ task →
      (tasks other).phase ≠ .resuming otherHandle context := by
    intro other otherHandle context different otherResuming
    exact different (unique other task (Or.inr (Or.inl (by simp [otherResuming, carriesHandoff]))) owner)
  have handleDiffers : ∀ other otherHandle, waiterHandle (tasks other).phase = some otherHandle →
      otherHandle ≠ handle := by
    intro other otherHandle attached equal; subst equal; exact unattached other attached
  have owners : ∀ other, ownsMutex (updateAt continuations handle .finished)
      (updateAt tasks task { tasks task with phase := .running (.resumed handle false .releasing) }) other ↔
      ownsMutex continuations tasks other := by
    intro other
    by_cases same : other = task
    · subst same
      simp only [iff_true_intro owner, iff_true]
      exact Or.inr (Or.inl (by simp [carriesHandoff]))
    · have sameTask : updateAt tasks task { tasks task with phase := .running (.resumed handle false .releasing) }
          other = tasks other := by simp [same]
      simp only [ownsMutex, holds, receivesHandoff, sameTask]
      constructor
      · rintro (holding | handoff | ⟨otherHandle, attached, otherCommitted⟩)
        · exact Or.inl holding
        · exact Or.inr (Or.inl handoff)
        · refine Or.inr (Or.inr ⟨otherHandle, attached, ?_⟩)
          simpa [updateAt_apply, handleDiffers other otherHandle attached] using otherCommitted
      · rintro (holding | handoff | ⟨otherHandle, attached, otherCommitted⟩)
        · exact Or.inl holding
        · exact Or.inr (Or.inl handoff)
        · refine Or.inr (Or.inr ⟨otherHandle, attached, ?_⟩)
          simpa [updateAt_apply, handleDiffers other otherHandle attached] using otherCommitted
  have updatedOwnerUnique : ∀ first second, ownsMutex (updateAt continuations handle .finished)
      (updateAt tasks task { tasks task with phase := .running (.resumed handle false .releasing) }) first →
      ownsMutex (updateAt continuations handle .finished)
      (updateAt tasks task { tasks task with phase := .running (.resumed handle false .releasing) }) second →
      first = second := by
    intro first second firstOwns secondOwns
    exact ownerUnique first second ((owners first).1 firstOwns) ((owners second).1 secondOwns)
  constructor
  · intro other message
    by_cases same : other = task
    · subst same; simp
    · simp [same, noTrap]
  · intro other context creating
    by_cases same : other = task
    · subst same; simp at creating
    · simp only [updateAt_apply, same, ↓reduceIte] at creating ⊢; exact creatingValid other context creating
  · intro other event running
    by_cases same : other = task
    · subst same
      simp only [updateAt_same, Phase.running.injEq] at running ⊢
      subst running
      exact ⟨rfl, call⟩
    · simp only [updateAt_apply, same, ↓reduceIte] at running ⊢; exact runningEventValid other event running
  · intro other otherHandle context otherResuming
    by_cases same : other = task
    · subst same; simp at otherResuming
    · simp only [updateAt_apply, same, ↓reduceIte] at otherResuming
      exact absurd otherResuming (notResuming other otherHandle context same)
  · intro other otherHandle attached
    by_cases same : other = task
    · subst same; simp [waiterHandle] at attached
    · simp only [updateAt_apply, same, ↓reduceIte] at attached; exact waiterValid other otherHandle attached
  · intro other otherHandle cancellable context outcome waiting
    by_cases same : other = task
    · subst same; simp at waiting
    · simp only [updateAt_apply, same, ↓reduceIte] at waiting
      exact waitingQueued other otherHandle cancellable context outcome waiting
  · intro other otherHandle context created
    by_cases same : other = task
    · subst same; simp at created
    · simp only [updateAt_apply, same, ↓reduceIte] at created
      have different := handleDiffers other otherHandle (by simp [created, waiterHandle])
      simp only [updateAt_apply, different, ↓reduceIte]
      exact createdValid other otherHandle context created
  · intro other otherHandle identifier attached identified
    by_cases same : other = task
    · subst same; simp [waiterHandle] at attached
    · simp only [updateAt_apply, same, ↓reduceIte] at attached identified ⊢
      have different := handleDiffers other otherHandle attached
      simp only [different, ↓reduceIte]
      exact queuedValid other otherHandle identifier attached identified
  · intro entry member
    obtain ⟨attached, identified⟩ := queueEntries entry member
    have notTask : creators entry.handle ≠ task := by
      intro equal; rw [equal, resuming] at attached; simp [waiterHandle] at attached
    simp only [updateAt_apply, notTask, ↓reduceIte]
    exact ⟨attached, identified⟩
  · exact queueFresh
  · exact queueSorted
  · intro otherHandle above
    have different : otherHandle ≠ handle := by omega
    simp only [updateAt_apply, different, ↓reduceIte]
    exact freshContinuations otherHandle above
  · exact noStrandedWaiter
  · exact updatedOwnerUnique
  · simp only [owners]; exact lockedIffOwned

/--
We use this helper to show that any task with both a `waiterHandle` and a `queuedIdentifier` is neither `isReleasing` nor `carriesHandoff`.
-/
theorem waiter_phase_not_releasing (phase : MutexPhase) (handle identifier : Nat)
    (attached : waiterHandle phase = some handle) (identified : queuedIdentifier phase = some identifier) :
    isReleasing phase = false ∧ carriesHandoff phase = false := by
  revert attached identified
  rcases phase with _ | event | _ | _ | _ | _ | _ <;>
    simp [waiterHandle, queuedIdentifier, isReleasing, carriesHandoff]
  cases event <;> simp

/--
We use this preservation lemma when `Step.resume` signals a handle whose waiter task is still attached, either with `delivered = true` or `delivered = false`.
-/
theorem invariant_resume_attached {state : State Nat} {continuations : Nat → MutexContinuation}
    {nextHandle : Nat} {creators : Nat → Nat} {tasks : Nat → MutexTask} (task waiter handle identifier : Nat)
    (continuation : MutexContinuation) (delivered : Bool) (value : MutexTask)
    (invariant : Invariant state continuations nextHandle creators tasks)
    (resuming : (tasks task).phase = .resuming handle .releasing)
    (attached : waiterHandle (tasks waiter).phase = some handle)
    (identified : queuedIdentifier (tasks waiter).phase = some identifier)
    (waiterPhase : value.phase = (tasks waiter).phase ∨
      ∃ cancellable context outcome, (tasks waiter).phase = .suspended handle cancellable context none ∧
        value.phase = .suspended handle cancellable context (some outcome))
    (sameCall : value.call = (tasks waiter).call) (sameCompleted : value.completed = (tasks waiter).completed)
    (consistent : waitConsistent waiter value.phase continuation = true)
    (committedIff : committed continuation = delivered) :
    Invariant state (updateAt continuations handle continuation) nextHandle creators
      (updateAt (updateAt tasks waiter value) task
        { tasks task with phase := .running (.resumed handle delivered .releasing) }) := by
  have owner : ownsMutex continuations tasks task := Or.inr (Or.inl (by simp [resuming, carriesHandoff]))
  have unique := invariant.ownerUnique
  have locked : state.isLocked = true := invariant.lockedIffOwned.2 ⟨task, owner⟩
  obtain ⟨noTrap, creatingValid, runningEventValid, resumingValid, waiterValid, waitingQueued, createdValid,
    queuedValid, queueEntries, queueFresh, queueSorted, freshContinuations, noStrandedWaiter, ownerUnique,
    lockedIffOwned⟩ := invariant
  obtain ⟨_, call, notQueued, below, _, _⟩ := resumingValid task handle .releasing resuming
  have creator := (waiterValid waiter handle attached).2
  have different : waiter ≠ task := by
    intro equal; rw [equal, resuming] at attached; simp [waiterHandle] at attached
  have newAttached : waiterHandle value.phase = some handle := by
    rcases waiterPhase with equal | ⟨_, _, _, old, new⟩
    · rw [equal]; exact attached
    · simp [new, waiterHandle]
  have newIdentified : queuedIdentifier value.phase = some identifier := by
    rcases waiterPhase with equal | ⟨oldCancellable, oldContext, _, old, new⟩
    · rw [equal]; exact identified
    · obtain ⟨oldIdentifier, queued⟩ :=
        waitingQueued waiter handle oldCancellable oldContext none (Or.inr old)
      subst queued
      rw [old] at identified
      simpa [new, queuedIdentifier] using identified
  have oldReleasing := waiter_phase_not_releasing _ _ _ attached identified
  have newReleasing := waiter_phase_not_releasing _ _ _ newAttached newIdentified
  have notResuming : ∀ other otherHandle context, other ≠ task →
      (tasks other).phase ≠ .resuming otherHandle context := by
    intro other otherHandle context otherDifferent otherResuming
    exact otherDifferent (unique other task (Or.inr (Or.inl (by simp [otherResuming, carriesHandoff]))) owner)
  have handleDiffers : ∀ other otherHandle, waiterHandle (tasks other).phase = some otherHandle →
      other ≠ waiter → otherHandle ≠ handle := by
    intro other otherHandle otherAttached otherDifferent equal
    subst equal
    exact otherDifferent ((waiterValid other _ otherAttached).2.symm.trans creator)
  have waiterNotOwner : ¬ownsMutex continuations tasks waiter := fun owns => different (unique _ _ owns owner)
  have taskEntry : updateAt (updateAt tasks waiter value) task
      { tasks task with phase := .running (.resumed handle delivered .releasing) } task =
      { tasks task with phase := .running (.resumed handle delivered .releasing) } := by simp
  have waiterEntry : updateAt (updateAt tasks waiter value) task
      { tasks task with phase := .running (.resumed handle delivered .releasing) } waiter = value := by
    simp [different]
  have otherEntry : ∀ other, other ≠ task → other ≠ waiter →
      updateAt (updateAt tasks waiter value) task
        { tasks task with phase := .running (.resumed handle delivered .releasing) } other = tasks other := by
    intro other notTask notWaiter; simp [notTask, notWaiter]
  have owners : ∀ other, ownsMutex (updateAt continuations handle continuation)
      (updateAt (updateAt tasks waiter value) task
        { tasks task with phase := .running (.resumed handle delivered .releasing) }) other ↔
      (if delivered then other = waiter else other = task) := by
    intro other
    by_cases isTask : other = task
    · subst isTask
      simp only [ownsMutex, holds, receivesHandoff, taskEntry, isReleasing, carriesHandoff, waiterHandle]
      cases delivered <;> simp [different.symm]
    · by_cases isWaiter : other = waiter
      · subst isWaiter
        simp only [ownsMutex, holds, receivesHandoff, waiterEntry, newReleasing.1, newReleasing.2,
          newAttached, sameCompleted, Option.some.injEq, exists_eq_left', updateAt_same, committedIff]
        have notHolding : ¬(holdsAfter (tasks other).completed = true ∧ isReleasing (tasks other).phase = false) :=
          fun holding => waiterNotOwner (Or.inl holding)
        rw [oldReleasing.1] at notHolding
        cases delivered <;> simp_all
      · simp only [ownsMutex, holds, receivesHandoff, otherEntry other isTask isWaiter]
        have notBefore : ¬ownsMutex continuations tasks other := fun owns => isTask (unique _ _ owns owner)
        simp only [isTask, isWaiter, ite_self, iff_false]
        intro owns
        apply notBefore
        simp only [ownsMutex, holds, receivesHandoff]
        rcases owns with holding | handoff | ⟨otherHandle, otherAttached, otherCommitted⟩
        · exact Or.inl holding
        · exact Or.inr (Or.inl handoff)
        · refine Or.inr (Or.inr ⟨otherHandle, otherAttached, ?_⟩)
          simpa [updateAt_apply, handleDiffers other otherHandle otherAttached isWaiter] using otherCommitted
  constructor
  · intro other message
    by_cases isTask : other = task
    · subst isTask; simp
    · by_cases isWaiter : other = waiter
      · subst isWaiter
        rw [waiterEntry]
        rcases waiterPhase with equal | ⟨_, _, _, _, new⟩
        · rw [equal]; exact noTrap other message
        · simp [new]
      · rw [otherEntry other isTask isWaiter]; exact noTrap other message
  · intro other context creating
    by_cases isTask : other = task
    · subst isTask; simp at creating
    · by_cases isWaiter : other = waiter
      · subst isWaiter
        rw [waiterEntry] at creating ⊢
        rcases waiterPhase with equal | ⟨_, _, _, _, new⟩
        · rw [equal] at creating; rw [sameCall]; exact creatingValid other context creating
        · simp [new] at creating
      · rw [otherEntry other isTask isWaiter] at creating ⊢; exact creatingValid other context creating
  · intro other event running
    by_cases isTask : other = task
    · subst isTask
      rw [taskEntry] at running ⊢
      simp only [Phase.running.injEq] at running
      subst running
      exact ⟨rfl, call⟩
    · by_cases isWaiter : other = waiter
      · subst isWaiter
        rw [waiterEntry] at running ⊢
        rcases waiterPhase with equal | ⟨_, _, _, _, new⟩
        · rw [equal] at running
          have valid := runningEventValid other event running
          cases event <;> simp only [runningValid, sameCall, sameCompleted] at valid ⊢ <;> exact valid
        · simp [new] at running
      · rw [otherEntry other isTask isWaiter] at running ⊢; exact runningEventValid other event running
  · intro other otherHandle context otherResuming
    by_cases isTask : other = task
    · subst isTask; rw [taskEntry] at otherResuming; simp at otherResuming
    · by_cases isWaiter : other = waiter
      · subst isWaiter
        rw [waiterEntry] at otherResuming
        rcases waiterPhase with equal | ⟨_, _, _, _, new⟩
        · rw [equal] at otherResuming; exact absurd otherResuming (notResuming other otherHandle context isTask)
        · simp [new] at otherResuming
      · rw [otherEntry other isTask isWaiter] at otherResuming
        exact absurd otherResuming (notResuming other otherHandle context isTask)
  · intro other otherHandle otherAttached
    by_cases isTask : other = task
    · subst isTask; rw [taskEntry] at otherAttached; simp [waiterHandle] at otherAttached
    · by_cases isWaiter : other = waiter
      · subst isWaiter
        rw [waiterEntry, newAttached] at otherAttached
        cases otherAttached
        exact ⟨below, creator⟩
      · rw [otherEntry other isTask isWaiter] at otherAttached; exact waiterValid other otherHandle otherAttached
  · intro other otherHandle cancellable context outcome waiting
    by_cases isTask : other = task
    · subst isTask; rw [taskEntry] at waiting; simp at waiting
    · by_cases isWaiter : other = waiter
      · subst isWaiter
        rw [waiterEntry] at waiting
        rcases waiterPhase with equal | ⟨oldCancellable, oldContext, oldOutcome, old, new⟩
        · rw [equal] at waiting; exact waitingQueued other otherHandle cancellable context outcome waiting
        · rw [new] at waiting
          rcases waiting with waiting | waiting
          · cases waiting
          · cases waiting
            exact waitingQueued other _ _ _ none (Or.inr old)
      · rw [otherEntry other isTask isWaiter] at waiting
        exact waitingQueued other otherHandle cancellable context outcome waiting
  · intro other otherHandle context created
    by_cases isTask : other = task
    · subst isTask; rw [taskEntry] at created; simp at created
    · by_cases isWaiter : other = waiter
      · subst isWaiter
        rw [waiterEntry] at created
        rw [created] at newIdentified; simp [queuedIdentifier] at newIdentified
      · rw [otherEntry other isTask isWaiter] at created
        have otherDifferent := handleDiffers other otherHandle (by simp [created, waiterHandle]) isWaiter
        simp only [updateAt_apply, otherDifferent, ↓reduceIte]
        exact createdValid other otherHandle context created
  · intro other otherHandle otherIdentifier otherAttached otherIdentified
    by_cases isTask : other = task
    · subst isTask; rw [taskEntry] at otherAttached; simp [waiterHandle] at otherAttached
    · by_cases isWaiter : other = waiter
      · subst isWaiter
        rw [waiterEntry, newAttached] at otherAttached
        rw [waiterEntry, newIdentified] at otherIdentified
        cases otherAttached
        cases otherIdentified
        rw [waiterEntry]
        obtain ⟨one, two, _, four, _⟩ := queuedValid other _ _ attached identified
        refine ⟨one, by simpa [sameCall] using two, by simpa using consistent, four, ?_⟩
        intro queued; exact absurd queued notQueued
      · rw [otherEntry other isTask isWaiter] at otherAttached otherIdentified ⊢
        have otherDifferent := handleDiffers other otherHandle otherAttached isWaiter
        simp only [updateAt_apply, otherDifferent, ↓reduceIte]
        exact queuedValid other otherHandle otherIdentifier otherAttached otherIdentified
  · intro entry member
    obtain ⟨entryAttached, entryIdentified⟩ := queueEntries entry member
    have notTask : creators entry.handle ≠ task := by
      intro equal; rw [equal, resuming] at entryAttached; simp [waiterHandle] at entryAttached
    have notWaiter : creators entry.handle ≠ waiter := by
      intro equal
      rw [equal, attached] at entryAttached
      exact notQueued ⟨entry, member, (Option.some.inj entryAttached).symm⟩
    rw [otherEntry _ notTask notWaiter]
    exact ⟨entryAttached, entryIdentified⟩
  · exact queueFresh
  · exact queueSorted
  · intro otherHandle above
    have otherDifferent : otherHandle ≠ handle := by omega
    simp only [updateAt_apply, otherDifferent, ↓reduceIte]
    exact freshContinuations otherHandle above
  · exact noStrandedWaiter
  · intro first second firstOwns secondOwns
    rw [owners] at firstOwns secondOwns
    cases delivered <;> simp only [Bool.false_eq_true, ↓reduceIte] at firstOwns secondOwns <;>
      rw [firstOwns, secondOwns]
  · simp only [owners, locked, true_iff]
    cases delivered
    · exact ⟨task, by simp⟩
    · exact ⟨waiter, by simp⟩

/--
We use this helper to deduce that any attached waiter whose continuation is not `.idle` already has a `queuedIdentifier`.
-/
theorem identifier_of_attached {state : State Nat} {continuations : Nat → MutexContinuation}
    {nextHandle : Nat} {creators : Nat → Nat} {tasks : Nat → MutexTask}
    (invariant : Invariant state continuations nextHandle creators tasks) (waiter handle : Nat)
    (attached : waiterHandle (tasks waiter).phase = some handle) (notIdle : continuations handle ≠ .idle) :
    ∃ identifier, queuedIdentifier (tasks waiter).phase = some identifier := by
  cases phase : (tasks waiter).phase with
  | running event =>
    cases event with
    | created createdHandle context =>
      rw [phase] at attached
      simp [waiterHandle] at attached
      subst attached
      exact absurd (invariant.createdValid waiter _ context phase).1 notIdle
    | waited waitedHandle outcome context =>
      obtain ⟨identifier, queued⟩ := invariant.runningEventValid waiter _ phase
      subst queued
      exact ⟨identifier, rfl⟩
    | _ => rw [phase] at attached; simp [waiterHandle] at attached
  | entering enteringHandle cancellable context =>
    obtain ⟨identifier, queued⟩ := invariant.waitingQueued waiter _ _ _ none (Or.inl phase)
    subst queued
    exact ⟨identifier, rfl⟩
  | suspended suspendedHandle cancellable context outcome =>
    obtain ⟨identifier, queued⟩ := invariant.waitingQueued waiter _ _ _ outcome (Or.inr phase)
    subst queued
    exact ⟨identifier, rfl⟩
  | _ => rw [phase] at attached; simp [waiterHandle] at attached

/--
We use this helper to show that when a `.thrown` continuation transitions to `.finished`, a consistent waiter phase stays `waitConsistent`.
-/
theorem refusedWait_of_thrown (waiter : Nat) (phase : MutexPhase)
    (consistent : waitConsistent waiter phase .thrown = true) : waitConsistent waiter phase .finished = true := by
  unfold waitConsistent pendingWait grantedWait refusedWait at *
  split at consistent <;> simp_all

/--
We use this preservation lemma to prove that `Step.resume` keeps `SystemInvariant` across `.idle`, `.waiting`, `.cancelled`, and `.thrown` continuations.
-/
theorem invariant_resume (system : MutexSystem) (task handle : Nat) (context : Context Nat)
    (invariant : SystemInvariant system) (resuming : (system.tasks task).phase = .resuming handle context) :
    SystemInvariant (system.afterResume component task handle context) := by
  obtain ⟨releasing, call, notQueued, below, pending, waiterOrThrown⟩ :=
    invariant.resumingValid task handle context resuming
  subst releasing
  have notAttachedTask : waiterHandle (system.tasks task).phase = none := by simp [resuming, waiterHandle]
  have waiterFacts : ∀ waiter, waiterHandle (system.tasks waiter).phase = some handle →
      system.continuations handle ≠ .idle ∨ True →
      waiter ≠ task ∧ ∃ identifier, queuedIdentifier (system.tasks waiter).phase = some identifier ∧
        waitConsistent waiter (system.tasks waiter).phase (system.continuations handle) = true := by
    intro waiter attached _
    have creator := (invariant.waiterValid waiter handle attached).2
    refine ⟨?_, ?_⟩
    · intro equal; rw [equal, notAttachedTask] at attached; cases attached
    · have identifiedSome : ∃ identifier, queuedIdentifier (system.tasks waiter).phase = some identifier := by
        rcases waiterOrThrown with thrown | ⟨_, identifiedSome⟩
        · exact identifier_of_attached invariant waiter handle attached (by simp [thrown])
        · rw [creator] at identifiedSome
          exact Option.isSome_iff_exists.1 identifiedSome
      obtain ⟨identifier, identified⟩ := identifiedSome
      exact ⟨identifier, identified, (invariant.queuedValid waiter handle identifier attached identified).2.2.1⟩
  have creatorAttached : system.continuations handle ≠ .thrown →
      waiterHandle (system.tasks (system.creators handle)).phase = some handle := by
    intro notThrown
    rcases waiterOrThrown with thrown | ⟨attached, _⟩
    · exact absurd thrown notThrown
    · exact attached
  unfold SystemInvariant at invariant ⊢
  unfold System.afterResume System.signal System.settle System.setTask
  cases continuation : system.continuations handle with
  | idle =>
    have attached := creatorAttached (by simp [continuation])
    obtain ⟨different, identifier, identified, consistent⟩ := waiterFacts _ attached (Or.inr trivial)
    rw [continuation] at consistent
    have result := invariant_resume_attached task (system.creators handle) handle identifier (.resumed ())
      true (system.tasks (system.creators handle)) invariant resuming attached identified (Or.inl rfl) rfl rfl
      (by
        unfold waitConsistent pendingWait grantedWait refusedWait at consistent ⊢
        split at consistent <;> simp_all)
      rfl
    simp only [updateAt_self] at result
    simp [CancellableContinuation.transition, rawResumption, CancellableContinuation.Action.reportsDelivered, component]
    exact result
  | waiting raw =>
    have attached := creatorAttached (by simp [continuation])
    obtain ⟨different, identifier, identified, consistent⟩ := waiterFacts _ attached (Or.inr trivial)
    rw [continuation] at consistent
    obtain ⟨cancellable, waitContext, phase, rawEqual⟩ : ∃ cancellable waitContext,
        (system.tasks (system.creators handle)).phase = .suspended handle cancellable waitContext none ∧
        raw = system.creators handle := by
      revert attached consistent
      cases (system.tasks (system.creators handle)).phase with
      | suspended suspendedHandle cancellable waitContext outcome =>
        intro attached consistent
        simp [waiterHandle] at attached
        subst attached
        cases outcome with
        | none =>
          simp [waitConsistent, pendingWait, grantedWait, refusedWait] at consistent
          exact ⟨cancellable, waitContext, rfl, consistent⟩
        | some value => cases value <;> simp [waitConsistent, pendingWait, grantedWait, refusedWait] at consistent
      | running event =>
        intro attached consistent
        cases event <;> simp [waiterHandle, waitConsistent, pendingWait, grantedWait, refusedWait] at attached consistent
      | _ => intro attached consistent; simp [waiterHandle, waitConsistent, pendingWait, grantedWait, refusedWait] at attached consistent
    subst rawEqual
    have result := invariant_resume_attached task (system.creators handle) handle identifier .delivered
      true { system.tasks (system.creators handle) with phase := .suspended handle cancellable waitContext (some .resumed) }
      invariant resuming attached identified (Or.inr ⟨cancellable, waitContext, .resumed, phase, rfl⟩) rfl rfl
      (by simp [waitConsistent, pendingWait, grantedWait])
      rfl
    simp [CancellableContinuation.transition, rawResumption, Phase.receive, phase,
      CancellableContinuation.Action.reportsDelivered, component, different.symm]
    exact result
  | cancelled =>
    have attached := creatorAttached (by simp [continuation])
    obtain ⟨different, identifier, identified, consistent⟩ := waiterFacts _ attached (Or.inr trivial)
    rw [continuation] at consistent
    have result := invariant_resume_attached task (system.creators handle) handle identifier .refused
      false (system.tasks (system.creators handle)) invariant resuming attached identified (Or.inl rfl) rfl rfl
      (by
        unfold waitConsistent pendingWait grantedWait refusedWait at consistent ⊢
        split at consistent <;> simp_all)
      rfl
    simp only [updateAt_self] at result
    simp [CancellableContinuation.transition, rawResumption,
      CancellableContinuation.Action.reportsDelivered, component]
    exact result
  | thrown =>
    by_cases attached : waiterHandle (system.tasks (system.creators handle)).phase = some handle
    · obtain ⟨different, identifier, identified, consistent⟩ := waiterFacts _ attached (Or.inr trivial)
      rw [continuation] at consistent
      have result := invariant_resume_attached task (system.creators handle) handle identifier .finished
        false (system.tasks (system.creators handle)) invariant resuming attached identified (Or.inl rfl) rfl rfl
        (refusedWait_of_thrown _ _ consistent) rfl
      simp only [updateAt_self] at result
      simp [CancellableContinuation.transition, rawResumption,
        CancellableContinuation.Action.reportsDelivered, component]
      exact result
    · have unattached : ∀ other, waiterHandle (system.tasks other).phase ≠ some handle := by
        intro other otherAttached
        have creator := (invariant.waiterValid other handle otherAttached).2
        rw [creator] at attached
        exact attached otherAttached
      have result := invariant_resume_unattached task handle invariant resuming continuation unattached
      simp [CancellableContinuation.transition, rawResumption,
        CancellableContinuation.Action.reportsDelivered, component]
      exact result
  | resumed value => simp [continuation, pendingContinuation] at pending
  | delivered => simp [continuation, pendingContinuation] at pending
  | refused => simp [continuation, pendingContinuation] at pending
  | finished => simp [continuation, pendingContinuation] at pending

/--
Under the client protocol `permitted`, every reachable state of `AsyncMutex` satisfies `SystemInvariant`.
-/
theorem invariant_holds {system : MutexSystem} (reachable : Reachable system) : SystemInvariant system := by
  induction reachable with
  | initial => exact invariant_initial
  | @step system next _ step invariant =>
    cases step with
    | start task event idle allowed => exact invariant_start system task event invariant idle allowed
    | transition task event running => exact invariant_transition system task event invariant running
    | create task context creating => exact invariant_create system task context invariant creating
    | wait task handle cancellable context entering =>
      exact invariant_wait system task handle cancellable context invariant entering
    | resume task handle context resuming => exact invariant_resume system task handle context invariant resuming
    | cancelTask task => exact invariant_cancel_task system task invariant
    | cancel task handle context outcome _ _ waiting =>
      exact invariant_cancel system task handle context outcome invariant waiting
    | wake task handle cancellable context outcome woken =>
      exact invariant_wake system task handle cancellable context outcome invariant woken

/--
We use this helper to extend a `Reachable` witness across one `Step`.
-/
theorem reachable_after_step {system next : MutexSystem} (reachable : Reachable system)
    (step : Step component permitted system next) : Reachable next :=
  LockedStateMachine.Reachable.step reachable step

/--
When all tasks obey the client protocol `permitted`, at most one task holds the mutex in any reachable state.

For a Swift caller, this guarantees mutual exclusion across concurrent `lock()`, `lockUnlessCancelled()`, and `tryLock()` calls.
-/
theorem mutual_exclusion {system : MutexSystem} (reachable : Reachable system) (first second : Nat)
    (firstHolds : holds system.tasks first) (secondHolds : holds system.tasks second) : first = second :=
  (invariant_holds reachable).ownerUnique first second (Or.inl firstHolds) (Or.inl secondHolds)

/--
When all tasks obey `permitted`, at most one task owns the mutex token (whether it holds the lock, carries a handoff, or receives a handoff).
-/
theorem at_most_one_owner {system : MutexSystem} (reachable : Reachable system) (first second : Nat)
    (firstOwns : ownsMutex system.continuations system.tasks first)
    (secondOwns : ownsMutex system.continuations system.tasks second) : first = second :=
  (invariant_holds reachable).ownerUnique first second firstOwns secondOwns

/--
Under `permitted`, the mutex is locked (`isLocked = true`) if and only if some task holds the mutex or owns an in-flight handoff.

For a Swift engineer, this proves that the mutex never leaks into a permanently locked state with no owner.
-/
theorem locked_exactly_when_held_or_handoff_in_flight {system : MutexSystem} (reachable : Reachable system) :
    system.component.isLocked = true ↔
      ∃ task, holds system.tasks task ∨ carriesHandoff (system.tasks task).phase = true ∨
        receivesHandoff system.continuations system.tasks task :=
  (invariant_holds reachable).lockedIffOwned

/--
Under `permitted`, whenever `isLocked` is `false`, the waiter queue `waiters` is empty.

For a Swift caller, this proves that `unlock()` never leaves a waiter stranded in the queue while the mutex appears unlocked.
-/
theorem unlocked_mutex_has_no_waiters {system : MutexSystem} (reachable : Reachable system)
    (unlocked : system.component.isLocked = false) : system.component.waiters = [] :=
  (invariant_holds reachable).noStrandedWaiter unlocked

/--
We use this helper to classify every `pendingWait` pair into `.entering` (`.idle`/`.cancelled`), `.suspended ... none` (`.waiting`), or `.thrown`.
-/
theorem pending_wait_shape (task handle identifier : Nat) (phase : MutexPhase)
    (continuation : MutexContinuation)
    (attached : waiterHandle phase = some handle) (identified : queuedIdentifier phase = some identifier)
    (pending : pendingWait task phase continuation = true) :
    ∃ cancellable,
      (phase = .entering handle cancellable (.queued identifier) ∧
          (continuation = .idle ∨ continuation = .cancelled)) ∨
        (phase = .suspended handle cancellable (.queued identifier) none ∧ continuation = .waiting task) ∨
        continuation = .thrown := by
  unfold pendingWait at pending
  split at pending
  · rename_i enteringHandle cancellable context
    cases context <;> simp_all [waiterHandle, queuedIdentifier]
  · rename_i enteringHandle cancellable context
    cases context <;> simp_all [waiterHandle, queuedIdentifier]
  · rename_i suspendedHandle cancellable context raw
    cases context <;> simp_all [waiterHandle, queuedIdentifier]
  · exact ⟨false, Or.inr (Or.inr rfl)⟩
  · exact ⟨false, Or.inr (Or.inr rfl)⟩
  · cases pending

/--
Under `permitted`, every entry in `waiters` belongs to a waiter that is `.entering`, `.suspended` on `.waiting task`, or already `.thrown` by cancellation.
-/
theorem queued_waiter_is_suspended_or_cancelling {system : MutexSystem} (reachable : Reachable system)
    (waiter : Waiter Nat) (member : waiter ∈ system.component.waiters) :
    ∃ task cancellable,
      ((system.tasks task).phase = .entering waiter.handle cancellable (.queued waiter.identifier) ∧
          (system.continuations waiter.handle = .idle ∨ system.continuations waiter.handle = .cancelled)) ∨
        ((system.tasks task).phase = .suspended waiter.handle cancellable (.queued waiter.identifier) none ∧
          system.continuations waiter.handle = .waiting task) ∨
        system.continuations waiter.handle = .thrown := by
  have invariant := invariant_holds reachable
  obtain ⟨attached, identified⟩ := invariant.queueEntries waiter member
  obtain ⟨_, _, _, _, entryQueued⟩ := invariant.queuedValid _ _ _ attached identified
  obtain ⟨_, pending⟩ := entryQueued ⟨waiter, member, rfl⟩
  exact ⟨_, pending_wait_shape _ _ _ _ _ attached identified pending⟩

/--
Under `permitted`, waiter identifiers in `waiters` are strictly ordered from the oldest waiter at the head to the newest at the tail.
-/
theorem queue_identifiers_increase_from_oldest {system : MutexSystem} (reachable : Reachable system) :
    system.component.waiters.Pairwise (fun older newer => older.identifier < newer.identifier) :=
  (invariant_holds reachable).queueSorted

/--
Under `permitted`, no two entries in `waiters` share the same waiter identifier.
-/
theorem queue_has_no_duplicate_identifier {system : MutexSystem} (reachable : Reachable system) :
    (system.component.waiters.map Waiter.identifier).Nodup := by
  have sorted := queue_identifiers_increase_from_oldest reachable
  rw [List.Nodup, List.pairwise_map]
  exact sorted.imp (fun less => Nat.ne_of_lt less)

/--
Under `permitted`, every queued waiter has an identifier strictly less than `nextIdentifier`, so any new waiter receives a strictly larger identifier.
-/
theorem new_waiter_gets_largest_identifier {system : MutexSystem} (reachable : Reachable system) :
    ∀ waiter ∈ system.component.waiters, waiter.identifier < system.component.nextIdentifier :=
  (invariant_holds reachable).queueFresh

/--
In every reachable state of `AsyncMutex`, the driver resumes the raw continuation of each handle at most once.
-/
theorem raw_continuation_resumed_at_most_once {system : MutexSystem} (reachable : Reachable system)
    (handle : Nat) : system.rawResumes handle ≤ 1 :=
  LockedStateMachine.raw_continuation_resumed_at_most_once_per_handle reachable handle

/--
When all tasks obey the client protocol `permitted`, no task ever enters a `.trapped` phase.

For a Swift caller, this guarantees that `AsyncMutex` never hits `preconditionFailure` as long as only the lock owner calls `unlock()`.
-/
theorem no_task_traps {system : MutexSystem} (reachable : Reachable system) (task : Nat) (message : String) :
    (system.tasks task).phase ≠ .trapped message :=
  (invariant_holds reachable).noTrap task message

/--
Under `permitted`, whenever a task runs `AsyncMutex.transition`, the returned action is never `.trap`.
-/
theorem transition_never_traps {system : MutexSystem} (reachable : Reachable system) (task : Nat)
    (event : Event Nat) (running : (system.tasks task).phase = .running event) (message : String) :
    (transition system.component event).1 ≠ .trap message := by
  intro trapped
  have next := reachable_after_step reachable (Step.transition system task event running)
  apply no_task_traps next task message
  simp [System.setTask, component, trapped, Task.perform]

/--
Under `permitted`, whenever a waiter enters `CancellableContinuation.wait`, the continuation never returns `.trap`.
-/
theorem continuation_wait_never_misused {system : MutexSystem} (reachable : Reachable system)
    (task handle : Nat) (cancellable : Bool) (context : Context Nat)
    (entering : (system.tasks task).phase = .entering handle cancellable context) (message : String) :
    (CancellableContinuation.transition (system.continuations handle) (.wait task)).1 ≠ .trap message := by
  intro trapped
  have next := reachable_after_step reachable (Step.wait system task handle cancellable context entering)
  apply no_task_traps next task message
  simp [System.afterWait, System.signal, System.settle, System.setTask, trapped, rawResumption]

/--
Under `permitted`, whenever an unlocker calls `CancellableContinuation.resume`, the continuation never returns `.trap`.
-/
theorem continuation_resume_never_misused {system : MutexSystem} (reachable : Reachable system)
    (task handle : Nat) (context : Context Nat)
    (resuming : (system.tasks task).phase = .resuming handle context) (message : String) :
    (CancellableContinuation.transition (system.continuations handle) (.resume ())).1 ≠ .trap message := by
  intro trapped
  have next := reachable_after_step reachable (Step.resume system task handle context resuming)
  apply no_task_traps next task message
  simp [System.afterResume, System.signal, System.settle, System.setTask, trapped, rawResumption]

/--
Under `permitted`, whenever a task is about to execute `.unlock`, the mutex flag `isLocked` is guaranteed to be `true`.
-/
theorem unlock_precondition_holds {system : MutexSystem} (reachable : Reachable system) (task : Nat)
    (running : (system.tasks task).phase = .running .unlock) : system.component.isLocked = true := by
  have invariant := invariant_holds reachable
  have valid := invariant.runningEventValid task .unlock running
  exact invariant.lockedIffOwned.2 ⟨task, Or.inl ⟨valid.2, by simp [running, isReleasing]⟩⟩

/--
When the mutex is locked and `waiters` is `oldest :: others`, `.unlock` pops `oldest` first (FIFO order) and returns `.resume oldest.handle .releasing`.
-/
theorem unlock_resumes_oldest_waiter (state : State Nat) (oldest : Waiter Nat) (others : List (Waiter Nat))
    (locked : state.isLocked = true) (queue : state.waiters = oldest :: others) :
    transition state .unlock = (.resume oldest.handle .releasing, { state with waiters := others }) := by
  simp [transition, locked, release, queue]

/--
When the mutex is locked and `waiters` is empty, the state machine clears `isLocked` and completes `.unlock` with `true`.
-/
theorem unlock_without_waiters_unlocks (state : State Nat) (locked : state.isLocked = true)
    (queue : state.waiters = []) :
    transition state .unlock = (.complete true, { state with isLocked := false }) := by
  simp [transition, locked, release, queue]

/--
If a caller violates the client protocol and sends `.unlock` while `isLocked` is `false`, the state machine traps immediately.
-/
theorem unlock_while_unlocked_traps (state : State Nat) (unlocked : state.isLocked = false) :
    transition state .unlock = (.trap "AsyncMutex.unlock() called while the mutex is not locked.", state) := by
  simp [transition, unlocked]

/--
When the mutex is locked, `.created` appends the new waiter at the tail of `waiters` with `nextIdentifier` and increments `nextIdentifier`.
-/
theorem waiter_joins_at_the_end (state : State Nat) (handle : Nat) (cancellable : Bool)
    (locked : state.isLocked = true) :
    transition state (.created handle (.acquiring cancellable)) =
      (.wait handle cancellable (.queued state.nextIdentifier),
        { state with
          waiters := state.waiters ++ [⟨state.nextIdentifier, handle⟩]
          nextIdentifier := state.nextIdentifier + 1 }) := by
  simp [transition, enqueue, locked]

/--
Under `permitted`, while any handoff is in flight (`carriesHandoff` or `receivesHandoff`), the mutex stays locked so no barger can steal the lock.

Because the mutex stays locked, the state machine returns `false` on `tryLock`, allocates a waiter on `lock`, and queues at the tail on `created`.
-/
theorem handoff_keeps_mutex_locked {system : MutexSystem} (reachable : Reachable system) (task : Nat)
    (inFlight : carriesHandoff (system.tasks task).phase = true ∨
      receivesHandoff system.continuations system.tasks task) :
    system.component.isLocked = true ∧
      transition system.component .tryLock = (.complete false, system.component) ∧
      (∀ cancellable, transition system.component (.lock cancellable) =
        (.create (.acquiring cancellable), system.component)) ∧
      (∀ handle cancellable, (transition system.component (.created handle (.acquiring cancellable))).1 =
        .wait handle cancellable (.queued system.component.nextIdentifier)) := by
  have locked : system.component.isLocked = true :=
    (locked_exactly_when_held_or_handoff_in_flight reachable).2 ⟨task, Or.inr inFlight⟩
  refine ⟨locked, ?_, ?_, ?_⟩
  · simp [transition, locked]
  · intro cancellable; simp [transition, locked]
  · intro handle cancellable; simp [transition, enqueue, locked]

/--
We use this helper to narrow any consistent waiter with a `committed` continuation to the three exact `grantedWait` phase-continuation pairs.
-/
theorem granted_wait_shape (task handle identifier : Nat) (phase : MutexPhase)
    (continuation : MutexContinuation)
    (attached : waiterHandle phase = some handle) (identified : queuedIdentifier phase = some identifier)
    (consistent : waitConsistent task phase continuation = true) (isCommitted : committed continuation = true) :
    ∃ cancellable,
      (phase = .entering handle cancellable (.queued identifier) ∧ continuation = .resumed ()) ∨
        (phase = .suspended handle cancellable (.queued identifier) (some .resumed) ∧
          continuation = .delivered) ∨
        (phase = .running (.waited handle .resumed (.queued identifier)) ∧ continuation = .delivered) := by
  have granted : grantedWait phase continuation = true := by
    unfold waitConsistent at consistent
    cases pending : pendingWait task phase continuation
    · cases refused : refusedWait phase continuation
      · simpa [pending, refused] using consistent
      · unfold refusedWait at refused
        split at refused <;> simp_all [committed]
    · unfold pendingWait at pending
      split at pending <;> simp_all [committed]
  unfold grantedWait at granted
  split at granted
  · rename_i enteringHandle cancellable context value
    cases context <;> simp_all [waiterHandle, queuedIdentifier]
  · rename_i suspendedHandle cancellable context
    cases context <;> simp_all [waiterHandle, queuedIdentifier]
  · rename_i waitedHandle context
    cases context <;> simp_all [waiterHandle, queuedIdentifier]
  · cases granted

/--
Under `permitted`, every task that satisfies `receivesHandoff` is in one of the three exact granted-wait shapes.
-/
theorem granted_waiter_state {system : MutexSystem} (reachable : Reachable system) (task : Nat)
    (granted : receivesHandoff system.continuations system.tasks task) :
    ∃ handle cancellable identifier,
      ((system.tasks task).phase = .entering handle cancellable (.queued identifier) ∧
          system.continuations handle = .resumed ()) ∨
        ((system.tasks task).phase = .suspended handle cancellable (.queued identifier) (some .resumed) ∧
          system.continuations handle = .delivered) ∨
        ((system.tasks task).phase = .running (.waited handle .resumed (.queued identifier)) ∧
          system.continuations handle = .delivered) := by
  have invariant := invariant_holds reachable
  obtain ⟨handle, attached, isCommitted⟩ := granted
  have notIdle : system.continuations handle ≠ .idle := by
    intro idle; rw [idle] at isCommitted; simp [committed] at isCommitted
  obtain ⟨identifier, identified⟩ := identifier_of_attached invariant task handle attached notIdle
  obtain ⟨_, _, consistent, _, _⟩ := invariant.queuedValid task handle identifier attached identified
  obtain ⟨cancellable, shape⟩ := granted_wait_shape _ _ _ _ _ attached identified consistent isCommitted
  exact ⟨handle, cancellable, identifier, shape⟩

/--
Once a continuation is in `.resumed` or `.delivered`, a `.cancel` event returns `.nothing` and leaves the committed state unchanged.
-/
theorem grant_survives_cancellation (value : Unit) :
    CancellableContinuation.transition (.resumed value : MutexContinuation) .cancel = (.nothing, .resumed value) ∧
      CancellableContinuation.transition (.delivered : MutexContinuation) .cancel = (.nothing, .delivered) :=
  ⟨rfl, rfl⟩

/--
When a waiter calls `wait` on a continuation already in `.resumed ()`, the shell immediately returns `()` and enters `.delivered`.
-/
theorem granted_wait_returns (raw : Nat) :
    CancellableContinuation.transition (.resumed () : MutexContinuation) (.wait raw) =
      (.resume (.returning raw ()), .delivered) := rfl

/--
When a granted waiter feeds `.waited _ .resumed (.queued _)` back to `transition`, the mutex completes the lock call with `true`.
-/
theorem granted_waiter_completes_with_success (state : State Nat) (handle identifier : Nat) :
    transition state (.waited handle .resumed (.queued identifier)) = (.complete true, state) := rfl

/--
Once `cancelWon` is `true` on a continuation, no event can move it to a committed state and `cancelWon` stays `true`.
-/
theorem cancelled_continuation_is_never_granted (continuation : MutexContinuation)
    (event : CancellableContinuation.Event Nat Unit) (won : continuation.cancelWon = true) :
    (CancellableContinuation.transition continuation event).2.committed = false ∧
      (CancellableContinuation.transition continuation event).2.cancelWon = true := by
  cases continuation <;> cases event <;>
    simp_all [CancellableContinuation.State.cancelWon, CancellableContinuation.transition,
      CancellableContinuation.State.committed]

/--
When a canceled waiter feeds `.waited _ .cancelled (.queued _)` back to `transition`, the state machine returns `.fail .cancelled`.
-/
theorem cancelled_waiter_fails (state : State Nat) (handle identifier : Nat) :
    (transition state (.waited handle .cancelled (.queued identifier))).1 = .fail .cancelled := rfl

/--
When a popped waiter refused the handoff (`.resumed _ false .releasing`), the state machine calls `release` to resume the next oldest waiter or unlock if none remain.
-/
theorem refused_handoff_passes_on (state : State Nat) (handle : Nat) :
    transition state (.resumed handle false .releasing) = release state ∧
      (state.waiters = [] → release state = (.complete true, { state with isLocked := false })) ∧
      (∀ oldest others, state.waiters = oldest :: others →
        release state = (.resume oldest.handle .releasing, { state with waiters := others })) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro empty; simp [release, empty]
  · intro oldest others queue; simp [release, queue]

/--
We use this list helper to prove that when waiter identifiers are unique, `List.filter` on `before ++ removed :: after` drops `removed` and yields `before ++ after`.
-/
theorem filter_removes_exactly_one (before after : List (Waiter Nat)) (removed : Waiter Nat)
    (unique : ((before ++ removed :: after).map Waiter.identifier).Nodup) :
    List.filter (fun waiter => !(waiter.identifier == removed.identifier)) (before ++ removed :: after) =
      before ++ after := by
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_map,
    List.mem_cons] at unique
  rw [List.filter_append, List.filter_cons]
  have keepBefore : List.filter (fun waiter => !(waiter.identifier == removed.identifier)) before = before := by
    rw [List.filter_eq_self]
    intro waiter member
    have := unique.2.2 waiter.identifier ⟨waiter, member, rfl⟩ removed.identifier (Or.inl rfl)
    simpa using this
  have keepAfter : List.filter (fun waiter => !(waiter.identifier == removed.identifier)) after = after := by
    rw [List.filter_eq_self]
    intro waiter member
    have := unique.2.1.1
    simp only [not_exists, not_and] at this
    simpa using fun equal => this waiter member equal
  simp [keepBefore, keepAfter]

/--
Under `permitted`, when a canceled waiter runs `.waited _ .cancelled`, the state machine removes only that waiter and keeps every other waiter in exact FIFO order.
-/
theorem cancellation_removes_exactly_that_waiter {system : MutexSystem} (reachable : Reachable system)
    (before after : List (Waiter Nat)) (removed : Waiter Nat)
    (queue : system.component.waiters = before ++ removed :: after) :
    (transition system.component (.waited removed.handle .cancelled (.queued removed.identifier))).2.waiters =
      before ++ after := by
  have unique := queue_has_no_duplicate_identifier reachable
  rw [queue] at unique
  simp only [transition, queue]
  exact filter_removes_exactly_one before after removed unique

/--
We use this frame lemma to show that `System.signal` on `handle` leaves every other continuation unchanged.
-/
theorem signal_keeps_other_continuation (system : MutexSystem) (handle other : Nat)
    (event : CancellableContinuation.Event Nat Unit) (different : other ≠ handle) :
    (system.signal handle event).2.continuations other = system.continuations other := by
  unfold System.signal
  split <;> simp [different]

/--
We use this frame lemma to show that `System.signal` leaves `task` unchanged when the action does not resume `task` as a raw waiter.
-/
theorem signal_keeps_other_task (system : MutexSystem) (handle task : Nat)
    (event : CancellableContinuation.Event Nat Unit)
    (notRaw : ∀ outcome, rawResumption (CancellableContinuation.transition (system.continuations handle) event).1 ≠
      some (task, outcome)) :
    (system.signal handle event).2.tasks task = system.tasks task := by
  unfold System.signal
  split
  · rfl
  · rename_i raw outcome found
    have different : task ≠ raw := by
      intro equal; subst equal; exact notRaw outcome found
    simp [different]

/--
We use this frame lemma to show that `System.settle` for `actor` leaves every other `task` and all `continuations` unchanged.
-/
theorem settle_keeps_other_task (system : MutexSystem) (actor task : Nat)
    (action : CancellableContinuation.Action Nat Unit) (phase : MutexPhase) (different : task ≠ actor) :
    (system.settle actor action phase).tasks task = system.tasks task ∧
      (system.settle actor action phase).continuations = system.continuations := by
  unfold System.settle
  split <;> simp [System.setTask, different]

/--
We use this helper to carry `receivesHandoff` across a step that leaves both the waiter's phase and its handle's continuation unchanged.
-/
theorem granted_of_same_view {system next : MutexSystem} (task handle : Nat)
    (attached : waiterHandle (system.tasks task).phase = some handle)
    (isCommitted : committed (system.continuations handle) = true)
    (samePhase : (next.tasks task).phase = (system.tasks task).phase)
    (sameContinuation : next.continuations handle = system.continuations handle) :
    receivesHandoff next.continuations next.tasks task :=
  ⟨handle, by rw [samePhase]; exact attached, by rw [sameContinuation]; exact isCommitted⟩

/--
We use this helper to prove that when a reachable waiter's continuation is `.waiting raw`, the stored `raw` task index equals `waiter`.
-/
theorem waiting_raw_is_the_waiter {system : MutexSystem} (reachable : Reachable system) (waiter handle raw : Nat)
    (attached : waiterHandle (system.tasks waiter).phase = some handle)
    (waiting : system.continuations handle = .waiting raw) : raw = waiter := by
  have invariant := invariant_holds reachable
  obtain ⟨identifier, identified⟩ := identifier_of_attached invariant _ handle attached (by simp [waiting])
  obtain ⟨_, _, consistent, _, _⟩ := invariant.queuedValid _ handle identifier attached identified
  rw [waiting] at consistent
  revert consistent
  unfold waitConsistent pendingWait grantedWait refusedWait
  split <;> simp_all

/--
Under `permitted`, once a waiter satisfies `receivesHandoff`, no concurrent step can revoke that grant.

After any `Step`, the waiter either still satisfies `receivesHandoff` or completes its `lock` call with `.returned true`.
For a Swift caller, this guarantees that a committed handoff always beats a late cancellation and never throws `CancellationError`.
-/
theorem grant_is_never_revoked {system next : MutexSystem} (reachable : Reachable system)
    (step : Step component permitted system next) (task : Nat)
    (granted : receivesHandoff system.continuations system.tasks task) :
    receivesHandoff next.continuations next.tasks task ∨
      ((next.tasks task).phase = .idle ∧
        (next.tasks task).completed = ((system.tasks task).call, .returned true) :: (system.tasks task).completed) := by
  have invariant := invariant_holds reachable
  obtain ⟨handle, cancellable, identifier, shape⟩ := granted_waiter_state reachable task granted
  obtain ⟨grantHandle, attached, isCommitted⟩ := granted
  have sameHandle : grantHandle = handle := by
    rcases shape with ⟨phase, _⟩ | ⟨phase, _⟩ | ⟨phase, _⟩ <;> rw [phase] at attached <;>
      simp [waiterHandle] at attached <;> exact attached.symm
  subst sameHandle
  have creator := (invariant.waiterValid task grantHandle attached).2
  have otherHandle : ∀ other otherHandle, waiterHandle (system.tasks other).phase = some otherHandle →
      other ≠ task → otherHandle ≠ grantHandle := by
    intro other otherHandle otherAttached different equal
    subst equal
    exact different ((invariant.waiterValid other _ otherAttached).2.symm.trans creator)
  have keep : (next.tasks task).phase = (system.tasks task).phase →
      next.continuations grantHandle = system.continuations grantHandle →
      receivesHandoff next.continuations next.tasks task ∨
        ((next.tasks task).phase = .idle ∧
          (next.tasks task).completed = ((system.tasks task).call, .returned true) :: (system.tasks task).completed) :=
    fun samePhase sameContinuation =>
      Or.inl (granted_of_same_view task grantHandle attached isCommitted samePhase sameContinuation)
  cases step with
  | start actor event idle _ =>
    have different : task ≠ actor := by
      intro equal; subst equal
      rcases shape with ⟨phase, _⟩ | ⟨phase, _⟩ | ⟨phase, _⟩ <;> rw [phase] at idle <;> cases idle
    exact keep (by simp [System.setTask, different]) rfl
  | transition actor event running =>
    by_cases same : task = actor
    · subst same
      rcases shape with ⟨phase, _⟩ | ⟨phase, _⟩ | ⟨phase, _⟩ <;> rw [phase] at running <;> try cases running
      right
      simp [System.setTask, component, transition, Task.perform]
    · exact keep (by simp [System.setTask, same]) rfl
  | create actor context creating =>
    have different : task ≠ actor := by
      intro equal; subst equal
      rcases shape with ⟨phase, _⟩ | ⟨phase, _⟩ | ⟨phase, _⟩ <;> rw [phase] at creating <;> cases creating
    exact keep (by simp [System.setTask, different]) rfl
  | wait actor waitHandle waitCancellable context entering =>
    by_cases same : task = actor
    · subst same
      rcases shape with ⟨phase, resumed⟩ | ⟨phase, _⟩ | ⟨phase, _⟩ <;> rw [phase] at entering <;>
        try cases entering
      left
      refine ⟨grantHandle, ?_, ?_⟩ <;>
        simp [System.afterWait, System.signal, System.settle, System.setTask, resumed,
          CancellableContinuation.transition, rawResumption, Phase.receive, waiterHandle, committed]
    · have actorAttached : waiterHandle (system.tasks actor).phase = some waitHandle := by
        simp [entering, waiterHandle]
      have handleDifferent := otherHandle actor waitHandle actorAttached (Ne.symm same)
      refine keep ?_ ?_
      · simp only [System.afterWait]
        rw [(settle_keeps_other_task _ _ _ _ _ same).1, signal_keeps_other_task]
        · simp [System.setTask, same]
        · intro outcome found
          cases continuation : system.continuations waitHandle <;>
            simp [System.setTask, continuation, CancellableContinuation.transition, rawResumption] at found <;>
            exact same found.1.symm
      · simp only [System.afterWait]
        rw [(settle_keeps_other_task _ _ _ _ _ same).2, signal_keeps_other_continuation _ _ _ _ handleDifferent.symm]
        rfl
  | resume actor resumeHandle context resuming =>
    have different : task ≠ actor := by
      intro equal; subst equal
      rcases shape with ⟨phase, _⟩ | ⟨phase, _⟩ | ⟨phase, _⟩ <;> rw [phase] at resuming <;> cases resuming
    obtain ⟨_, _, _, _, pending, waiterOrThrown⟩ := invariant.resumingValid actor resumeHandle context resuming
    have handleDifferent : resumeHandle ≠ grantHandle := by
      intro equal; subst equal
      rcases shape with ⟨_, continuation⟩ | ⟨_, continuation⟩ | ⟨_, continuation⟩ <;>
        simp [continuation, pendingContinuation] at pending
    refine keep ?_ ?_
    · simp only [System.afterResume]
      rw [(settle_keeps_other_task _ _ _ _ _ different).1, signal_keeps_other_task]
      intro outcome found
      cases continuation : system.continuations resumeHandle with
      | waiting raw =>
        simp [continuation, CancellableContinuation.transition, rawResumption] at found
        obtain ⟨rawEqual, _⟩ := found
        subst rawEqual
        rcases waiterOrThrown with thrown | ⟨creatorAttached, _⟩
        · rw [continuation] at thrown; cases thrown
        · have rawWaiter := waiting_raw_is_the_waiter reachable _ _ _ creatorAttached continuation
          rw [← rawWaiter] at creatorAttached
          rw [creatorAttached] at attached
          exact handleDifferent (Option.some.inj attached)
      | _ => simp [continuation, CancellableContinuation.transition, rawResumption] at found
    · simp only [System.afterResume]
      rw [(settle_keeps_other_task _ _ _ _ _ different).2,
        signal_keeps_other_continuation _ _ _ _ handleDifferent.symm]
  | cancelTask actor =>
    by_cases same : task = actor
    · subst same; exact keep (by simp [System.setTask]) rfl
    · exact keep (by simp [System.setTask, same]) rfl
  | cancel actor cancelHandle context outcome _ _ waiting =>
    have actorAttached : waiterHandle (system.tasks actor).phase = some cancelHandle :=
      waiterHandle_of_waiting _ _ _ _ _ waiting
    by_cases same : task = actor
    · subst same
      rw [actorAttached] at attached
      have equal := Option.some.inj attached
      subst equal
      have nothing : CancellableContinuation.transition (system.continuations cancelHandle) .cancel =
          (.nothing, system.continuations cancelHandle) := by
        rcases shape with ⟨_, continuation⟩ | ⟨_, continuation⟩ | ⟨_, continuation⟩ <;>
          simp [continuation, CancellableContinuation.transition]
      refine keep ?_ ?_ <;>
        simp [System.afterCancel, System.signal, System.settle, System.setTask, nothing, rawResumption]
    · have handleDifferent := otherHandle actor cancelHandle actorAttached (Ne.symm same)
      refine keep ?_ ?_
      · simp only [System.afterCancel]
        rw [(settle_keeps_other_task _ _ _ _ _ same).1, signal_keeps_other_task]
        · simp [System.setTask, same]
        · intro foundOutcome found
          cases continuation : system.continuations cancelHandle with
          | waiting raw =>
            simp [System.setTask, continuation, CancellableContinuation.transition, rawResumption] at found
            obtain ⟨rawEqual, _⟩ := found
            subst rawEqual
            exact same (waiting_raw_is_the_waiter reachable _ _ _ actorAttached continuation)
          | _ => simp [System.setTask, continuation, CancellableContinuation.transition, rawResumption] at found
      · simp only [System.afterCancel]
        rw [(settle_keeps_other_task _ _ _ _ _ same).2, signal_keeps_other_continuation _ _ _ _ handleDifferent.symm]
        rfl
  | wake actor wakeHandle wakeCancellable context outcome woken =>
    by_cases same : task = actor
    · subst same
      rcases shape with ⟨phase, _⟩ | ⟨phase, delivered⟩ | ⟨phase, _⟩ <;> rw [phase] at woken <;>
        try cases woken
      left
      exact ⟨grantHandle, by simp [System.setTask, component, waiterHandle], by simp [System.setTask, delivered, committed]⟩
    · exact keep (by simp [System.setTask, same]) rfl

/--
You use `cancellationWon` to state that `task` is attached to a waiter handle whose continuation decided for cancellation (`cancelWon = true`).
-/
def cancellationWon (continuations : Nat → MutexContinuation) (tasks : Nat → MutexTask) (task : Nat) : Prop :=
  ∃ handle, waiterHandle (tasks task).phase = some handle ∧ (continuations handle).cancelWon = true

/--
We use this helper to narrow any consistent waiter with `cancelWon = true` to `.entering`, `.suspended ... (some .cancelled)`, or `.running (.waited _ .cancelled _)`.
-/
theorem cancelled_wait_shape (task handle identifier : Nat) (phase : MutexPhase)
    (continuation : MutexContinuation)
    (attached : waiterHandle phase = some handle) (identified : queuedIdentifier phase = some identifier)
    (consistent : waitConsistent task phase continuation = true) (won : continuation.cancelWon = true) :
    (∃ cancellable, phase = .entering handle cancellable (.queued identifier)) ∨
      (∃ cancellable, phase = .suspended handle cancellable (.queued identifier) (some .cancelled)) ∨
      phase = .running (.waited handle .cancelled (.queued identifier)) := by
  cases phase with
  | entering enteringHandle cancellable context =>
    cases context <;> simp_all [waiterHandle, queuedIdentifier]
  | suspended suspendedHandle cancellable context outcome =>
    cases context <;> simp [waiterHandle, queuedIdentifier] at attached identified
    subst attached identified
    cases outcome with
    | none =>
      cases continuation <;>
        simp_all [waitConsistent, pendingWait, grantedWait, refusedWait, CancellableContinuation.State.cancelWon]
    | some value =>
      cases value
      · cases continuation <;>
          simp_all [waitConsistent, pendingWait, grantedWait, refusedWait, CancellableContinuation.State.cancelWon]
      · exact Or.inr (Or.inl ⟨cancellable, rfl⟩)
  | running event =>
    cases event with
    | waited waitedHandle outcome context =>
      cases context <;> simp [waiterHandle, queuedIdentifier] at attached identified
      subst attached identified
      cases outcome
      · cases continuation <;>
          simp_all [waitConsistent, pendingWait, grantedWait, refusedWait, CancellableContinuation.State.cancelWon]
      · exact Or.inr (Or.inr rfl)
    | created createdHandle context => simp [queuedIdentifier] at identified
    | _ => simp [waiterHandle] at attached
  | _ => simp [waiterHandle] at attached

/--
A waiter where `cancellationWon` holds never satisfies `receivesHandoff`, so a canceled waiter never receives mutex ownership.
-/
theorem cancelled_waiter_never_receives_the_mutex {system : MutexSystem} (task : Nat)
    (won : cancellationWon system.continuations system.tasks task) :
    ¬receivesHandoff system.continuations system.tasks task := by
  rintro ⟨handle, attached, isCommitted⟩
  obtain ⟨wonHandle, wonAttached, cancelWon⟩ := won
  rw [attached] at wonAttached
  cases Option.some.inj wonAttached
  revert isCommitted cancelWon
  cases system.continuations handle <;> simp [committed, CancellableContinuation.State.cancelWon]

/--
Under `permitted`, once `cancellationWon` holds for a waiter, no concurrent step can overturn that decision.

After any `Step`, the waiter either stays in `cancellationWon` or completes its `lockUnlessCancelled` call with `.threw .cancelled`.
For a Swift caller, this guarantees that a canceled wait never silently acquires the mutex without the caller's knowledge.
-/
theorem cancellation_is_never_overturned {system next : MutexSystem} (reachable : Reachable system)
    (step : Step component permitted system next) (task : Nat)
    (won : cancellationWon system.continuations system.tasks task) :
    cancellationWon next.continuations next.tasks task ∨
      ((next.tasks task).phase = .idle ∧
        (next.tasks task).completed = ((system.tasks task).call, .threw .cancelled) :: (system.tasks task).completed) := by
  have invariant := invariant_holds reachable
  obtain ⟨wonHandle, attached, cancelWon⟩ := won
  have notIdle : system.continuations wonHandle ≠ .idle := by
    intro idle; rw [idle] at cancelWon; simp [CancellableContinuation.State.cancelWon] at cancelWon
  obtain ⟨identifier, identified⟩ := identifier_of_attached invariant task wonHandle attached notIdle
  obtain ⟨_, _, consistent, _, _⟩ := invariant.queuedValid task wonHandle identifier attached identified
  have shape := cancelled_wait_shape _ _ _ _ _ attached identified consistent cancelWon
  have creator := (invariant.waiterValid task wonHandle attached).2
  have otherHandle : ∀ other otherHandle, waiterHandle (system.tasks other).phase = some otherHandle →
      other ≠ task → otherHandle ≠ wonHandle := by
    intro other otherHandle otherAttached different equal
    subst equal
    exact different ((invariant.waiterValid other _ otherAttached).2.symm.trans creator)
  have keep : (next.tasks task).phase = (system.tasks task).phase →
      (next.continuations wonHandle).cancelWon = true →
      cancellationWon next.continuations next.tasks task ∨
        ((next.tasks task).phase = .idle ∧
          (next.tasks task).completed = ((system.tasks task).call, .threw .cancelled) ::
            (system.tasks task).completed) :=
    fun samePhase stillWon => Or.inl ⟨wonHandle, by rw [samePhase]; exact attached, stillWon⟩
  cases step with
  | start actor event idle _ =>
    have different : task ≠ actor := by
      intro equal; subst equal
      rcases shape with ⟨_, phase⟩ | ⟨_, phase⟩ | phase <;> rw [phase] at idle <;> cases idle
    exact keep (by simp [System.setTask, different]) cancelWon
  | transition actor event running =>
    by_cases same : task = actor
    · subst same
      rcases shape with ⟨_, phase⟩ | ⟨_, phase⟩ | phase <;> rw [phase] at running <;> try cases running
      right
      simp [System.setTask, component, transition, Task.perform]
    · exact keep (by simp [System.setTask, same]) cancelWon
  | create actor context creating =>
    have different : task ≠ actor := by
      intro equal; subst equal
      rcases shape with ⟨_, phase⟩ | ⟨_, phase⟩ | phase <;> rw [phase] at creating <;> cases creating
    exact keep (by simp [System.setTask, different]) cancelWon
  | wait actor waitHandle waitCancellable context entering =>
    by_cases same : task = actor
    · subst same
      rcases shape with ⟨_, phase⟩ | ⟨_, phase⟩ | phase <;> rw [phase] at entering <;> try cases entering
      left
      have cancelledOrRefused : system.continuations wonHandle = .cancelled ∨
          system.continuations wonHandle = .refused := by
        rw [phase] at consistent
        rcases entering_continuation _ _ _ _ _ consistent with equal | equal | equal | equal <;>
          rw [equal] at cancelWon ⊢ <;> simp [CancellableContinuation.State.cancelWon] at cancelWon ⊢
      refine ⟨wonHandle, ?_, ?_⟩
      · simp only [System.afterWait]
        rcases cancelledOrRefused with continuation | continuation <;>
          simp [System.setTask, System.signal, System.settle, continuation, CancellableContinuation.transition,
            rawResumption, Phase.receive, waiterHandle]
      · simp only [System.afterWait]
        rw [(settle_keeps_raw_resumes _ _ _ _).2]
        simp only [System.signal]
        split <;> simp [System.setTask] <;>
          exact (cancelled_continuation_is_never_granted _ _ cancelWon).2
    · have actorAttached : waiterHandle (system.tasks actor).phase = some waitHandle := by
        simp [entering, waiterHandle]
      have handleDifferent := otherHandle actor waitHandle actorAttached (Ne.symm same)
      refine keep ?_ ?_
      · simp only [System.afterWait]
        rw [(settle_keeps_other_task _ _ _ _ _ same).1, signal_keeps_other_task]
        · simp [System.setTask, same]
        · intro outcome found
          cases continuation : system.continuations waitHandle <;>
            simp [System.setTask, continuation, CancellableContinuation.transition, rawResumption] at found <;>
            exact same found.1.symm
      · simp only [System.afterWait]
        rw [(settle_keeps_other_task _ _ _ _ _ same).2, signal_keeps_other_continuation _ _ _ _ handleDifferent.symm]
        exact cancelWon
  | resume actor resumeHandle context resuming =>
    have different : task ≠ actor := by
      intro equal; subst equal
      rcases shape with ⟨_, phase⟩ | ⟨_, phase⟩ | phase <;> rw [phase] at resuming <;> cases resuming
    obtain ⟨_, _, _, _, _, waiterOrThrown⟩ := invariant.resumingValid actor resumeHandle context resuming
    refine keep ?_ ?_
    · simp only [System.afterResume]
      rw [(settle_keeps_other_task _ _ _ _ _ different).1, signal_keeps_other_task]
      intro outcome found
      cases continuation : system.continuations resumeHandle with
      | waiting raw =>
        simp [continuation, CancellableContinuation.transition, rawResumption] at found
        obtain ⟨rawEqual, _⟩ := found
        subst rawEqual
        rcases waiterOrThrown with thrown | ⟨creatorAttached, _⟩
        · rw [continuation] at thrown; cases thrown
        · have rawWaiter := waiting_raw_is_the_waiter reachable _ _ _ creatorAttached continuation
          rw [← rawWaiter] at creatorAttached
          rw [creatorAttached] at attached
          cases Option.some.inj attached
          rw [continuation] at cancelWon
          simp [CancellableContinuation.State.cancelWon] at cancelWon
      | _ => simp [continuation, CancellableContinuation.transition, rawResumption] at found
    · simp only [System.afterResume]
      rw [(settle_keeps_other_task _ _ _ _ _ different).2]
      by_cases sameHandle : wonHandle = resumeHandle
      · subst sameHandle
        simp only [System.signal]
        split <;> simp <;> exact (cancelled_continuation_is_never_granted _ _ cancelWon).2
      · rw [signal_keeps_other_continuation _ _ _ _ sameHandle]
        exact cancelWon
  | cancelTask actor =>
    by_cases same : task = actor
    · subst same; exact keep (by simp [System.setTask]) cancelWon
    · exact keep (by simp [System.setTask, same]) cancelWon
  | cancel actor cancelHandle context outcome _ _ waiting =>
    have actorAttached : waiterHandle (system.tasks actor).phase = some cancelHandle :=
      waiterHandle_of_waiting _ _ _ _ _ waiting
    by_cases same : task = actor
    · subst same
      rw [actorAttached] at attached
      have equal := Option.some.inj attached
      subst equal
      have nothing : CancellableContinuation.transition (system.continuations cancelHandle) .cancel =
          (.nothing, system.continuations cancelHandle) := by
        revert cancelWon
        cases system.continuations cancelHandle <;>
          simp [CancellableContinuation.transition, CancellableContinuation.State.cancelWon]
      refine keep ?_ ?_ <;>
        simp [System.afterCancel, System.signal, System.settle, System.setTask, nothing, rawResumption, cancelWon]
    · have handleDifferent := otherHandle actor cancelHandle actorAttached (Ne.symm same)
      refine keep ?_ ?_
      · simp only [System.afterCancel]
        rw [(settle_keeps_other_task _ _ _ _ _ same).1, signal_keeps_other_task]
        · simp [System.setTask, same]
        · intro foundOutcome found
          cases continuation : system.continuations cancelHandle with
          | waiting raw =>
            simp [System.setTask, continuation, CancellableContinuation.transition, rawResumption] at found
            obtain ⟨rawEqual, _⟩ := found
            subst rawEqual
            exact same (waiting_raw_is_the_waiter reachable _ _ _ actorAttached continuation)
          | _ => simp [System.setTask, continuation, CancellableContinuation.transition, rawResumption] at found
      · simp only [System.afterCancel]
        rw [(settle_keeps_other_task _ _ _ _ _ same).2, signal_keeps_other_continuation _ _ _ _ handleDifferent.symm]
        exact cancelWon
  | wake actor wakeHandle wakeCancellable context outcome woken =>
    by_cases same : task = actor
    · subst same
      rcases shape with ⟨_, phase⟩ | ⟨_, phase⟩ | phase <;> rw [phase] at woken <;> try cases woken
      left
      exact ⟨wonHandle, by simp [System.setTask, component, waiterHandle], by simp [System.setTask, cancelWon]⟩
    · exact keep (by simp [System.setTask, same]) cancelWon

end AsyncMutex
