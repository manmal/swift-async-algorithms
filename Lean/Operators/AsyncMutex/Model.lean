import Coverage
import Primitives.LockedStateMachine.Model

/-!
# Async Mutex Model

In this file, we define the pure locked state machine for `AsyncMutex`.
A task can acquire the mutex with `lock`, `lockUnlessCancelled`, or `tryLock`, and the owner releases the mutex with `unlock`.
The transpiler derives `AsyncMutexCore` from this file and generates the `AsyncMutex.swift` driver shell around a `Synchronization.Mutex`.

Main definitions:
- `Waiter` and `State`: the lock flag, the FIFO queue of waiters, and the monotonic waiter identifier counter.
- `Context`, `Failure`, and `Event`: the top-level calls and driver feedback events.
- `release`, `enqueue`, and `transition`: the pure transition rules that maintain mutual exclusion, FIFO handoff, and safe cancellation.
-/

namespace AsyncMutex

/--
The state machine stores one queued waiter entry as a unique monotonic `identifier` paired with its continuation `handle`.
-/
structure Waiter (Handle : Type) where
  /-- The unique waiter identifier assigned when the waiter entered the FIFO queue. -/
  identifier : Nat
  /-- The `CancellableContinuation` handle that the driver resumes to hand off the mutex to this waiter. -/
  handle : Handle
  deriving DecidableEq, Repr

/--
The mutex stores its lock status, FIFO waiter queue, and next waiter identifier inside the component lock.
-/
structure State (Handle : Type) where
  /-- The system sets `isLocked` to `true` while a task holds the mutex or a handoff is in flight. -/
  isLocked : Bool := false
  /-- The FIFO queue of waiters in arrival order, with the oldest waiter at the head. -/
  waiters : List (Waiter Handle) := []
  /-- The next strictly greater waiter identifier that `enqueue` assigns to a new waiter. -/
  nextIdentifier : Nat := 0
  deriving DecidableEq, Repr

/--
The state machine attaches a `Context` value to each driver action so the feedback event identifies the step that resumed.
-/
inductive Context (Handle : Type) where
  /-- The task is in `.create` for a `lock` call and carries whether the wait is `cancellable`. -/
  | acquiring (cancellable : Bool)
  /-- The task is in `.wait` with its assigned queue `identifier` so cancellation can remove that exact entry. -/
  | queued (identifier : Nat)
  /-- The task is in `.resume` during an `unlock` handoff loop. -/
  | releasing
  deriving DecidableEq, Repr

/--
The state machine returns a `Failure` through `.fail` when a cancellable lock wait terminates due to cancellation.
-/
inductive Failure (Handle : Type) where
  /-- Task cancellation canceled the waiter before a handoff committed to its continuation. -/
  | cancelled
  deriving DecidableEq, Repr

/--
The driver sends an `Event` into `transition` either for a public API call or as feedback from a previous action.
-/
inductive Event (Handle : Type) where
  /-- A caller invokes `lock()` (`cancellable = false`) or `lockUnlessCancelled()` (`cancellable = true`). -/
  | lock (cancellable : Bool)
  /-- A caller invokes `tryLock()` to acquire the mutex without a wait. -/
  | tryLock
  /-- The current owner invokes `unlock()` to release or hand off the mutex. -/
  | unlock
  /-- The driver allocated `handle` outside the lock in response to `.create context`. -/
  | created (handle : Handle) (context : Context Handle)
  /-- The driver returned from `.wait` on `handle` with `outcome` (`.resumed` or `.cancelled`). -/
  | waited (handle : Handle) (outcome : LockedStateMachine.WaitOutcome) (context : Context Handle)
  /-- The driver returned from `.resume` on `handle` with `delivered` (`true` if handoff won, `false` if cancellation won). -/
  | resumed (handle : Handle) (delivered : Bool) (context : Context Handle)
  deriving DecidableEq, Repr

instrumented
/--
When an owner unlocks or skips a canceled waiter, the state machine calls `release` to hand off or unlock the mutex.

If `waiters` is empty, the state machine clears `isLocked` to `false` and completes the `unlock` call.
If `waiters` has a head `waiter`, the state machine pops `waiter`, keeps `isLocked = true`, and returns `.resume waiter.handle .releasing`.
Because `isLocked` stays `true` during handoff, no concurrent `lock` or `tryLock` can steal the mutex from the chosen waiter.
-/
def release {Handle : Type} (state : State Handle) : LockedStateMachine.Action Bool (Failure Handle) Handle (Context Handle) × State Handle :=
  match state.waiters with
  | [] => (.complete true, { state with isLocked := false })
  | waiter :: remaining => (.resume waiter.handle .releasing, { state with waiters := remaining })

instrumented
/--
After the driver allocates `handle` outside the lock, the state machine calls `enqueue` to re-check `isLocked` and either acquire or queue.

If another task unlocked the mutex while the caller allocated `handle`, `enqueue` acquires the lock immediately and discards `handle`.
If the mutex is still locked, `enqueue` appends `⟨state.nextIdentifier, handle⟩` to the tail of `waiters`, increments `nextIdentifier`, and returns `.wait`.
-/
def enqueue {Handle : Type} (state : State Handle) (handle : Handle) (cancellable : Bool) :
    LockedStateMachine.Action Bool (Failure Handle) Handle (Context Handle) × State Handle :=
  if state.isLocked then
    (.wait handle cancellable (.queued state.nextIdentifier),
      { state with
        waiters := state.waiters ++ { identifier := state.nextIdentifier, handle := handle } :: []
        nextIdentifier := state.nextIdentifier + 1 })
  else
    (.complete true, { state with isLocked := true })

instrumented
/--
When an event arrives under the component lock, the state machine updates `State` and returns the next driver `Action`.

Each arm decides one API call or concurrency race:
- `.tryLock`: returns `.complete false` when `isLocked` is `true`, or sets `isLocked := true` and returns `.complete true` when unlocked.
- `.lock cancellable`: acquires immediately when unlocked, or returns `.create (.acquiring cancellable)` when locked so allocation happens outside the lock.
- `.created handle (.acquiring cancellable)`: delegates to `enqueue` to handle the race where the mutex unlocked during allocation.
- `.waited _ .resumed (.queued _)`: completes the waiter with `true` because the unlocker already popped this waiter and kept `isLocked = true`.
- `.waited _ .cancelled (.queued identifier)`: removes any remaining queue entry with `identifier` and fails with `.cancelled` (a no-op filter if `release` already popped it).
- `.unlock`: calls `release` when locked, or returns `.trap` when unlocked because the caller broke the client protocol.
- `.resumed _ true .releasing`: completes `unlock` because the continuation committed the handoff to the popped waiter.
- `.resumed _ false .releasing`: calls `release` again to pass ownership to the next waiter because cancellation beat the handoff on the popped waiter.
- Any mismatched feedback event and context returns `.trap`.
-/
def transition {Handle : Type} (state : State Handle) (event : Event Handle) :
    LockedStateMachine.Action Bool (Failure Handle) Handle (Context Handle) × State Handle :=
  match event with
  | .tryLock =>
    if state.isLocked then (.complete false, state) else (.complete true, { state with isLocked := true })
  | .lock cancellable =>
    if state.isLocked then (.create (.acquiring cancellable), state)
    else (.complete true, { state with isLocked := true })
  | .created handle (.acquiring cancellable) => enqueue state handle cancellable
  | .waited _ .resumed (.queued _) => (.complete true, state)
  | .waited _ .cancelled (.queued identifier) =>
    (.fail .cancelled,
      { state with waiters := List.filter (fun waiter => !(waiter.identifier == identifier)) state.waiters })
  | .unlock =>
    if state.isLocked then release state
    else (.trap "AsyncMutex.unlock() called while the mutex is not locked.", state)
  | .resumed _ true .releasing => (.complete true, state)
  | .resumed _ false .releasing => release state
  | _ => (.trap "AsyncMutex received a feedback event that does not match its context.", state)

end AsyncMutex
