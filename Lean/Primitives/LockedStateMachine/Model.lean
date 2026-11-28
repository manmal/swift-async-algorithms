import Coverage

/-!
# Locked State Machine Actions

In this file, we define the shared wait outcome and action types for locked state machines such as `AsyncMutex`.
A locked state machine runs its pure `transition` under a `Synchronization.Mutex` and executes each returned `Action` outside that lock.
The transpiler derives `LockedStateMachineCore` in Swift from these two types.

Main definitions:
- `WaitOutcome`: the result that the driver feeds back after a task suspends on a continuation handle.
- `Action`: the six commands a locked state machine can return to its driver loop.
-/

namespace LockedStateMachine

/--
The driver uses `WaitOutcome` to report whether a suspended waiter woke from `resume` or from task cancellation.
-/
inductive WaitOutcome where
  /-- A producer resumed the continuation with a value. -/
  | resumed
  /-- Task cancellation canceled the continuation before a resume committed. -/
  | cancelled
  deriving DecidableEq, Repr

/--
A locked state machine returns an `Action` to direct the Swift shell outside the state lock.
-/
inductive Action (Output Failure Handle Context : Type) where
  /-- The driver stops the current call and returns `output` to the caller. -/
  | complete (output : Output)
  /-- The driver stops the current call and throws `error` to the caller. -/
  | fail (error : Failure)
  /-- The driver triggers `preconditionFailure` with `message`. -/
  | trap (message : String)
  /-- The driver allocates a fresh `CancellableContinuation` handle outside the lock and feeds it back with `context`. -/
  | create (context : Context)
  /-- The driver suspends on `handle` (cancellable if `cancellable` is `true`) and feeds back the `WaitOutcome` with `context`. -/
  | wait (handle : Handle) (cancellable : Bool) (context : Context)
  /-- The driver calls `handle.resume(returning: ())` outside the lock and feeds back the delivery boolean with `context`. -/
  | resume (handle : Handle) (context : Context)
  deriving DecidableEq, Repr

end LockedStateMachine
