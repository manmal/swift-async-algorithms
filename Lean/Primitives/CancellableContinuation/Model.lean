import Coverage

/-!
# Cancellable Continuation Model

In this file, we define the pure state machine for `CancellableContinuation`.
A continuation is a single-use rendezvous that decides every race between `wait`, `resume`, and `cancel`.
The transpiler derives `CancellableContinuationCore` from this file, and `CancellableContinuation.swift` runs `transition` under a lock.

Main definitions:
- `State`: the eight lifecycle states of a single-use rendezvous.
- `Event`: the three concurrent arrivals (`wait`, `resume`, and `cancel`).
- `Resumption` and `Action`: the side effects that the Swift shell executes outside the lock.
- `transition`: the total transition function that resolves every arrival order and traps on duplicate `wait` or `resume`.
-/

namespace CancellableContinuation

/--
The system uses `State` to track which of `wait`, `resume`, and `cancel` arrived and which side won the race.
-/
inductive State (Raw Success : Type) where
  /-- No event arrived yet. -/
  | idle
  /-- The waiter registered `raw` first and now suspends until `resume` or `cancel` arrives. -/
  | waiting (raw : Raw)
  /-- The producer sent `value` before `wait` arrived, so the system committed delivery of `value`. -/
  | resumed (value : Success)
  /-- Both `wait` and `resume` arrived, and the shell resumed the raw continuation with the value. -/
  | delivered
  /-- Cancellation arrived first while the continuation was `.idle`, so cancellation won the race. -/
  | cancelled
  /-- Cancellation won and the shell resumed the raw continuation with a cancellation error, with no `resume` yet. -/
  | thrown
  /-- Cancellation arrived first and a subsequent `resume` received `.report false`, while `wait` did not arrive yet. -/
  | refused
  /-- Cancellation won, the shell resumed the raw continuation with an error, and a `resume` call also received `.report false`. -/
  | finished
  deriving DecidableEq, Repr

/--
The Swift shell sends an `Event` into `transition` under the continuation lock.
-/
inductive Event (Raw Success : Type) where
  /-- The waiter suspends and supplies its raw continuation `raw`. -/
  | wait (raw : Raw)
  /-- A producer attempts to deliver `value` to the waiter. -/
  | resume (value : Success)
  /-- A task cancellation handler signals that the waiter task is canceled. -/
  | cancel
  deriving DecidableEq, Repr

/--
The system uses `Resumption` to describe how the shell must resume a raw continuation when `wait` or `cancel` settles the rendezvous.
-/
inductive Resumption (Raw Success : Type) where
  /-- The shell resumes `raw` with `value`. -/
  | returning (raw : Raw) (value : Success)
  /-- The shell resumes `raw` with a `CancellationError`. -/
  | throwing (raw : Raw)
  deriving DecidableEq, Repr

/--
The state machine returns an `Action` to tell the Swift shell what work to perform outside the lock and what boolean to return.

The model separates `.deliver` from `.resume (.returning _ _)` because `.deliver` also reports `true` to the `resume(returning:)` caller.
-/
inductive Action (Raw Success : Type) where
  /-- The shell resumes no raw continuation and returns `false`. -/
  | nothing
  /-- The shell resumes the raw continuation inside `resumption` (used when `wait` or `cancel` settles the rendezvous). -/
  | resume (resumption : Resumption Raw Success)
  /-- The shell resumes no raw continuation now and returns `delivered` to the `resume(returning:)` caller. -/
  | report (delivered : Bool)
  /-- The shell resumes `raw` with `value` and returns `true` to the `resume(returning:)` caller. -/
  | deliver (raw : Raw) (value : Success)
  /-- The shell triggers `preconditionFailure` with `message` because a caller violated the single-use client protocol. -/
  | trap (message : String)
  deriving DecidableEq, Repr

instrumented
/--
When an event arrives, the state machine updates the rendezvous state and returns the action for the Swift shell.

Each arm resolves one arrival order between `wait`, `resume`, and `cancel`:
- From `.idle`: `.wait raw` parks in `.waiting raw`. `.resume value` commits delivery in `.resumed value` and returns `.report true`. `.cancel` moves to `.cancelled`.
- From `.waiting raw`: `.resume value` delivers `value` to `raw` (`.deliver`) and enters `.delivered`. `.cancel` throws to `raw` and enters `.thrown`.
- From `.resumed value`: `.wait raw` immediately resumes `raw` with `value` and enters `.delivered`.
- From `.cancelled`: `.wait raw` immediately throws to `raw` and enters `.thrown`. `.resume _` refuses delivery (`.report false`) and enters `.refused`.
- From `.thrown`: `.resume _` refuses delivery (`.report false`) and enters `.finished`.
- From `.refused`: `.wait raw` immediately throws to `raw` and enters `.finished`.
- In any other state: a second `.wait` or `.resume` returns `.trap`, and any extra `.cancel` returns `.nothing` and leaves the state unchanged.
-/
def transition {Raw Success : Type} (state : State Raw Success) (event : Event Raw Success) :
    Action Raw Success × State Raw Success :=
  match state, event with
  | .idle, .wait raw => (.nothing, .waiting raw)
  | .idle, .resume value => (.report true, .resumed value)
  | .idle, .cancel => (.nothing, .cancelled)
  | .waiting raw, .resume value => (.deliver raw value, .delivered)
  | .waiting raw, .cancel => (.resume (.throwing raw), .thrown)
  | .resumed value, .wait raw => (.resume (.returning raw value), .delivered)
  | .cancelled, .wait raw => (.resume (.throwing raw), .thrown)
  | .cancelled, .resume _ => (.report false, .refused)
  | .thrown, .resume _ => (.report false, .finished)
  | .refused, .wait raw => (.resume (.throwing raw), .finished)
  | _, .wait _ => (.trap "CancellableContinuation.wait() called more than once.", state)
  | _, .resume _ => (.trap "CancellableContinuation.resume(returning:) called more than once.", state)
  | _, .cancel => (.nothing, state)

end CancellableContinuation
