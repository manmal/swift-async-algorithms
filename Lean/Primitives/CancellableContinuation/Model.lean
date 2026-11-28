import Coverage

namespace CancellableContinuation

inductive State (Raw Success : Type) where
  | idle
  | waiting (raw : Raw)
  | resumed (value : Success)
  | delivered
  | cancelled
  | thrown
  | refused
  | finished
  deriving DecidableEq, Repr

inductive Event (Raw Success : Type) where
  | wait (raw : Raw)
  | resume (value : Success)
  | cancel
  deriving DecidableEq, Repr

inductive Resumption (Raw Success : Type) where
  | returning (raw : Raw) (value : Success)
  | throwing (raw : Raw)
  deriving DecidableEq, Repr

inductive Action (Raw Success : Type) where
  | nothing
  | resume (resumption : Resumption Raw Success)
  | report (delivered : Bool)
  | deliver (raw : Raw) (value : Success)
  | trap (message : String)
  deriving DecidableEq, Repr

instrumented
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
