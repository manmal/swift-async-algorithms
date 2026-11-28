import Coverage
import Primitives.IteratorStateMachine.Model

open Primitives

namespace UnwrapResultSequence

structure State (Success Failure : Type) where

instrumented
def transition {Success Failure : Type} (state : State Success Failure)
    (event : IteratorEvent (Except Failure Success)) : IteratorAction Success Failure × State Success Failure :=
  match event with
  | .next => (.pull, state)
  | .pulled (some (.ok value)) => (.emit value, state)
  | .pulled (some (.error error)) => (.fail error, state)
  | .pulled none => (.finish, state)

end UnwrapResultSequence
