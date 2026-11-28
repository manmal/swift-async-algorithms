import Coverage
import Primitives.IteratorStateMachine.Model

open Primitives

namespace FinishedSequence

structure State where

instrumented
def transition (state : State) (event : IteratorEvent Empty) : IteratorAction Empty Empty × State :=
  match event with
  | .next => (.finish, state)
  | .pulled _ => (.finish, state)

end FinishedSequence
