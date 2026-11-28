import Coverage
import Primitives.IteratorStateMachine.Model

open Primitives

namespace AsyncPairwiseSequence

structure State (Element : Type) where
  previousElement : Option Element := none

instrumented
def transition {Element : Type} (state : State Element) (event : IteratorEvent Element) :
    IteratorAction (Option Element × Element) Empty × State Element :=
  match event with
  | .next => (.pull, state)
  | .pulled (some value) => (.emit (state.previousElement, value), { state with previousElement := some value })
  | .pulled none => (.finish, state)

end AsyncPairwiseSequence
