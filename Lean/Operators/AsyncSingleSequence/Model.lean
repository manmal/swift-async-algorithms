import Coverage
import Primitives.IteratorStateMachine.Model

open Primitives

namespace AsyncSingleSequence

structure State (Element : Type) where
  done : Bool := false
  element : Element

instrumented
def transition {Element : Type} (state : State Element) (event : IteratorEvent Empty) :
    IteratorAction Element Empty × State Element :=
  match event with
  | .next => if state.done then (.finish, state) else (.emit state.element, { state with done := true })
  | .pulled _ => (.finish, state)

end AsyncSingleSequence
