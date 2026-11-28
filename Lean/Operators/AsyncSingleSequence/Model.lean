import Coverage
import Primitives.IteratorStateMachine.Model

/-!
# Async Single Sequence Model

In this file, we define the pure iterator state machine for `AsyncSingleSequence`.
When a Swift caller iterates `AsyncSingleSequence`, the iterator yields one stored element on the first `next()` call and `nil` forever after.
The transpiler derives `AsyncSingleSequenceCore` from this file and generates `AsyncSingleSequence.swift`.

Main definitions:
- `State`: stores the single `element` and a `done` flag that starts `false`.
- `transition`: emits `element` once when `done` is `false`, then returns `.finish` on every later call.
-/

open Primitives

namespace AsyncSingleSequence

/--
The iterator stores its single `element` and tracks whether it already yielded that element in `State`.
-/
structure State (Element : Type) where
  /-- The system sets `done` to `true` after the iterator emits `element` once. -/
  done : Bool := false
  /-- The single element value that the iterator yields on its first call to `next()`. -/
  element : Element

instrumented
/--
When `.next` arrives with `done = false`, the state machine returns `.emit state.element` and sets `done := true`.

When `.next` arrives with `done = true`, the state machine returns `.finish` and leaves `state` unchanged.
If `.pulled _` ever arrives, the state machine returns `.finish` because `AsyncSingleSequence` never pulls from an upstream iterator.
-/
def transition {Element : Type} (state : State Element) (event : IteratorEvent Empty) :
    IteratorAction Element Empty × State Element :=
  match event with
  | .next => if state.done then (.finish, state) else (.emit state.element, { state with done := true })
  | .pulled _ => (.finish, state)

end AsyncSingleSequence
