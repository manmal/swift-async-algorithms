import Coverage
import Primitives.IteratorStateMachine.Model

/-!
# Finished Sequence Model

In this file, we define the pure iterator state machine for `FinishedSequence`.
When a Swift caller iterates `FinishedSequence`, every call to `next()` returns `nil` immediately without an upstream sequence.
The transpiler derives `FinishedSequenceCore` from this file and generates `FinishedSequence.swift`.

Main definitions:
- `State`: the empty iterator state.
- `transition`: returns `.finish` for every event.
-/

open Primitives

namespace FinishedSequence

/--
The iterator stores no mutable state because `FinishedSequence` always stops immediately.
-/
structure State where

instrumented
/--
On every event, the state machine returns `.finish` and leaves `state` unchanged.

Both `.next` and `.pulled _` return `.finish` because `FinishedSequence` has no upstream elements to yield.
-/
def transition (state : State) (event : IteratorEvent Empty) : IteratorAction Empty Empty × State :=
  match event with
  | .next => (.finish, state)
  | .pulled _ => (.finish, state)

end FinishedSequence
