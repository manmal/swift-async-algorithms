import Coverage
import Primitives.IteratorStateMachine.Model

/-!
# Async Pairwise Sequence Model

In this file, we define the pure iterator state machine for `AsyncPairwiseSequence`.
For each element `value` from an upstream sequence, the iterator emits `(previousElement, value)`. The first emitted pair is `(none, firstValue)`.
The transpiler derives `AsyncPairwiseSequenceCore` from this file and generates `AsyncPairwiseSequence.swift`.

Main definitions:
- `State`: stores `previousElement : Option Element`, initialized to `none`.
- `transition`: pulls once on `.next`, emits `(previousElement, value)` on `.pulled (some value)`, and stops on `.pulled none`.
-/

open Primitives

namespace AsyncPairwiseSequence

/--
The iterator stores the most recent upstream element in `State` so the next call can pair it with the new element.
-/
structure State (Element : Type) where
  /-- The last element received from the upstream iterator, or `none` before the first element arrives. -/
  previousElement : Option Element := none

instrumented
/--
When `.next` arrives, the state machine returns `.pull` to fetch one element from the upstream iterator.

When `.pulled (some value)` arrives, the state machine emits `(state.previousElement, value)` and saves `some value` in `previousElement`.
When `.pulled none` arrives, the state machine returns `.finish` and leaves `state` unchanged.
-/
def transition {Element : Type} (state : State Element) (event : IteratorEvent Element) :
    IteratorAction (Option Element × Element) Empty × State Element :=
  match event with
  | .next => (.pull, state)
  | .pulled (some value) => (.emit (state.previousElement, value), { state with previousElement := some value })
  | .pulled none => (.finish, state)

end AsyncPairwiseSequence
