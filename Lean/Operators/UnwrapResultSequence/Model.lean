import Coverage
import Primitives.IteratorStateMachine.Model

/-!
# Unwrap Result Sequence Model

In this file, we define the pure iterator state machine for `UnwrapResultSequence`.
When an upstream sequence yields `Result<Success, Failure>` values (modeled as `Except Failure Success`), this operator unwraps each `.ok` into an emitted value and each `.error` into a thrown failure.
The transpiler derives `UnwrapResultSequenceCore` from this file and generates `UnwrapResultSequence.swift`.

Main definitions:
- `State`: the empty iterator state.
- `transition`: pulls once on `.next`, then emits `.ok value`, fails with `.error error`, or finishes on `none`.
-/

open Primitives

namespace UnwrapResultSequence

/--
The iterator stores no mutable state across calls to `next()`.
-/
structure State (Success Failure : Type) where

instrumented
/--
When `.next` arrives, the state machine returns `.pull` to fetch one `Except Failure Success` from the upstream iterator.

When `.pulled (some (.ok value))` arrives, the state machine returns `.emit value`.
When `.pulled (some (.error error))` arrives, the state machine returns `.fail error` and leaves `state` unchanged.
When `.pulled none` arrives, the state machine returns `.finish`.
-/
def transition {Success Failure : Type} (state : State Success Failure)
    (event : IteratorEvent (Except Failure Success)) : IteratorAction Success Failure × State Success Failure :=
  match event with
  | .next => (.pull, state)
  | .pulled (some (.ok value)) => (.emit value, state)
  | .pulled (some (.error error)) => (.fail error, state)
  | .pulled none => (.finish, state)

end UnwrapResultSequence
