/-!
# Iterator State Machine Events and Actions

In this file, we define the shared event and action types for iterator operators.
Every iterator operator implements a pure `transition` function over these two types.
The transpiler derives `IteratorStateMachineCore` in Swift from these definitions, and the generated Swift iterator shells run the loop.

Main definitions:
- `IteratorEvent`: inputs that the driver sends to an iterator state machine (`next` and `pulled`).
- `IteratorAction`: commands that an iterator state machine returns to the driver (`emit`, `finish`, `fail`, and `pull`).
-/

namespace Primitives

/--
The driver sends an `IteratorEvent` to an iterator state machine during one call to `next()`.
-/
inductive IteratorEvent (Element : Type) where
  /-- The caller starts a new call to `next()` on the iterator. -/
  | next
  /-- The driver delivers the result of an upstream pull (`some element` for a value, or `none` for end of stream). -/
  | pulled (element : Option Element)

/--
An iterator state machine returns an `IteratorAction` to tell the driver what to do next.
-/
inductive IteratorAction (Output Failure : Type) where
  /-- The driver returns `output` to the caller of `next()`. -/
  | emit (output : Output)
  /-- The driver returns `nil` to signal that the sequence is complete. -/
  | finish
  /-- The driver throws `error` from `next()`. -/
  | fail (error : Failure)
  /-- The driver pulls one item from the upstream iterator and feeds the result back with `.pulled`. -/
  | pull

end Primitives
