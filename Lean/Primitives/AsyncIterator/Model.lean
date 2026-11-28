import Coverage

/-!
# Base Async Iterator Model

In this file, the system models a deterministic base `AsyncIteratorProtocol` as a pure Lean stream.
An iterator stores a total `script` that gives the outcome of each call to `next()` by zero-based index.
Operator models and driver proofs use this model to represent any upstream sequence without side effects.

Main definitions:
- `IterationStep`: the three outcomes of one call to `next()` (an element, completion, or a failure).
- `AsyncIterator`: a scripted iterator and its single-step `next` operation.
- `AsyncIterator.ofList`: a helper that constructs an iterator from a finite list and a final step.
- `results` and `stateAfter`: generic step-collection helpers for any pure transition step function.
-/

namespace Primitives

/--
The system uses `IterationStep` to represent one outcome from a call to `next()` on an async iterator.
-/
inductive IterationStep (Element Failure : Type) where
  /-- The iterator yields one element value. -/
  | element (value : Element)
  /-- The iterator stops with `nil` and yields no element. -/
  | finished
  /-- The iterator throws an error of type `Failure`. -/
  | failure (error : Failure)
  deriving BEq, Repr

/--
The system models an upstream async iterator as a total function from call index to `IterationStep`.

Because the function is total, every call index has a definite outcome.
When the caller advances the iterator, the system shifts the index by one and does not mutate state.
-/
structure AsyncIterator (Element Failure : Type) where
  /-- The system reads `script index` to get the outcome of the `index`-th call to `next()`. -/
  script : Nat → IterationStep Element Failure

namespace AsyncIterator

variable {Element Failure : Type}

/--
When you call `next`, the system returns the outcome at index `0` and an iterator shifted by one index.
-/
def next (iterator : AsyncIterator Element Failure) :
    IterationStep Element Failure × AsyncIterator Element Failure :=
  (iterator.script 0, { script := fun index => iterator.script (index + 1) })

instrumented
/--
You use `ofList` to build a scripted iterator that yields `elements` in order, then `ending`, and then `.finished` forever.

Because `ending` can be any `IterationStep`, you can model a finished stream, a failed stream, or an extra element.
-/
def ofList (elements : List Element) (ending : IterationStep Element Failure) :
    AsyncIterator Element Failure where
  script := fun index =>
    match elements[index]? with
    | some element => .element element
    | none => if index = elements.length then ending else .finished

end AsyncIterator

instrumented
/--
When you call `results`, the system applies `next` for `count` steps and collects each output in call order.
-/
def results {State Result : Type} (next : State → Result × State) :
    Nat → State → List Result
  | 0, _ => []
  | count + 1, state => (next state).1 :: results next count (next state).2

instrumented
/--
When you call `stateAfter`, the system applies `next` for `count` steps and returns the final state.
-/
def stateAfter {State Result : Type} (next : State → Result × State) :
    Nat → State → State
  | 0, state => state
  | count + 1, state => stateAfter next count (next state).2

end Primitives
