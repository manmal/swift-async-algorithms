import Primitives.AsyncIterator.Model
import Primitives.IteratorStateMachine.Model
import Primitives.IteratorStateMachine.Driver
import Primitives.CancellableContinuation.Model
import Primitives.LockedStateMachine.Model

/-!
# Primitive Concurrency Models

In this file, we re-export the shared primitive models that operators build on.
These modules define the abstract `AsyncIterator` script, the `IteratorStateMachine` interface and driver, `CancellableContinuation`, and the `LockedStateMachine` action protocol.
Notice that `Primitives.LockedStateMachine.Driver` is imported through `Theorems` rather than this root module.
-/
