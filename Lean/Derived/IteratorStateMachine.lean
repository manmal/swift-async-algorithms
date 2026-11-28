import Transpiler
import Primitives.IteratorStateMachine.Model

/-!
# Derived IteratorStateMachine Core

In this file, we derive the shared Swift types `IteratorStateMachineCore` from `Primitives.IteratorStateMachine.Model`.
The command derives `IteratorEvent` and `IteratorAction`, generates their `Encode` instances, and registers `Primitives` in `Transpiler.Registry` so iterator operators can reference them.
-/

-- Derive and register `Primitives.swiftComponent` as Swift `IteratorStateMachineCore`.
derive_swift Primitives as "IteratorStateMachineCore" [IteratorEvent, IteratorAction]
