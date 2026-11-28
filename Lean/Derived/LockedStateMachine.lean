import Transpiler
import Primitives.LockedStateMachine.Model

/-!
# Derived LockedStateMachine Core

In this file, we derive the shared Swift types `LockedStateMachineCore` from `Primitives.LockedStateMachine.Model`.
The command derives `WaitOutcome` and `Action`, generates their `Encode` instances, and registers `LockedStateMachine` in `Transpiler.Registry` so locked components such as `AsyncMutex` can reference them.
-/

-- Derive and register `LockedStateMachine.swiftComponent` as Swift `LockedStateMachineCore`.
derive_swift LockedStateMachine as "LockedStateMachineCore" [WaitOutcome, Action]
