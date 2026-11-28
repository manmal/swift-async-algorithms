import Derived.LockedStateMachine
import Operators.AsyncMutex.Model

/-!
# Derived AsyncMutex Core

In this file, we derive the certified Swift core `AsyncMutexCore` from `Operators.AsyncMutex.Model`.
The command generates `Encode` instances for `Waiter`, `State`, `Context`, `Failure`, and `Event`, translates `release`, `enqueue`, and `transition`, and proves all three `swift_validation` theorems.
Because `AsyncMutex` returns `LockedStateMachine.Action`, this module imports `Derived.LockedStateMachine` first so foreign types resolve through the registry.
-/

-- Derive and certify `AsyncMutex.swiftComponent` as Swift `AsyncMutexCore`.
derive_swift AsyncMutex as "AsyncMutexCore" [Waiter, State, Context, Failure, Event, release, enqueue, transition]
