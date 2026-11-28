import Transpiler
import Primitives.CancellableContinuation.Model

/-!
# Derived CancellableContinuation Core

In this file, we derive the certified Swift core `CancellableContinuationCore` from `Primitives.CancellableContinuation.Model`.
The command generates `Encode` instances for `State`, `Event`, `Resumption`, and `Action`, translates `transition`, and proves `CancellableContinuation.transition.swift_validation`.
-/

-- Derive and certify `CancellableContinuation.swiftComponent` as Swift `CancellableContinuationCore`.
derive_swift CancellableContinuation as "CancellableContinuationCore" [State, Event, Resumption, Action, transition]
