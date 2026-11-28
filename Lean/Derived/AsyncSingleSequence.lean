import Derived.IteratorStateMachine
import Operators.AsyncSingleSequence.Model

/-!
# Derived AsyncSingleSequence Core

In this file, we derive the certified Swift core `AsyncSingleSequenceCore` from `Operators.AsyncSingleSequence.Model`.
The command generates an `Encode` instance for `State`, translates `transition`, and proves `AsyncSingleSequence.transition.swift_validation`.
Because `AsyncSingleSequence` uses `Primitives.IteratorEvent` and `Primitives.IteratorAction`, this module imports `Derived.IteratorStateMachine` first.
-/

-- Derive and certify `AsyncSingleSequence.swiftComponent` as Swift `AsyncSingleSequenceCore`.
derive_swift AsyncSingleSequence as "AsyncSingleSequenceCore" [State, transition]
