import Derived.IteratorStateMachine
import Operators.FinishedSequence.Model

/-!
# Derived FinishedSequence Core

In this file, we derive the certified Swift core `FinishedSequenceCore` from `Operators.FinishedSequence.Model`.
The command generates an `Encode` instance for `State`, translates `transition`, and proves `FinishedSequence.transition.swift_validation`.
Because `FinishedSequence` uses `Primitives.IteratorEvent` and `Primitives.IteratorAction`, this module imports `Derived.IteratorStateMachine` first.
-/

-- Derive and certify `FinishedSequence.swiftComponent` as Swift `FinishedSequenceCore`.
derive_swift FinishedSequence as "FinishedSequenceCore" [State, transition]
