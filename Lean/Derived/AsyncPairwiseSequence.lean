import Derived.IteratorStateMachine
import Operators.AsyncPairwiseSequence.Model

/-!
# Derived AsyncPairwiseSequence Core

In this file, we derive the certified Swift core `AsyncPairwiseSequenceCore` from `Operators.AsyncPairwiseSequence.Model`.
The command generates an `Encode` instance for `State`, translates `transition`, and proves `AsyncPairwiseSequence.transition.swift_validation`.
Because `AsyncPairwiseSequence` uses `Primitives.IteratorEvent` and `Primitives.IteratorAction`, this module imports `Derived.IteratorStateMachine` first.
-/

-- Derive and certify `AsyncPairwiseSequence.swiftComponent` as Swift `AsyncPairwiseSequenceCore`.
derive_swift AsyncPairwiseSequence as "AsyncPairwiseSequenceCore" [State, transition]
