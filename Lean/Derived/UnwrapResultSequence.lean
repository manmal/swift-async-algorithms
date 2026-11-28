import Derived.IteratorStateMachine
import Operators.UnwrapResultSequence.Model

/-!
# Derived UnwrapResultSequence Core

In this file, we derive the certified Swift core `UnwrapResultSequenceCore` from `Operators.UnwrapResultSequence.Model`.
The command generates an `Encode` instance for `State`, translates `transition`, and proves `UnwrapResultSequence.transition.swift_validation`.
Because `UnwrapResultSequence` uses `Primitives.IteratorEvent` and `Primitives.IteratorAction`, this module imports `Derived.IteratorStateMachine` first.
-/

-- Derive and certify `UnwrapResultSequence.swiftComponent` as Swift `UnwrapResultSequenceCore`.
derive_swift UnwrapResultSequence as "UnwrapResultSequenceCore" [State, transition]
