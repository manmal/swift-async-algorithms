import Derived.IteratorStateMachine
import Operators.AsyncPairwiseSequence.Model

derive_swift AsyncPairwiseSequence as "AsyncPairwiseSequenceCore" [State, transition]
