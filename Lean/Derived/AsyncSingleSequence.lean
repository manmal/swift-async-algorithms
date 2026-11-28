import Derived.IteratorStateMachine
import Operators.AsyncSingleSequence.Model

derive_swift AsyncSingleSequence as "AsyncSingleSequenceCore" [State, transition]
