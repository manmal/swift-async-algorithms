import Transpiler
import Primitives.CancellableContinuation.Model

derive_swift CancellableContinuation as "CancellableContinuationCore" [State, Event, Resumption, Action, transition]
