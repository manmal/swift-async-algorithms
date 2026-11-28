import Derived.IteratorStateMachine
import Derived.LockedStateMachine
import Derived.CancellableContinuation
import Derived.FinishedSequence
import Derived.AsyncSingleSequence
import Derived.AsyncPairwiseSequence
import Derived.UnwrapResultSequence
import Derived.AsyncMutex

require_validated_models

namespace Derived

def components : List Transpiler.Component := [
  Primitives.swiftComponent,
  LockedStateMachine.swiftComponent,
  CancellableContinuation.swiftComponent,
  FinishedSequence.swiftComponent,
  AsyncSingleSequence.swiftComponent,
  AsyncPairwiseSequence.swiftComponent,
  UnwrapResultSequence.swiftComponent,
  AsyncMutex.swiftComponent
]

end Derived
