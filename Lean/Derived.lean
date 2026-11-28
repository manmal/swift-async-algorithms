import Derived.IteratorStateMachine
import Derived.LockedStateMachine
import Derived.CancellableContinuation
import Derived.FinishedSequence
import Derived.AsyncSingleSequence
import Derived.AsyncPairwiseSequence
import Derived.UnwrapResultSequence
import Derived.AsyncMutex

/-!
# Derived Swift Components

In this file, we collect all eight certified Swift components derived from Lean state machine models.
Before this file exports `Derived.components`, the `require_validated_models` check audits every derived model module.
Every user function must have a clean `swift_validation` theorem with no extra axioms.

Main definitions:
- `Derived.components`: ordered list of the eight certified `Transpiler.Component` values emitted by `Shells.Components`.
-/

-- Enforce at build time that every function in every derived model file has a clean validation proof.
require_validated_models

namespace Derived

/--
The shell generator and the `transpile` executable read `Derived.components` to emit all eight certified Swift core components.
-/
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
