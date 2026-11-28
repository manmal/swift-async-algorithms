import Operators.FinishedSequence.Model
import Operators.AsyncSingleSequence.Model
import Operators.AsyncPairwiseSequence.Model
import Operators.UnwrapResultSequence.Model
import Operators.AsyncMutex.Model

/-!
# Operator State Machine Models

In this file, we re-export all five pure operator state machine models in `Operators/`.
The models define `FinishedSequence`, `AsyncSingleSequence`, `AsyncPairwiseSequence`, `UnwrapResultSequence`, and `AsyncMutex` inside the transpilable Lean subset.
The transpiler derives Swift cores from these models in `Derived`, and `Theorems` collects their separate proof modules.
-/
