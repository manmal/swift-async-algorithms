import Primitives.AsyncIterator.Theorems
import Primitives.IteratorStateMachine.Theorems
import Primitives.CancellableContinuation.Theorems
import Primitives.LockedStateMachine.Theorems
import Operators.FinishedSequence.Theorems
import Operators.AsyncSingleSequence.Theorems
import Operators.AsyncPairwiseSequence.Theorems
import Operators.UnwrapResultSequence.Theorems
import Operators.AsyncMutex.Theorems
import Refinement

/-!
# Complete Verification Suite

In this file, we import every primitive proof module, every operator proof module, and `Refinement`.
Building `Theorems` forces the Lean kernel to verify all state machine safety laws, pull-limit budgets, validation theorems, and shell refinement theorems in one target.
-/
