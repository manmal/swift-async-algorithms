import Refinement.IteratorShells
import Refinement.ContinuationShell
import Refinement.LockedDriver
import Refinement.LockedShell
import Refinement.AsyncMutexShell

/-!
# Shell Refinement Proofs

In this file, we re-export all refinement modules that connect the generated Swift shells under `Swift.Interpreter` to the Lean driver models.
In `Derived`, we prove that each generated pure `transition` function matches Lean.
In `Refinement`, we prove that the surrounding Swift shell driver loops match the Lean driver models step for step.

Included modules:
- `Refinement.IteratorDriver` and `Refinement.IteratorShells`: generic and concrete refinement proofs for `Iterator.next(isolation:)` on all four `AsyncSequence` shells.
- `Refinement.ContinuationShell`: refinement proofs for `CancellableContinuation.send(_:)` and `resume(returning:)`.
- `Refinement.LockedDriver`, `Refinement.LockedShell`, and `Refinement.AsyncMutexShell`: generic and concrete refinement proofs for `LockedShell.advance`, synchronous `run`, `tryLock`, `unlock`, and non-waiting asynchronous `run`.
-/
