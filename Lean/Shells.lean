import Shells.Components

/-!
# Generated Swift Shells

In this file, we collect the six generated Swift shell source files produced from `Shells.Components`.
Each shell wraps one derived state machine core in a public Swift type (`CancellableContinuation`, `AsyncMutex`, `FinishedSequence`, `AsyncSingleSequence`, `AsyncPairwiseSequence`, or `UnwrapResultSequence`).

## Refinement Boundary

Each shell generator separates proved driver logic from trusted Swift runtime glue:
- **Proved by refinement theorems** (`Refinement`): `CancellableContinuation.send` and `resume(returning:)`, `Iterator.next(isolation:)` on all four sequence shells, and `LockedShell.advance`, synchronous `run`, `tryLock`, `unlock`, and the non-waiting fast path of asynchronous `run` on `AsyncMutex`.
- **Trusted without refinement theorems**: code that suspends a Swift task (`CancellableContinuation.wait`, `waitUnlessCancelled`, the `.wait` branch of asynchronous `run`, `AsyncMutex.lock`, `lockUnlessCancelled`, `withLock`, `withLockUnlessCancelled`), `Iterator.next()` forwarding wrappers, initializers, extensions, and `Synchronization.Mutex` lock atomicity.

Main definitions:
- `Shells.files`: the ordered list of all six generated `Swift.SourceFile` shells emitted by `lake exe transpile`.
-/

namespace Shells

/--
The `transpile` executable and `Tests.Shells` read `Shells.files` to emit and check all six generated Swift shell files.
-/
def files : List Swift.SourceFile := [
  cancellableContinuation.sourceFile,
  asyncMutex.sourceFile,
  finishedSequence.sourceFile,
  asyncSingleSequence.sourceFile,
  asyncPairwiseSequence.sourceFile,
  unwrapResultSequence.sourceFile
]

end Shells
