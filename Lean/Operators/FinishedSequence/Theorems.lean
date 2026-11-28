import Primitives.IteratorStateMachine.Theorems
import Operators.FinishedSequence.Model

/-!
# Finished Sequence Theorems

In this file, we prove that `FinishedSequence` never pulls from an upstream iterator and always completes with `.finished`.

Main laws:
- The state machine obeys `PullsAtMost` with pull budget `0`.
- Every call to `callNext` returns `.finished` in zero pulls for any pull limit.
- Any finite sequence of calls returns a list of `some .finished`.
-/

open Primitives

namespace FinishedSequence

variable {UpstreamFailure : Type}

/--
For every event and state, the state machine obeys `PullsAtMost` with budget `0` because it never returns `.pull`.
-/
theorem pullsAtMost_zero (event : IteratorEvent Empty) (state : State) : PullsAtMost transition 0 event state :=
  pullsAtMost_of_not_pull transition (by cases event <;> simp [transition])

/--
For every pull limit and upstream iterator, the driver completes `callNext` with `.finished` in zero pulls and leaves `upstream` untouched.
-/
theorem callNext_finished (pullLimit : Nat) (state : State) (upstream : AsyncIterator Empty UpstreamFailure) :
    callNext transition pullLimit state upstream = .completed .finished state upstream 0 :=
  drive_of_finish transition pullLimit 0 upstream rfl

/--
When a Swift caller calls `next()` `count` times on `FinishedSequence`, every call returns `nil` (modeled as `some .finished`).
-/
theorem results_always_finished (pullLimit count : Nat) (state : State)
    (upstream : AsyncIterator Empty UpstreamFailure) :
    results (callStep transition pullLimit) count (state, upstream) = List.replicate count (some .finished) := by
  induction count with
  | zero => rfl
  | succ count induction =>
    rw [results, callStep_of_completed transition (callNext_finished pullLimit state upstream), induction,
      List.replicate_succ]

end FinishedSequence
