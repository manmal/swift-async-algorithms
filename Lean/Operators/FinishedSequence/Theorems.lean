import Primitives.IteratorStateMachine.Theorems
import Operators.FinishedSequence.Model

open Primitives

namespace FinishedSequence

variable {UpstreamFailure : Type}

theorem pullsAtMost_zero (event : IteratorEvent Empty) (state : State) : PullsAtMost transition 0 event state :=
  pullsAtMost_of_not_pull transition (by cases event <;> simp [transition])

theorem callNext_finished (pullLimit : Nat) (state : State) (upstream : AsyncIterator Empty UpstreamFailure) :
    callNext transition pullLimit state upstream = .completed .finished state upstream 0 :=
  drive_of_finish transition pullLimit 0 upstream rfl

theorem results_always_finished (pullLimit count : Nat) (state : State)
    (upstream : AsyncIterator Empty UpstreamFailure) :
    results (callStep transition pullLimit) count (state, upstream) = List.replicate count (some .finished) := by
  induction count with
  | zero => rfl
  | succ count induction =>
    rw [results, callStep_of_completed transition (callNext_finished pullLimit state upstream), induction,
      List.replicate_succ]

end FinishedSequence
