import Coverage
import Primitives.AsyncIterator.Model
import Primitives.IteratorStateMachine.Model

namespace Primitives

inductive CallFailure (Failure UpstreamFailure : Type) where
  | own (error : Failure)
  | upstream (error : UpstreamFailure)
  deriving BEq, Repr

inductive CallResult (State Output Failure UpstreamElement UpstreamFailure : Type) where
  | completed (step : IterationStep Output (CallFailure Failure UpstreamFailure)) (state : State)
      (upstream : AsyncIterator UpstreamElement UpstreamFailure) (pulls : Nat)
  | pullLimitExceeded

abbrev Transition (State UpstreamElement Output Failure : Type) :=
  State → IteratorEvent UpstreamElement → IteratorAction Output Failure × State

variable {State Output Failure UpstreamElement UpstreamFailure : Type}

instrumented
def drive (transition : Transition State UpstreamElement Output Failure) :
    Nat → Nat → IteratorEvent UpstreamElement → State → AsyncIterator UpstreamElement UpstreamFailure →
      CallResult State Output Failure UpstreamElement UpstreamFailure
  | remainingPulls, pulls, event, state, upstream =>
    match transition state event with
    | (.emit output, state) => .completed (.element output) state upstream pulls
    | (.finish, state) => .completed .finished state upstream pulls
    | (.fail error, state) => .completed (.failure (.own error)) state upstream pulls
    | (.pull, state) =>
      match remainingPulls with
      | 0 => .pullLimitExceeded
      | remaining + 1 =>
        match upstream.next with
        | (.element element, upstream) =>
          drive transition remaining (pulls + 1) (.pulled (some element)) state upstream
        | (.finished, upstream) => drive transition remaining (pulls + 1) (.pulled none) state upstream
        | (.failure error, upstream) => .completed (.failure (.upstream error)) state upstream (pulls + 1)

def callNext (transition : Transition State UpstreamElement Output Failure) (pullLimit : Nat) (state : State)
    (upstream : AsyncIterator UpstreamElement UpstreamFailure) :
    CallResult State Output Failure UpstreamElement UpstreamFailure :=
  drive transition pullLimit 0 .next state upstream

instrumented
def callStep (transition : Transition State UpstreamElement Output Failure) (pullLimit : Nat)
    (position : State × AsyncIterator UpstreamElement UpstreamFailure) :
    Option (IterationStep Output (CallFailure Failure UpstreamFailure)) ×
      (State × AsyncIterator UpstreamElement UpstreamFailure) :=
  match callNext transition pullLimit position.1 position.2 with
  | .completed step state upstream _ => (some step, (state, upstream))
  | .pullLimitExceeded => (none, position)

end Primitives
