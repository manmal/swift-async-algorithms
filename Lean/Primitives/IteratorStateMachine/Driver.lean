import Coverage
import Primitives.AsyncIterator.Model
import Primitives.IteratorStateMachine.Model

/-!
# Iterator State Machine Driver Model

In this file, we model the `next()` driver loop that runs an iterator state machine against an upstream `AsyncIterator`.
In Swift, each generated iterator shell runs an unbounded `while true` loop until `transition` stops or upstream throws.
In Lean, the model takes a finite `pullLimit` fuel parameter so `drive` terminates structurally for every state machine.

Main definitions:
- `CallFailure`: distinguishes an operator's own failure from an upstream iterator failure.
- `CallResult`: the full result of one `next()` call, or `.pullLimitExceeded` if the pull limit runs out.
- `Transition`: the function signature shared by all iterator state machines.
- `drive`, `callNext`, and `callStep`: the single-call driver loop and its adapter for multi-call traces with `results`.
-/

namespace Primitives

/--
The driver uses `CallFailure` to separate errors raised by the operator from errors thrown by the upstream iterator.
-/
inductive CallFailure (Failure UpstreamFailure : Type) where
  /-- The operator state machine returned `.fail error`. -/
  | own (error : Failure)
  /-- The upstream iterator produced `.failure error` during a `.pull` action. -/
  | upstream (error : UpstreamFailure)
  deriving BEq, Repr

/--
The driver returns a `CallResult` after one execution of `drive` or `callNext`.
-/
inductive CallResult (State Output Failure UpstreamElement UpstreamFailure : Type) where
  /-- The call completed with `step`, the updated operator `state`, the updated `upstream` iterator, and the `pulls` count. -/
  | completed (step : IterationStep Output (CallFailure Failure UpstreamFailure)) (state : State)
      (upstream : AsyncIterator UpstreamElement UpstreamFailure) (pulls : Nat)
  /-- The state machine requested another `.pull` after `remainingPulls` reached `0`. -/
  | pullLimitExceeded

/--
You use `Transition` as the signature for any pure iterator state machine `transition` function.
-/
abbrev Transition (State UpstreamElement Output Failure : Type) :=
  State → IteratorEvent UpstreamElement → IteratorAction Output Failure × State

variable {State Output Failure UpstreamElement UpstreamFailure : Type}

instrumented
/--
When you run `drive`, the driver loops on `transition` until an action completes the call or the pull limit expires.

On `.emit`, `.finish`, or `.fail`, the driver stops immediately and returns `.completed` with the accumulated `pulls` count.
On `.pull`, the driver checks `remainingPulls`, calls `upstream.next`, and stops on upstream `.failure` or loops with `.pulled`.
-/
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

/--
When you run `callNext`, the driver starts `drive` with event `.next`, zero initial pulls, and budget `pullLimit`.
-/
def callNext (transition : Transition State UpstreamElement Output Failure) (pullLimit : Nat) (state : State)
    (upstream : AsyncIterator UpstreamElement UpstreamFailure) :
    CallResult State Output Failure UpstreamElement UpstreamFailure :=
  drive transition pullLimit 0 .next state upstream

instrumented
/--
You pass `callStep` to `results` and `stateAfter` to model repeated calls to `next()` on an iterator operator.

If `callNext` returns `.completed`, the driver yields `some step` and advances both operator state and upstream iterator.
If `callNext` returns `.pullLimitExceeded`, the driver yields `none` and keeps `position` unchanged.
-/
def callStep (transition : Transition State UpstreamElement Output Failure) (pullLimit : Nat)
    (position : State × AsyncIterator UpstreamElement UpstreamFailure) :
    Option (IterationStep Output (CallFailure Failure UpstreamFailure)) ×
      (State × AsyncIterator UpstreamElement UpstreamFailure) :=
  match callNext transition pullLimit position.1 position.2 with
  | .completed step state upstream _ => (some step, (state, upstream))
  | .pullLimitExceeded => (none, position)

end Primitives
