import Refinement.IteratorDriver
import Derived.CancellableContinuation
import Primitives.CancellableContinuation.Theorems

/-!
# CancellableContinuation Shell Refinement

In this file, we prove that the generated Swift methods `CancellableContinuation.send(_:)` and `CancellableContinuation.resume(returning:)` refine `CancellableContinuation.transition`.
Each theorem evaluates the exact `Swift.Decl` emitted by `Shells.cancellableContinuation` with `Swift.Interpreter` and links it to the validated `CancellableContinuationCore.transition`.

Main laws:
- `send_refines_transition`: for any encoded state and event, `send(_:)` updates `self.state` to the next state, logs the exact raw continuation resumptions, and returns `reportsDelivered` (or traps on `.trap`).
- `resume_refines_transition`: `resume(returning:)` behaves identically to `send(.resume(value))` on the continuation heap object.
-/

open Swift Transpiler Shells CancellableContinuation

set_option linter.unusedSimpArgs false

namespace Refinement

variable {Raw Success : Type} [Encode Raw] [Encode Success]

/--
The refinement proof uses `cancellationErrorValue` (an empty record) to model the runtime `CancellationError()` instance thrown by `send(_:)`.
-/
def cancellationErrorValue : Value :=
  .record []

/--
The refinement proof builds `continuationProgram` to wire `Core.transition` to `CancellableContinuation.transition.swiftDenotation` and `CancellationError` to `cancellationErrorValue`.
-/
def continuationProgram : Program :=
  { functions := [("Core.transition", CancellableContinuation.transition.swiftDenotation)],
    values := [("CancellationError", cancellationErrorValue)] }

/--
The refinement proof uses `sendDenotation` to evaluate the generated `CancellableContinuation.send(_:)` method under `continuationProgram`.
-/
def sendDenotation : MethodDenotation :=
  denoteMethod continuationProgram cancellableContinuation.send

/--
The refinement proof builds `resumeProgram` to bind unqualified `send` calls inside `resume(returning:)` to `sendDenotation`.
-/
def resumeProgram : Program :=
  { methods := [("send", sendDenotation)] }

/--
The refinement proof uses `resumeDenotation` to evaluate the generated `CancellableContinuation.resume(returning:)` method under `resumeProgram`.
-/
def resumeDenotation : MethodDenotation :=
  denoteMethod resumeProgram cancellableContinuation.resumeDeclaration

/--
The refinement proof uses `continuationObject` to represent a `CancellableContinuation` heap object whose single stored field `state` holds `encode state`.
-/
def continuationObject (state : State Raw Success) : Value :=
  .record [("state", encode state)]

/--
The refinement proof uses `sendOutcome` to state the expected `Outcome Value` of `send(_:)`: `.trapped message` on `.trap`, or `.completed (.boolean action.reportsDelivered)` otherwise.
-/
def sendOutcome : Action Raw Success → Outcome Value
  | .trap message => .trapped message
  | action => .completed (.boolean action.reportsDelivered)

/--
The refinement proof uses `sendResumptions` to list the zero or one raw continuation `Resumption` entries that `send(_:)` appends for `action`.
-/
def sendResumptions : Action Raw Success → List Resumption
  | .resume (.returning raw value) => [.returning (encode raw) (encode value)]
  | .resume (.throwing raw) => [.throwing (encode raw) cancellationErrorValue]
  | .deliver raw value => [.returning (encode raw) (encode value)]
  | _ => []

/--
The refinement proof uses `afterSend` to specify the post-call `Machine`: heap slot `address` holds the next state and `resumptions` appends `sendResumptions`.
-/
def afterSend (machine : Machine) (address : Nat) (state : State Raw Success) (event : Event Raw Success) : Machine :=
  { machine with
    heap := fun other =>
      if other = address then continuationObject (transition state event).2 else machine.heap other
    resumptions := machine.resumptions ++ sendResumptions (transition state event).1 }

/--
We restate `CancellableContinuation.transition.swift_validation` in the exact shape that `interpret_send` rewrites during symbolic execution.
-/
theorem continuation_transition_validated (state : State Raw Success) (event : Event Raw Success) :
    CancellableContinuation.transition.swiftDenotation [encode state, encode event] =
      .completed (encode (transition state event)) :=
  CancellableContinuation.transition.swift_validation state event

/--
We unfold `encode Action.nothing` to `.enumCase "nothing" []` for symbolic execution of `send(_:)`.
-/
theorem encode_nothing : encode (Action.nothing : Action Raw Success) = .enumCase "nothing" [] := rfl

/--
We unfold `encode (Action.resume (.returning raw value))` for symbolic execution of `send(_:)`.
-/
theorem encode_resume_returning (raw : Raw) (value : Success) :
    encode (Action.resume (.returning raw value)) =
      .enumCase "resume" [.enumCase "returning" [encode raw, encode value]] := rfl

/--
We unfold `encode (Action.resume (.throwing raw))` for symbolic execution of `send(_:)`.
-/
theorem encode_resume_throwing (raw : Raw) :
    encode (Action.resume (.throwing raw) : Action Raw Success) =
      .enumCase "resume" [.enumCase "throwing" [encode raw]] := rfl

/--
We unfold `encode (Action.report delivered)` for symbolic execution of `send(_:)`.
-/
theorem encode_report (delivered : Bool) :
    encode (Action.report delivered : Action Raw Success) = .enumCase "report" [.boolean delivered] := rfl

/--
We unfold `encode (Action.deliver raw value)` for symbolic execution of `send(_:)`.
-/
theorem encode_deliver (raw : Raw) (value : Success) :
    encode (Action.deliver raw value) = .enumCase "deliver" [encode raw, encode value] := rfl

/--
We unfold `encode (Action.trap message)` for symbolic execution of `send(_:)`.
-/
theorem encode_trap (message : String) :
    encode (Action.trap message : Action Raw Success) = .enumCase "trap" [.string message] := rfl

/--
The proof file defines `interpret_send` to unfold one full call of `sendDenotation` through `Swift.Interpreter` and `continuation_transition_validated`.
-/
syntax "interpret_send " "[" Lean.Parser.Tactic.simpArg,* "]" : tactic

macro_rules
  | `(tactic| interpret_send [$extra,*]) => `(tactic|
      simp [sendDenotation, denoteMethod, restoreLocals, cancellableContinuation, ContinuationShell.send,
        ContinuationShell.sendBody, lockedTransition, transitionStatements, callWithTrailingClosure, runBody,
        finishBody, execBlock, evalCondition, evalExpr, andThen, execLines, execStmt, evalArguments, readPlace,
        Expr.place, Machine.read, Machine.resolve, callStatic, Literal.value, call, Machine.bind, withScope,
        Machine.leaveScope, Pattern.bindingsAny, Pattern.bindings, Pattern.bindingsAll, execCases, leaveSwitch,
        project, projectMember, assign, store, Machine.write, writeFields, setFirst, readFields, encode_pair,
        caseLines, Machine.bindAll, List.lookup, invokeMethod, callMethod, labeled, leaveLock, releaseLock,
        storeAt, callNamed, callFunction, construct, continuationProgram, continuation_transition_validated,
        continuationObject, afterSend, sendOutcome, sendResumptions, Action.reportsDelivered, Machine.resume,
        encode_nothing, encode_resume_returning, encode_resume_throwing, encode_report, encode_deliver, encode_trap,
        $extra,*])

/--
We prove that generated `CancellableContinuation.send(_:)` refines `CancellableContinuation.transition`.

For a Swift engineer, this theorem guarantees that `send(_:)` updates `self.state` and calls raw `resume` outside the lock as modeled in Lean.
It also returns the exact `reportsDelivered` Boolean or traps on `.trap`.
The theorem assumes `Swift.Interpreter` sequential semantics, atomic `withLock`, that `machine.heap address` holds `continuationObject state`, and that `Core.transition` uses the validated Swift core.
-/
theorem send_refines_transition (machine : Machine) (address : Nat) (state : State Raw Success)
    (event : Event Raw Success) (stored : machine.heap address = continuationObject state) :
    sendDenotation (.reference address) [(none, encode event)] machine =
      (sendOutcome (transition state event).1, afterSend machine address state event) := by
  rcases step : transition state event with ⟨action, nextState⟩
  have stored' : machine.heap address = .record [("state", encode state)] := stored
  cases action with
  | nothing => interpret_send [step, stored']
  | resume resumption =>
    cases resumption with
    | returning raw value => interpret_send [step, stored']
    | throwing raw => interpret_send [step, stored']
  | report delivered => cases delivered <;> interpret_send [step, stored']
  | deliver raw value => interpret_send [step, stored']
  | trap message => interpret_send [step, stored']

/--
We unfold `encode (Event.resume value)` to `.enumCase "resume" [encode value]` for `resume_refines_transition`.
-/
theorem encode_resume_event (value : Success) :
    encode (Event.resume value : Event Raw Success) = .enumCase "resume" [encode value] := rfl

/--
We prove that generated `CancellableContinuation.resume(returning:)` refines `CancellableContinuation.transition state (.resume value)`.

For a Swift engineer, this theorem guarantees that `resume(returning:)` delegates cleanly to `send(.resume(value))` with the exact same state update, raw resumption log, and Boolean result.
The theorem assumes `Swift.Interpreter` sequential semantics, atomic `withLock`, and that `machine.heap address` holds `continuationObject state`.
-/
theorem resume_refines_transition (machine : Machine) (address : Nat) (state : State Raw Success) (value : Success)
    (stored : machine.heap address = continuationObject state) :
    resumeDenotation (.reference address) [(some "returning", encode value)] machine =
      (sendOutcome (transition state (.resume value)).1, afterSend machine address state (.resume value)) := by
  have sent := send_refines_transition { machine with locals := [("value", encode value), ("self", .reference address)] }
    address state (.resume value) stored
  rw [encode_resume_event] at sent
  simp [resumeDenotation, denoteMethod, ContinuationShell.resumeDeclaration, ContinuationShell.resumeBody, runBody,
    call, evalExpr, evalArguments, andThen, readPlace, Expr.place, Machine.read, Machine.resolve, List.lookup,
    readFields, callNamed, resumeProgram, labeled, sent, restoreLocals, afterSend]

end Refinement
