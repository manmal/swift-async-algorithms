import Refinement.IteratorDriver
import Derived.CancellableContinuation
import Primitives.CancellableContinuation.Theorems

open Swift Transpiler Shells CancellableContinuation

set_option linter.unusedSimpArgs false

namespace Refinement

variable {Raw Success : Type} [Encode Raw] [Encode Success]

def cancellationErrorValue : Value :=
  .record []

def continuationProgram : Program :=
  { functions := [("Core.transition", CancellableContinuation.transition.swiftDenotation)],
    values := [("CancellationError", cancellationErrorValue)] }

def sendDenotation : MethodDenotation :=
  denoteMethod continuationProgram cancellableContinuation.send

def resumeProgram : Program :=
  { methods := [("send", sendDenotation)] }

def resumeDenotation : MethodDenotation :=
  denoteMethod resumeProgram cancellableContinuation.resumeDeclaration

def continuationObject (state : State Raw Success) : Value :=
  .record [("state", encode state)]

def sendOutcome : Action Raw Success → Outcome Value
  | .trap message => .trapped message
  | action => .completed (.boolean action.reportsDelivered)

def sendResumptions : Action Raw Success → List Resumption
  | .resume (.returning raw value) => [.returning (encode raw) (encode value)]
  | .resume (.throwing raw) => [.throwing (encode raw) cancellationErrorValue]
  | .deliver raw value => [.returning (encode raw) (encode value)]
  | _ => []

def afterSend (machine : Machine) (address : Nat) (state : State Raw Success) (event : Event Raw Success) : Machine :=
  { machine with
    heap := fun other =>
      if other = address then continuationObject (transition state event).2 else machine.heap other
    resumptions := machine.resumptions ++ sendResumptions (transition state event).1 }

theorem continuation_transition_validated (state : State Raw Success) (event : Event Raw Success) :
    CancellableContinuation.transition.swiftDenotation [encode state, encode event] =
      .completed (encode (transition state event)) :=
  CancellableContinuation.transition.swift_validation state event

theorem encode_nothing : encode (Action.nothing : Action Raw Success) = .enumCase "nothing" [] := rfl

theorem encode_resume_returning (raw : Raw) (value : Success) :
    encode (Action.resume (.returning raw value)) =
      .enumCase "resume" [.enumCase "returning" [encode raw, encode value]] := rfl

theorem encode_resume_throwing (raw : Raw) :
    encode (Action.resume (.throwing raw) : Action Raw Success) =
      .enumCase "resume" [.enumCase "throwing" [encode raw]] := rfl

theorem encode_report (delivered : Bool) :
    encode (Action.report delivered : Action Raw Success) = .enumCase "report" [.boolean delivered] := rfl

theorem encode_deliver (raw : Raw) (value : Success) :
    encode (Action.deliver raw value) = .enumCase "deliver" [encode raw, encode value] := rfl

theorem encode_trap (message : String) :
    encode (Action.trap message : Action Raw Success) = .enumCase "trap" [.string message] := rfl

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

theorem encode_resume_event (value : Success) :
    encode (Event.resume value : Event Raw Success) = .enumCase "resume" [encode value] := rfl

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
