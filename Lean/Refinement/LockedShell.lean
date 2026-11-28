import Refinement.ContinuationShell
import Refinement.LockedDriver

/-!
# Generic Locked Shell Refinement

In this file, we prove generically that a generated `LockedShell` evaluated by `Swift.Interpreter` refines `LockedStateMachine.driveTask` and `System.signal`.
The heap maps address `0` to the locked component object and address `handle + 1` to `CancellableContinuation` handle `handle`.

Main laws:
- `send_refines_signal`: calling `CancellableContinuation.send` on handle `handle` refines `System.signal`.
- `advance_refines_driveTask`: `LockedShell.advance` produces the exact `AdvanceStop`, updated heap, and raw continuation resumption log of `driveTask`.
- `synchronousRun_refines_driveTask`: synchronous `run(_:)` returns output, throws failure, or traps on `.wait` or `.trap`.
- `asynchronousRun_refines_driveTask_without_wait`: asynchronous `run(_:)` matches `driveTask` whenever `advance` stops without `.wait`.
- `synchronousMethod_refines_driveTask`: any synchronous `LockedMethod` with `failure = .impossible` refines `driveTask`.
-/

open Swift Transpiler Shells LockedStateMachine

set_option linter.unusedSimpArgs false

namespace Refinement

variable {State Event Output Failure Context : Type}
  [Encode State] [Encode Event] [Encode Output] [Encode Failure] [Encode Context]

/--
The refinement proof uses `handleValue` to encode continuation handle `handle : Nat` as heap `.reference (handle + 1)` (leaving address `0` for the locked component).
-/
def handleValue (handle : Nat) : Value :=
  .reference (handle + 1)

/--
The refinement proof uses `rawEncoding` to encode waiter task indices inside `CancellableContinuation` as `.opaque` values.
-/
@[instance_reducible]
def rawEncoding : Encode Nat :=
  ⟨.opaque⟩

/--
The refinement proof uses `continuationValue` to encode one `CancellableContinuation.State Nat Unit` as a heap object via `rawEncoding`.
-/
def continuationValue (state : CancellableContinuation.State Nat Unit) : Value :=
  @continuationObject Nat Unit rawEncoding _ state

/--
The refinement proof uses `continuationResumptions` to compute the `List Resumption` produced by a `CancellableContinuation.Action Nat Unit`.
-/
def continuationResumptions (action : CancellableContinuation.Action Nat Unit) : List Resumption :=
  @sendResumptions Nat Unit rawEncoding _ action

/--
The refinement proof uses `lockedObject` to represent the locked component object at heap address `0` with field `"state"` holding `encode state`.
-/
def lockedObject (state : State) : Value :=
  .record [("state", encode state)]

/--
The refinement proof uses `systemHeap` to lay out a `LockedStateMachine.System` on the Swift heap: address `0` holds `system.component`, and `address + 1` holds `system.continuations address`.
-/
def systemHeap (system : System State Event Output Failure Context) : Nat → Value
  | 0 => lockedObject system.component
  | address + 1 => continuationValue (system.continuations address)

/--
The refinement proof uses `systemMachine` to build a `Machine` whose heap matches `systemHeap system`, whose `nextAddress` is `system.nextHandle + 1`, and whose log is `resumptions`.
-/
def systemMachine (base : Machine) (system : System State Event Output Failure Context)
    (resumptions : List Resumption) : Machine :=
  { base with heap := systemHeap system, nextAddress := system.nextHandle + 1, resumptions := resumptions }

/--
The refinement proof uses `advanceLoopMachine` to set the locals `event`, `firstEvent`, and `self` (address `0`) at the start of each `advance` loop iteration.
-/
def advanceLoopMachine (base : Machine) (event firstEvent : Value) (system : System State Event Output Failure Context)
    (resumptions : List Resumption) : Machine :=
  { systemMachine base system resumptions with
    locals := [("event", event), ("firstEvent", firstEvent), ("self", .reference 0)] }

/--
The refinement proof uses `encodeAction` to encode `LockedStateMachine.Action` with continuation handles mapped through `handleValue`.
-/
def encodeAction : Action Output Failure Nat Context → Value
  | .complete output => .enumCase "complete" [encode output]
  | .fail error => .enumCase "fail" [encode error]
  | .trap message => .enumCase "trap" [.string message]
  | .create context => .enumCase "create" [encode context]
  | .wait handle cancellable context => .enumCase "wait" [handleValue handle, .boolean cancellable, encode context]
  | .resume handle context => .enumCase "resume" [handleValue handle, encode context]

/--
The refinement proof builds `lockedProgram` with `Core.transition`, class prototype `CancellableContinuation` (starting `.idle`), method `resume` (`resumeDenotation`), and `loopLimit`.
-/
def lockedProgram (denotation : List Value → Outcome Value) (loopLimit : Nat) : Program :=
  { functions := [("Core.transition", denotation)],
    classes := [("CancellableContinuation", continuationValue .idle)],
    methods := [("resume", resumeDenotation)],
    loopLimit := loopLimit }

/--
The refinement proof uses `stopValue` to map a non-trapping `AdvanceStop` to the Swift `Stop` enum value returned by `advance(_:)`.
-/
def stopValue : AdvanceStop Output Failure Context → Value
  | .complete output => .enumCase "complete" [encode output]
  | .fail error => .enumCase "fail" [encode error]
  | .wait handle cancellable context => .enumCase "wait" [handleValue handle, .boolean cancellable, encode context]
  | .trap message => .string message

/--
The refinement proof uses `stopOutcome` to map `AdvanceStop` to the expected `Outcome Value` of `advance(_:)`.
-/
def stopOutcome : AdvanceStop Output Failure Context → Outcome Value
  | .trap message => .trapped message
  | stop => .completed (stopValue stop)

/--
The refinement proof uses `loopOutcome` to map `AdvanceStop` to the expected `Outcome Flow` from `iterate` inside `advance(_:)`.
-/
def loopOutcome : AdvanceStop Output Failure Context → Outcome Flow
  | .trap message => .trapped message
  | stop => .completed (.returned (stopValue stop))

omit [Encode State] [Encode Event] [Encode Output] [Encode Failure] [Encode Context] in
/--
We observe that `System.setTask` leaves `continuations` unchanged.
-/
theorem system_setTask_continuations (system : System State Event Output Failure Context) (task : Nat)
    (value : Task Event Output Failure Context) : (system.setTask task value).continuations = system.continuations := rfl

omit [Encode State] [Encode Event] [Encode Output] [Encode Failure] [Encode Context] in
/--
We observe that `System.setTask` leaves `component` unchanged.
-/
theorem system_setTask_component (system : System State Event Output Failure Context) (task : Nat)
    (value : Task Event Output Failure Context) : (system.setTask task value).component = system.component := rfl

omit [Encode State] [Encode Event] [Encode Output] [Encode Failure] [Encode Context] in
/--
We observe that `System.setTask` leaves `nextHandle` unchanged.
-/
theorem system_setTask_nextHandle (system : System State Event Output Failure Context) (task : Nat)
    (value : Task Event Output Failure Context) : (system.setTask task value).nextHandle = system.nextHandle := rfl

omit [Encode Event] [Encode Output] [Encode Failure] [Encode Context] in
/--
We prove that updating address `0` of `systemHeap system` to `lockedObject target.component` equals `systemHeap target` when `continuations` match.
-/
theorem systemHeap_of_written (system target : System State Event Output Failure Context) (written : Value)
    (component : written = lockedObject target.component) (continuations : target.continuations = system.continuations) :
    (fun other => if other = 0 then written else systemHeap system other) = systemHeap target := by
  funext other
  cases other <;> simp [systemHeap, component, continuations]

omit [Encode State] [Encode Event] [Encode Output] [Encode Failure] [Encode Context] in
/--
We prove that the action returned by `System.signal` equals the action returned by `CancellableContinuation.transition` on `system.continuations handle`.
-/
theorem signal_action (system : System State Event Output Failure Context) (handle : Nat)
    (event : CancellableContinuation.Event Nat Unit) :
    (system.signal handle event).1 = (CancellableContinuation.transition (system.continuations handle) event).1 := by
  unfold System.signal
  split <;> rfl

omit [Encode State] [Encode Event] [Encode Output] [Encode Failure] [Encode Context] in
/--
We specialize `resume_refines_transition` to `CancellableContinuation<Void>` with `rawEncoding` for use inside `advanceLoopStep_of_resume`.
-/
theorem resume_continuation (machine : Machine) (address : Nat) (state : CancellableContinuation.State Nat Unit)
    (stored : machine.heap address = continuationValue state) :
    resumeDenotation (.reference address) [(some "returning", .tuple [])] machine =
      (@sendOutcome Nat Unit (CancellableContinuation.transition state (.resume ())).1,
        { machine with
          heap := fun other =>
            if other = address then continuationValue (CancellableContinuation.transition state (.resume ())).2
            else machine.heap other
          resumptions :=
            machine.resumptions ++ continuationResumptions (CancellableContinuation.transition state (.resume ())).1 }) :=
  @resume_refines_transition Nat Unit rawEncoding _ machine address state () stored

section SystemFacts

omit [Encode State] [Encode Event] [Encode Output] [Encode Failure] [Encode Context]

variable (component : Component State Event Output Failure Context)
  (system : System State Event Output Failure Context)

/--
We prove that `System.settle` leaves `continuations`, `component`, and `nextHandle` unchanged.
-/
theorem settle_preserves (task : Nat) (action : CancellableContinuation.Action Nat Unit)
    (phase : Phase Event Context) :
    (system.settle task action phase).continuations = system.continuations ∧
      (system.settle task action phase).component = system.component ∧
      (system.settle task action phase).nextHandle = system.nextHandle := by
  unfold System.settle
  split <;> exact ⟨rfl, rfl, rfl⟩

/--
We prove that `System.signal` updates only `continuations` at `handle` and leaves `component` and `nextHandle` unchanged.
-/
theorem signal_changes (handle : Nat) (event : CancellableContinuation.Event Nat Unit) :
    (system.signal handle event).2.continuations =
        updateAt system.continuations handle (CancellableContinuation.transition (system.continuations handle) event).2 ∧
      (system.signal handle event).2.component = system.component ∧
      (system.signal handle event).2.nextHandle = system.nextHandle := by
  unfold System.signal
  split <;> exact ⟨rfl, rfl, rfl⟩

/--
We prove that `System.afterResume` updates `continuations` at `handle` via `CancellableContinuation.transition ... (.resume ())`.
-/
theorem afterResume_continuations (task handle : Nat) (context : Context) :
    (system.afterResume component task handle context).continuations =
      updateAt system.continuations handle
        (CancellableContinuation.transition (system.continuations handle) (.resume ())).2 := by
  simp only [System.afterResume, (settle_preserves _ _ _ _).1, (signal_changes _ _ _).1]

/--
We prove that `System.afterResume` preserves `system.component`.
-/
theorem afterResume_component (task handle : Nat) (context : Context) :
    (system.afterResume component task handle context).component = system.component := by
  simp only [System.afterResume, (settle_preserves _ _ _ _).2.1, (signal_changes _ _ _).2.1]

/--
We prove that `System.afterResume` preserves `system.nextHandle`.
-/
theorem afterResume_nextHandle (task handle : Nat) (context : Context) :
    (system.afterResume component task handle context).nextHandle = system.nextHandle := by
  simp only [System.afterResume, (settle_preserves _ _ _ _).2.2, (signal_changes _ _ _).2.2]

end SystemFacts

/--
The proof file defines `interpret_advance` to unfold one iteration of `LockedShell.advanceLoopBody` under `Swift.Interpreter`.
-/
syntax "interpret_advance " "[" Lean.Parser.Tactic.simpArg,* "]" : tactic

macro_rules
  | `(tactic| interpret_advance [$extra,*]) => `(tactic|
      simp [loopStep, LockedShell.advanceLoopBody, lockedTransition, transitionStatements, callWithTrailingClosure,
        evalCondition, evalExpr, andThen, execLines, execStmt, evalArguments, readPlace, Expr.place, Machine.read,
        Machine.resolve, callStatic, Literal.value, call, Machine.bind, withScope, Machine.leaveScope,
        Pattern.bindingsAny, Pattern.bindings, Pattern.bindingsAll, execCases, execBlock, leaveSwitch, project,
        projectMember, assign, store, Machine.write, writeFields, setFirst, readFields, caseLines, Machine.bindAll,
        List.lookup, invokeMethod, callMethod, labeled, leaveLock, releaseLock, storeAt, callNamed, callFunction,
        construct, instantiate, allocate, lockedProgram, advanceLoopMachine, systemMachine, systemHeap, lockedObject,
        encodeAction, handleValue, transitionStep, system_setTask_continuations, system_setTask_component,
        system_setTask_nextHandle, evalAll, $extra,*])

section Steps

variable (shell : LockedShell) (component : Component State Event Output Failure Context)
  (denotation : List Value → Outcome Value) (loopLimit : Nat) (base : Machine) (firstEvent : Value)
  (resumptions : List Resumption) (task : Nat)

/--
We prove that one `advance` iteration on a `.complete output` action updates heap address `0` and returns `.complete(output)`.
-/
theorem advanceLoopStep_of_complete
    (validated : ∀ state event, denotation [encode state, encode event] =
      .completed (.tuple [encodeAction (component.transition state event).1, encode (component.transition state event).2]))
    (system : System State Event Output Failure Context) (event : Event) (output : Output)
    (action : (component.transition system.component event).1 = .complete output) :
    loopStep (lockedProgram denotation loopLimit) shell.advanceLoopBody
        (advanceLoopMachine base (encode event) firstEvent system resumptions) =
      (.completed (.returned (stopValue (AdvanceStop.complete output : AdvanceStop Output Failure Context))),
        advanceLoopMachine base (encode event) firstEvent (transitionStep component system task event) resumptions) := by
  interpret_advance [validated, action, stopValue]
  funext other
  cases other <;> simp [systemHeap, lockedObject, system_setTask_component, system_setTask_continuations]

/--
We prove that one `advance` iteration on a `.fail error` action updates heap address `0` and returns `.fail(error)`.
-/
theorem advanceLoopStep_of_fail
    (validated : ∀ state event, denotation [encode state, encode event] =
      .completed (.tuple [encodeAction (component.transition state event).1, encode (component.transition state event).2]))
    (system : System State Event Output Failure Context) (event : Event) (error : Failure)
    (action : (component.transition system.component event).1 = .fail error) :
    loopStep (lockedProgram denotation loopLimit) shell.advanceLoopBody
        (advanceLoopMachine base (encode event) firstEvent system resumptions) =
      (.completed (.returned (stopValue (AdvanceStop.fail error : AdvanceStop Output Failure Context))),
        advanceLoopMachine base (encode event) firstEvent (transitionStep component system task event) resumptions) := by
  interpret_advance [validated, action, stopValue]
  funext other
  cases other <;> simp [systemHeap, lockedObject, system_setTask_component, system_setTask_continuations]

/--
We prove that one `advance` iteration on a `.wait` action updates heap address `0` and returns `.wait(handle, cancellable, context)`.
-/
theorem advanceLoopStep_of_wait
    (validated : ∀ state event, denotation [encode state, encode event] =
      .completed (.tuple [encodeAction (component.transition state event).1, encode (component.transition state event).2]))
    (system : System State Event Output Failure Context) (event : Event) (handle : Nat) (cancellable : Bool)
    (context : Context) (action : (component.transition system.component event).1 = .wait handle cancellable context) :
    loopStep (lockedProgram denotation loopLimit) shell.advanceLoopBody
        (advanceLoopMachine base (encode event) firstEvent system resumptions) =
      (.completed (.returned
          (stopValue (AdvanceStop.wait handle cancellable context : AdvanceStop Output Failure Context))),
        advanceLoopMachine base (encode event) firstEvent (transitionStep component system task event) resumptions) := by
  interpret_advance [validated, action, stopValue]
  funext other
  cases other <;> simp [systemHeap, lockedObject, system_setTask_component, system_setTask_continuations]

/--
We prove that one `advance` iteration on a `.trap message` action updates heap address `0` and traps with `message`.
-/
theorem advanceLoopStep_of_trap
    (validated : ∀ state event, denotation [encode state, encode event] =
      .completed (.tuple [encodeAction (component.transition state event).1, encode (component.transition state event).2]))
    (system : System State Event Output Failure Context) (event : Event) (message : String)
    (action : (component.transition system.component event).1 = .trap message) :
    loopStep (lockedProgram denotation loopLimit) shell.advanceLoopBody
        (advanceLoopMachine base (encode event) firstEvent system resumptions) =
      (.trapped message,
        advanceLoopMachine base (encode event) firstEvent (transitionStep component system task event) resumptions) := by
  interpret_advance [validated, action]
  funext other
  cases other <;> simp [systemHeap, lockedObject, system_setTask_component, system_setTask_continuations]

/--
We prove that one `advance` iteration on a `.create context` action allocates a fresh `.idle` continuation at `system.nextHandle + 1` and updates `event` to `.created`.
-/
theorem advanceLoopStep_of_create (handleArguments : List Ty)
    (handleIsContinuation : shell.handle = .named "CancellableContinuation" handleArguments)
    (createdEncoding : ∀ handle context,
      encode (component.created handle context) = .enumCase "created" [handleValue handle, encode context])
    (validated : ∀ state event, denotation [encode state, encode event] =
      .completed (.tuple [encodeAction (component.transition state event).1, encode (component.transition state event).2]))
    (system : System State Event Output Failure Context) (event : Event) (context : Context)
    (action : (component.transition system.component event).1 = .create context)
    (fresh : system.continuations system.nextHandle = .idle) :
    loopStep (lockedProgram denotation loopLimit) shell.advanceLoopBody
        (advanceLoopMachine base (encode event) firstEvent system resumptions) =
      (.completed .next,
        advanceLoopMachine base (encode (component.created system.nextHandle context)) firstEvent
          (createStep component (transitionStep component system task event) task context) resumptions) := by
  interpret_advance [validated, action, handleIsContinuation, createdEncoding, createStep]
  funext other
  rcases other with _ | address
  · simp [systemHeap, lockedObject, system_setTask_component, system_setTask_continuations]
  · by_cases same : address = system.nextHandle
    · subst same
      simp [systemHeap, system_setTask_continuations, fresh]
    · simp [systemHeap, system_setTask_continuations, same]

/--
We prove that one `advance` iteration on `.resume handle context` calls `handle.resume(returning: ())` and updates the continuation heap slot and resumption log.
The iteration then either traps or sets `event` to `.resumed`.
-/
theorem advanceLoopStep_of_resume
    (resumedEncoding : ∀ handle delivered context, encode (component.resumed handle delivered context) =
      .enumCase "resumed" [handleValue handle, .boolean delivered, encode context])
    (validated : ∀ state event, denotation [encode state, encode event] =
      .completed (.tuple [encodeAction (component.transition state event).1, encode (component.transition state event).2]))
    (system : System State Event Output Failure Context) (event : Event) (handle : Nat) (context : Context)
    (action : (component.transition system.component event).1 = .resume handle context) :
    loopStep (lockedProgram denotation loopLimit) shell.advanceLoopBody
        (advanceLoopMachine base (encode event) firstEvent system resumptions) =
      match (CancellableContinuation.transition (system.continuations handle) (.resume ())).1 with
      | .trap message =>
        (.trapped message,
          advanceLoopMachine base (encode event) firstEvent
            ((transitionStep component system task event).afterResume component task handle context) resumptions)
      | continuationAction =>
        (.completed .next,
          advanceLoopMachine base (encode (component.resumed handle continuationAction.reportsDelivered context))
            firstEvent ((transitionStep component system task event).afterResume component task handle context)
            (resumptions ++ continuationResumptions continuationAction)) := by
  rcases signalled : CancellableContinuation.transition (system.continuations handle) (.resume ()) with
    ⟨continuationAction, continuationState⟩
  have resumed := resume_continuation (address := handle + 1) (state := system.continuations handle)
  rw [signalled] at resumed
  cases continuationAction <;>
    interpret_advance [validated, action, resumed, sendOutcome, CancellableContinuation.Action.reportsDelivered,
      resumedEncoding, afterResume_continuations, afterResume_component, afterResume_nextHandle, signalled,
      continuationResumptions, sendResumptions] <;>
    (funext other
     rcases other with _ | address
     · simp [systemHeap, lockedObject, afterResume_component, transitionStep, system_setTask_component]
     · by_cases same : address = handle
       · subst same
         simp [systemHeap, afterResume_continuations, transitionStep, system_setTask_continuations, signalled,
           updateAt]
       · simp [systemHeap, afterResume_continuations, transitionStep, system_setTask_continuations, updateAt, same])

end Steps

omit [Encode Event] [Encode Output] [Encode Failure] [Encode Context] in
/--
We prove that running `CancellableContinuation.send(_:)` on heap address `handle + 1` refines `System.signal system handle event`.

For a Swift engineer, this theorem connects the continuation shell directly to the handle bank inside `LockedStateMachine.System`.
The theorem assumes `Swift.Interpreter` sequential semantics and a heap laid out by `systemMachine`.
-/
theorem send_refines_signal (base : Machine) (system : System State Event Output Failure Context) (handle : Nat)
    (event : CancellableContinuation.Event Nat Unit) (resumptions : List Resumption) :
    sendDenotation (.reference (handle + 1)) [(none, @encode _ (@CancellableContinuation.Event.instEncode Nat Unit
        rawEncoding _) event)] (systemMachine base system resumptions) =
      (@sendOutcome Nat Unit (system.signal handle event).1,
        systemMachine base (system.signal handle event).2
          (resumptions ++ continuationResumptions (system.signal handle event).1)) := by
  rw [@send_refines_transition Nat Unit rawEncoding _ (systemMachine base system resumptions) (handle + 1)
    (system.continuations handle) event rfl, signal_action]
  obtain ⟨continuations, component, nextHandle⟩ := signal_changes system handle event
  simp only [afterSend, systemMachine, nextHandle, continuationResumptions, Prod.mk.injEq, true_and]
  congr 1
  funext other
  rcases other with _ | address
  · simp [systemHeap, component]
  · by_cases same : address = handle
    · subst same
      simp [systemHeap, continuations, updateAt, continuationValue]
    · simp [systemHeap, continuations, updateAt, same]

section Advance

variable (shell : LockedShell) (component : Component State Event Output Failure Context)
  (denotation : List Value → Outcome Value) (handleArguments : List Ty)
  (permitted : System State Event Output Failure Context → Nat → Event → Prop)
  (Invariant : System State Event Output Failure Context → Prop) (task : Nat) (base : Machine)

/--
We prove by induction on `fuel` that `iterate fuel` over `shell.advanceLoopBody` refines `driveTask` across arbitrary `.create` and `.resume` chains.
-/
theorem iterate_refines_driveTask
    (handleIsContinuation : shell.handle = .named "CancellableContinuation" handleArguments)
    (createdEncoding : ∀ handle context,
      encode (component.created handle context) = .enumCase "created" [handleValue handle, encode context])
    (resumedEncoding : ∀ handle delivered context, encode (component.resumed handle delivered context) =
      .enumCase "resumed" [handleValue handle, .boolean delivered, encode context])
    (validated : ∀ state event, denotation [encode state, encode event] =
      .completed (.tuple [encodeAction (component.transition state event).1, encode (component.transition state event).2]))
    (invariantStep : ∀ first second, Invariant first → Step component permitted first second → Invariant second)
    (invariantFresh : ∀ system, Invariant system → system.continuations system.nextHandle = .idle)
    (loopLimit : Nat) (firstEvent : Value) :
    ∀ (fuel : Nat) (system : System State Event Output Failure Context) (event : Event)
      (resumptions : List Resumption) (stop : AdvanceStop Output Failure Context)
      (final : System State Event Output Failure Context) (actions : List (CancellableContinuation.Action Nat Unit)),
      Invariant system → (system.tasks task).phase = .running event →
      driveTask component task fuel system event = some (stop, final, actions) →
      ∃ lastEvent, iterate fuel (loopStep (lockedProgram denotation loopLimit) shell.advanceLoopBody)
          (advanceLoopMachine base (encode event) firstEvent system resumptions) =
        (loopOutcome stop,
          advanceLoopMachine base lastEvent firstEvent final (resumptions ++ actions.flatMap continuationResumptions)) := by
  intro fuel
  induction fuel with
  | zero => intro system event resumptions stop final actions _ _ driven; cases driven
  | succ fuel induction =>
    intro system event resumptions stop final actions invariant running driven
    have transitioned := transitionStep_is_step component permitted system task event running
    have transitionedInvariant := invariantStep _ _ invariant transitioned
    rcases action : (component.transition system.component event).1 with
      output | error | message | context | ⟨handle, cancellable, context⟩ | ⟨handle, context⟩ <;>
      simp only [driveTask, action, Option.some.injEq, Prod.mk.injEq] at driven
    · obtain ⟨rfl, rfl, rfl⟩ := driven
      refine ⟨encode event, ?_⟩
      simp [iterate, advanceLoopStep_of_complete shell component denotation loopLimit base firstEvent resumptions task
        validated system event output action, loopOutcome]
    · obtain ⟨rfl, rfl, rfl⟩ := driven
      refine ⟨encode event, ?_⟩
      simp [iterate, advanceLoopStep_of_fail shell component denotation loopLimit base firstEvent resumptions task
        validated system event error action, loopOutcome]
    · obtain ⟨rfl, rfl, rfl⟩ := driven
      refine ⟨encode event, ?_⟩
      simp [iterate, advanceLoopStep_of_trap shell component denotation loopLimit base firstEvent resumptions task
        validated system event message action, loopOutcome]
    · have creating : ((transitionStep component system task event).tasks task).phase = .creating context := by
        simp [transitionStep, setTask_tasks_same, action, Task.perform]
      have created := createStep_is_step component permitted _ task context creating
      have nextRunning : ((createStep component (transitionStep component system task event) task context).tasks
          task).phase = .running (component.created system.nextHandle context) := by
        simp [createStep, setTask_tasks_same]; rfl
      obtain ⟨lastEvent, iterated⟩ := induction _ _ resumptions stop final actions
        (invariantStep _ _ transitionedInvariant created) nextRunning driven
      refine ⟨lastEvent, ?_⟩
      rw [iterate, advanceLoopStep_of_create shell component denotation loopLimit base firstEvent resumptions task
        handleArguments handleIsContinuation createdEncoding validated system event context action
        (invariantFresh system invariant)]
      exact iterated
    · obtain ⟨rfl, rfl, rfl⟩ := driven
      refine ⟨encode event, ?_⟩
      simp [iterate, advanceLoopStep_of_wait shell component denotation loopLimit base firstEvent resumptions task
        validated system event handle cancellable context action, loopOutcome]
    · have resuming : ((transitionStep component system task event).tasks task).phase = .resuming handle context := by
        simp [transitionStep, setTask_tasks_same, action, Task.perform]
      have resumed : Step component permitted (transitionStep component system task event)
          ((transitionStep component system task event).afterResume component task handle context) :=
        Step.resume _ task handle context resuming
      have resumedPhase := afterResume_tasks_same component (transitionStep component system task event) task handle
        context
      have stepped := advanceLoopStep_of_resume shell component denotation loopLimit base firstEvent resumptions task
        resumedEncoding validated system event handle context action
      have sameContinuations : (transitionStep component system task event).continuations = system.continuations := rfl
      rw [signal_action, sameContinuations] at driven resumedPhase
      rw [iterate, stepped]
      generalize (CancellableContinuation.transition (system.continuations handle) (.resume ())).1 = signalled
        at driven resumedPhase
      cases signalled <;> simp only [Option.some.injEq, Prod.mk.injEq, Option.map_eq_some_iff] at driven resumedPhase
      all_goals first
        | (obtain ⟨rfl, rfl, rfl⟩ := driven
           exact ⟨encode event, by simp [loopOutcome, continuationResumptions, sendResumptions]⟩)
        | (obtain ⟨⟨innerStop, innerFinal, innerActions⟩, inner, joined⟩ := driven
           simp only [Prod.mk.injEq] at joined
           obtain ⟨rfl, rfl, rfl⟩ := joined
           rw [List.flatMap_cons, ← List.append_assoc]
           exact induction _ _ _ innerStop innerFinal innerActions
             (invariantStep _ _ transitionedInvariant resumed) resumedPhase inner)

/--
The refinement proof uses `advanceDenotation` to evaluate `shell.advance` under `lockedProgram denotation loopLimit`.
-/
def advanceDenotation (denotation : List Value → Outcome Value) (loopLimit : Nat) : MethodDenotation :=
  denoteMethod (lockedProgram denotation loopLimit) shell.advance

/--
We prove that generated `LockedShell.advance(_:)` refines `driveTask`.

For a Swift engineer, this theorem guarantees that `advance(_:)` performs the exact locked transitions, handle allocations, and continuation resumes.
The loop stops at `.complete`, `.fail`, `.wait`, or `.trap` just like `driveTask`.
The theorem assumes `Swift.Interpreter` sequential semantics, atomic `withLock`, a validated `transition`, an `Invariant` ensuring fresh handles are `.idle`, and `driveTask` finishing within `fuel`.
-/
theorem advance_refines_driveTask
    (handleIsContinuation : shell.handle = .named "CancellableContinuation" handleArguments)
    (createdEncoding : ∀ handle context,
      encode (component.created handle context) = .enumCase "created" [handleValue handle, encode context])
    (resumedEncoding : ∀ handle delivered context, encode (component.resumed handle delivered context) =
      .enumCase "resumed" [handleValue handle, .boolean delivered, encode context])
    (validated : ∀ state event, denotation [encode state, encode event] =
      .completed (.tuple [encodeAction (component.transition state event).1, encode (component.transition state event).2]))
    (invariantStep : ∀ first second, Invariant first → Step component permitted first second → Invariant second)
    (invariantFresh : ∀ system, Invariant system → system.continuations system.nextHandle = .idle)
    (fuel : Nat) (system : System State Event Output Failure Context) (event : Event) (resumptions : List Resumption)
    (stop : AdvanceStop Output Failure Context) (final : System State Event Output Failure Context)
    (actions : List (CancellableContinuation.Action Nat Unit)) (invariant : Invariant system)
    (running : (system.tasks task).phase = .running event)
    (driven : driveTask component task fuel system event = some (stop, final, actions)) :
    advanceDenotation shell denotation fuel (.reference 0) [(none, encode event)]
        (systemMachine base system resumptions) =
      (stopOutcome stop, systemMachine base final (resumptions ++ actions.flatMap continuationResumptions)) := by
  obtain ⟨lastEvent, iterated⟩ := iterate_refines_driveTask shell component denotation handleArguments permitted
    Invariant task base handleIsContinuation createdEncoding resumedEncoding validated invariantStep invariantFresh fuel
    (encode event) fuel system event resumptions stop final actions invariant running driven
  have body : runBody (lockedProgram denotation fuel) (.lines shell.advanceBody)
      { systemMachine base system resumptions with locals := [("firstEvent", encode event), ("self", .reference 0)] } =
      finishBody (leaveLoop (lockedProgram denotation fuel)
        (iterate fuel (loopStep (lockedProgram denotation fuel) shell.advanceLoopBody)
          (advanceLoopMachine base (encode event) (encode event) system resumptions))) := rfl
  simp only [advanceDenotation, denoteMethod, LockedShell.advance, List.length_cons, List.length_nil, beq_self_eq_true,
    ite_true, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left, List.cons_append, List.nil_append]
  rw [body, iterated]
  cases stop <;> rfl

/--
The refinement proof builds `synchronousRunProgram` by binding method `"advance"` to `advanceDenotation`.
-/
def synchronousRunProgram (denotation : List Value → Outcome Value) (loopLimit : Nat) : Program :=
  { methods := [("advance", advanceDenotation shell denotation loopLimit)] }

/--
The refinement proof uses `synchronousRunOutcome` to map `AdvanceStop` to the expected `Outcome Value` of synchronous `run(_:)`, trapping on `.wait`.
-/
def synchronousRunOutcome (name : String) : AdvanceStop Output Failure Context → Outcome Value
  | .complete output => .completed (encode output)
  | .fail error => .thrown (encode error)
  | .wait _ _ _ => .trapped (name ++ " received a wait action outside of an asynchronous call.")
  | .trap message => .trapped message

/--
We prove that generated synchronous `LockedShell.run(_:)` refines `driveTask`.

For a Swift engineer, this theorem guarantees that synchronous `run(_:)` returns `output`, throws `error`, or traps with the exact message if `.wait` or `.trap` occurs.
The theorem assumes the same hypotheses as `advance_refines_driveTask`.
-/
theorem synchronousRun_refines_driveTask
    (handleIsContinuation : shell.handle = .named "CancellableContinuation" handleArguments)
    (createdEncoding : ∀ handle context,
      encode (component.created handle context) = .enumCase "created" [handleValue handle, encode context])
    (resumedEncoding : ∀ handle delivered context, encode (component.resumed handle delivered context) =
      .enumCase "resumed" [handleValue handle, .boolean delivered, encode context])
    (validated : ∀ state event, denotation [encode state, encode event] =
      .completed (.tuple [encodeAction (component.transition state event).1, encode (component.transition state event).2]))
    (invariantStep : ∀ first second, Invariant first → Step component permitted first second → Invariant second)
    (invariantFresh : ∀ system, Invariant system → system.continuations system.nextHandle = .idle)
    (fuel : Nat) (system : System State Event Output Failure Context) (event : Event) (resumptions : List Resumption)
    (stop : AdvanceStop Output Failure Context) (final : System State Event Output Failure Context)
    (actions : List (CancellableContinuation.Action Nat Unit)) (invariant : Invariant system)
    (running : (system.tasks task).phase = .running event)
    (driven : driveTask component task fuel system event = some (stop, final, actions)) :
    denoteMethod (synchronousRunProgram shell denotation fuel) shell.synchronousRun (.reference 0) [(none, encode event)]
        (systemMachine base system resumptions) =
      (synchronousRunOutcome shell.name stop,
        systemMachine base final (resumptions ++ actions.flatMap continuationResumptions)) := by
  have advanced := advance_refines_driveTask shell component denotation handleArguments permitted Invariant task
    { base with locals := [("event", encode event), ("self", .reference 0)] } handleIsContinuation createdEncoding
    resumedEncoding validated invariantStep invariantFresh fuel system event resumptions stop final actions invariant
    running driven
  simp only [systemMachine] at advanced
  cases stop <;>
    simp [denoteMethod, LockedShell.synchronousRun, LockedShell.synchronousRunBody, runBody, finishBody, execBlock,
      execLines, execStmt, evalExpr, evalArguments, andThen, readPlace, Expr.place, Machine.read, Machine.resolve,
      List.lookup, readFields, callNamed, synchronousRunProgram, call, advanced, stopOutcome, stopValue,
      withScope, Machine.leaveScope, leaveSwitch, execCases, caseLines, Pattern.bindingsAny, Pattern.bindings,
      Pattern.bindingsAll, Machine.bindAll, callFunction, Literal.value, restoreLocals, systemMachine,
      synchronousRunOutcome, handleValue]

/--
The refinement proof builds `asynchronousRunProgram` with `"advance"` bound to `advanceDenotation` and `loopLimit := extraIterations + 1`.
-/
def asynchronousRunProgram (denotation : List Value → Outcome Value) (fuel extraIterations : Nat) : Program :=
  { methods := [("advance", advanceDenotation shell denotation fuel)], loopLimit := extraIterations + 1 }

/--
The refinement proof uses `stopsToWait` to identify whether an `AdvanceStop` is `.wait`.
-/
def stopsToWait : AdvanceStop Output Failure Context → Bool
  | .wait _ _ _ => true
  | _ => false

/--
We prove that generated asynchronous `LockedShell.run(_:)` refines `driveTask` whenever `advance` stops without `.wait`.

For a Swift engineer, this theorem guarantees that the uncontended fast path of asynchronous `run(_:)` returns, throws, or traps identically to Lean.
No suspension occurs on that path.
The theorem assumes the hypotheses of `advance_refines_driveTask`, `stopsToWait stop = false`, and `loopLimit = extraIterations + 1`. The `.wait` suspension path is trusted.
-/
theorem asynchronousRun_refines_driveTask_without_wait
    (handleIsContinuation : shell.handle = .named "CancellableContinuation" handleArguments)
    (createdEncoding : ∀ handle context,
      encode (component.created handle context) = .enumCase "created" [handleValue handle, encode context])
    (resumedEncoding : ∀ handle delivered context, encode (component.resumed handle delivered context) =
      .enumCase "resumed" [handleValue handle, .boolean delivered, encode context])
    (validated : ∀ state event, denotation [encode state, encode event] =
      .completed (.tuple [encodeAction (component.transition state event).1, encode (component.transition state event).2]))
    (invariantStep : ∀ first second, Invariant first → Step component permitted first second → Invariant second)
    (invariantFresh : ∀ system, Invariant system → system.continuations system.nextHandle = .idle)
    (fuel extraIterations : Nat) (system : System State Event Output Failure Context) (event : Event)
    (resumptions : List Resumption) (stop : AdvanceStop Output Failure Context)
    (final : System State Event Output Failure Context) (actions : List (CancellableContinuation.Action Nat Unit))
    (invariant : Invariant system) (running : (system.tasks task).phase = .running event)
    (driven : driveTask component task fuel system event = some (stop, final, actions))
    (withoutWait : stopsToWait stop = false) :
    denoteMethod (asynchronousRunProgram shell denotation fuel extraIterations) shell.asynchronousRun (.reference 0)
        [(none, encode event)] (systemMachine base system resumptions) =
      (synchronousRunOutcome shell.name stop,
        systemMachine base final (resumptions ++ actions.flatMap continuationResumptions)) := by
  have advanced := advance_refines_driveTask shell component denotation handleArguments permitted Invariant task
    { base with locals := [("event", encode event), ("self", .reference 0)] } handleIsContinuation createdEncoding
    resumedEncoding validated invariantStep invariantFresh fuel system event resumptions stop final actions invariant
    running driven
  simp only [systemMachine] at advanced
  cases stop <;> simp only [stopsToWait, Bool.true_eq_false] at withoutWait <;>
    simp only [denoteMethod, LockedShell.asynchronousRun, List.length_cons, List.length_nil, beq_self_eq_true,
      ite_true, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left, List.cons_append, List.nil_append,
      runBody, execBlock, execLines, execStmt, evalExpr, evalArguments, andThen, readPlace, Expr.place, Machine.read,
      Machine.resolve, List.lookup, readFields, callNamed, asynchronousRunProgram, call, Option.bind, advanced] <;>
    simp [denoteMethod, LockedShell.asynchronousRun, runBody, finishBody, execBlock, execLines, execStmt, evalExpr,
      evalArguments, andThen, readPlace, Expr.place, Machine.read, Machine.resolve, List.lookup, readFields,
      callNamed, asynchronousRunProgram, call, advanced, stopOutcome, stopValue, withScope, Machine.leaveScope,
      leaveSwitch, execCases, caseLines, Pattern.bindingsAny, Pattern.bindings, Pattern.bindingsAll, Machine.bindAll,
      Literal.value, restoreLocals, systemMachine, synchronousRunOutcome, handleValue, iterate, evalCondition,
      Machine.bind]

/--
The refinement proof uses `synchronousRunDenotation` to evaluate `shell.synchronousRun` under `synchronousRunProgram`.
-/
def synchronousRunDenotation (denotation : List Value → Outcome Value) (loopLimit : Nat) : MethodDenotation :=
  denoteMethod (synchronousRunProgram shell denotation loopLimit) shell.synchronousRun

/--
The refinement proof builds `synchronousMethodProgram` by binding `"run"` to `synchronousRunDenotation`.
-/
def synchronousMethodProgram (denotation : List Value → Outcome Value) (loopLimit : Nat) : Program :=
  { methods := [("run", synchronousRunDenotation shell denotation loopLimit)] }

/--
The refinement proof uses `synchronousMethodOutcome` to map `synchronousRunOutcome` through `try!` and optional discard (`_ = ...`).
-/
def synchronousMethodOutcome (returnsOutput : Bool) : Outcome Value → Outcome Value
  | .thrown _ => .trapped "try! found an error"
  | .completed value => .completed (if returnsOutput then value else .unit)
  | other => other

/--
We prove that any synchronous public `LockedMethod` with `failure = .impossible` and an implicit-member event refines `driveTask`.

For a Swift engineer, this theorem guarantees that generated synchronous public APIs such as `tryLock()` and `unlock()` submit their exact event to `run`.
They return or discard the result as specified and leave the heap and resumption log identical to `driveTask`.
The theorem assumes the hypotheses of `synchronousRun_refines_driveTask` plus `method.isAsync = false`, `method.failure = .impossible`, and matching `event` encoding.
-/
theorem synchronousMethod_refines_driveTask
    (handleIsContinuation : shell.handle = .named "CancellableContinuation" handleArguments)
    (createdEncoding : ∀ handle context,
      encode (component.created handle context) = .enumCase "created" [handleValue handle, encode context])
    (resumedEncoding : ∀ handle delivered context, encode (component.resumed handle delivered context) =
      .enumCase "resumed" [handleValue handle, .boolean delivered, encode context])
    (validated : ∀ state event, denotation [encode state, encode event] =
      .completed (.tuple [encodeAction (component.transition state event).1, encode (component.transition state event).2]))
    (invariantStep : ∀ first second, Invariant first → Step component permitted first second → Invariant second)
    (invariantFresh : ∀ system, Invariant system → system.continuations system.nextHandle = .idle)
    (method : LockedMethod) (synchronous : method.isAsync = false) (impossible : method.failure = .impossible)
    (eventName : String) (eventIsCase : method.event = .implicitMember eventName)
    (fuel : Nat) (system : System State Event Output Failure Context) (event : Event)
    (eventEncoding : encode event = .enumCase eventName []) (resumptions : List Resumption)
    (stop : AdvanceStop Output Failure Context) (final : System State Event Output Failure Context)
    (actions : List (CancellableContinuation.Action Nat Unit)) (invariant : Invariant system)
    (running : (system.tasks task).phase = .running event)
    (driven : driveTask component task fuel system event = some (stop, final, actions)) :
    denoteMethod (synchronousMethodProgram shell denotation fuel) (method.declaration shell) (.reference 0) []
        (systemMachine base system resumptions) =
      (synchronousMethodOutcome method.returnsOutput (synchronousRunOutcome shell.name stop),
        systemMachine base final (resumptions ++ actions.flatMap continuationResumptions)) := by
  have ran := synchronousRun_refines_driveTask shell component denotation handleArguments permitted Invariant task
    { base with locals := [("self", .reference 0)] } handleIsContinuation createdEncoding resumedEncoding validated
    invariantStep invariantFresh fuel system event resumptions stop final actions invariant running driven
  rw [eventEncoding, ← synchronousRunDenotation] at ran
  simp only [systemMachine] at ran
  cases returns : method.returnsOutput <;> cases stop <;>
    simp [denoteMethod, LockedMethod.declaration, LockedMethod.body, LockedMethod.deliver, LockedMethod.runCall,
      synchronous, impossible, eventIsCase, returns, runBody, finishBody, execBlock, execLines, execStmt, evalExpr,
      evalArguments, andThen, callNamed, synchronousMethodProgram, call, ran, List.lookup, restoreLocals,
      systemMachine, synchronousRunOutcome, synchronousMethodOutcome, assign]

end Advance

end Refinement
