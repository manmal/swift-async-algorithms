import Refinement.ContinuationShell
import Refinement.LockedDriver

open Swift Transpiler Shells LockedStateMachine

set_option linter.unusedSimpArgs false

namespace Refinement

variable {State Event Output Failure Context : Type}
  [Encode State] [Encode Event] [Encode Output] [Encode Failure] [Encode Context]

def handleValue (handle : Nat) : Value :=
  .reference (handle + 1)

@[instance_reducible]
def rawEncoding : Encode Nat :=
  ⟨.opaque⟩

def continuationValue (state : CancellableContinuation.State Nat Unit) : Value :=
  @continuationObject Nat Unit rawEncoding _ state

def continuationResumptions (action : CancellableContinuation.Action Nat Unit) : List Resumption :=
  @sendResumptions Nat Unit rawEncoding _ action

def lockedObject (state : State) : Value :=
  .record [("state", encode state)]

def systemHeap (system : System State Event Output Failure Context) : Nat → Value
  | 0 => lockedObject system.component
  | address + 1 => continuationValue (system.continuations address)

def systemMachine (base : Machine) (system : System State Event Output Failure Context)
    (resumptions : List Resumption) : Machine :=
  { base with heap := systemHeap system, nextAddress := system.nextHandle + 1, resumptions := resumptions }

def advanceLoopMachine (base : Machine) (event firstEvent : Value) (system : System State Event Output Failure Context)
    (resumptions : List Resumption) : Machine :=
  { systemMachine base system resumptions with
    locals := [("event", event), ("firstEvent", firstEvent), ("self", .reference 0)] }

def encodeAction : Action Output Failure Nat Context → Value
  | .complete output => .enumCase "complete" [encode output]
  | .fail error => .enumCase "fail" [encode error]
  | .trap message => .enumCase "trap" [.string message]
  | .create context => .enumCase "create" [encode context]
  | .wait handle cancellable context => .enumCase "wait" [handleValue handle, .boolean cancellable, encode context]
  | .resume handle context => .enumCase "resume" [handleValue handle, encode context]

def lockedProgram (denotation : List Value → Outcome Value) (loopLimit : Nat) : Program :=
  { functions := [("Core.transition", denotation)],
    classes := [("CancellableContinuation", continuationValue .idle)],
    methods := [("resume", resumeDenotation)],
    loopLimit := loopLimit }

def stopValue : AdvanceStop Output Failure Context → Value
  | .complete output => .enumCase "complete" [encode output]
  | .fail error => .enumCase "fail" [encode error]
  | .wait handle cancellable context => .enumCase "wait" [handleValue handle, .boolean cancellable, encode context]
  | .trap message => .string message

def stopOutcome : AdvanceStop Output Failure Context → Outcome Value
  | .trap message => .trapped message
  | stop => .completed (stopValue stop)

def loopOutcome : AdvanceStop Output Failure Context → Outcome Flow
  | .trap message => .trapped message
  | stop => .completed (.returned (stopValue stop))

omit [Encode State] [Encode Event] [Encode Output] [Encode Failure] [Encode Context] in
theorem system_setTask_continuations (system : System State Event Output Failure Context) (task : Nat)
    (value : Task Event Output Failure Context) : (system.setTask task value).continuations = system.continuations := rfl

omit [Encode State] [Encode Event] [Encode Output] [Encode Failure] [Encode Context] in
theorem system_setTask_component (system : System State Event Output Failure Context) (task : Nat)
    (value : Task Event Output Failure Context) : (system.setTask task value).component = system.component := rfl

omit [Encode State] [Encode Event] [Encode Output] [Encode Failure] [Encode Context] in
theorem system_setTask_nextHandle (system : System State Event Output Failure Context) (task : Nat)
    (value : Task Event Output Failure Context) : (system.setTask task value).nextHandle = system.nextHandle := rfl

omit [Encode Event] [Encode Output] [Encode Failure] [Encode Context] in
theorem systemHeap_of_written (system target : System State Event Output Failure Context) (written : Value)
    (component : written = lockedObject target.component) (continuations : target.continuations = system.continuations) :
    (fun other => if other = 0 then written else systemHeap system other) = systemHeap target := by
  funext other
  cases other <;> simp [systemHeap, component, continuations]

omit [Encode State] [Encode Event] [Encode Output] [Encode Failure] [Encode Context] in
theorem signal_action (system : System State Event Output Failure Context) (handle : Nat)
    (event : CancellableContinuation.Event Nat Unit) :
    (system.signal handle event).1 = (CancellableContinuation.transition (system.continuations handle) event).1 := by
  unfold System.signal
  split <;> rfl

omit [Encode State] [Encode Event] [Encode Output] [Encode Failure] [Encode Context] in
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

theorem settle_preserves (task : Nat) (action : CancellableContinuation.Action Nat Unit)
    (phase : Phase Event Context) :
    (system.settle task action phase).continuations = system.continuations ∧
      (system.settle task action phase).component = system.component ∧
      (system.settle task action phase).nextHandle = system.nextHandle := by
  unfold System.settle
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem signal_changes (handle : Nat) (event : CancellableContinuation.Event Nat Unit) :
    (system.signal handle event).2.continuations =
        updateAt system.continuations handle (CancellableContinuation.transition (system.continuations handle) event).2 ∧
      (system.signal handle event).2.component = system.component ∧
      (system.signal handle event).2.nextHandle = system.nextHandle := by
  unfold System.signal
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem afterResume_continuations (task handle : Nat) (context : Context) :
    (system.afterResume component task handle context).continuations =
      updateAt system.continuations handle
        (CancellableContinuation.transition (system.continuations handle) (.resume ())).2 := by
  simp only [System.afterResume, (settle_preserves _ _ _ _).1, (signal_changes _ _ _).1]

theorem afterResume_component (task handle : Nat) (context : Context) :
    (system.afterResume component task handle context).component = system.component := by
  simp only [System.afterResume, (settle_preserves _ _ _ _).2.1, (signal_changes _ _ _).2.1]

theorem afterResume_nextHandle (task handle : Nat) (context : Context) :
    (system.afterResume component task handle context).nextHandle = system.nextHandle := by
  simp only [System.afterResume, (settle_preserves _ _ _ _).2.2, (signal_changes _ _ _).2.2]

end SystemFacts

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

def advanceDenotation (denotation : List Value → Outcome Value) (loopLimit : Nat) : MethodDenotation :=
  denoteMethod (lockedProgram denotation loopLimit) shell.advance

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

def synchronousRunProgram (denotation : List Value → Outcome Value) (loopLimit : Nat) : Program :=
  { methods := [("advance", advanceDenotation shell denotation loopLimit)] }

def synchronousRunOutcome (name : String) : AdvanceStop Output Failure Context → Outcome Value
  | .complete output => .completed (encode output)
  | .fail error => .thrown (encode error)
  | .wait _ _ _ => .trapped (name ++ " received a wait action outside of an asynchronous call.")
  | .trap message => .trapped message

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

def asynchronousRunProgram (denotation : List Value → Outcome Value) (fuel extraIterations : Nat) : Program :=
  { methods := [("advance", advanceDenotation shell denotation fuel)], loopLimit := extraIterations + 1 }

def stopsToWait : AdvanceStop Output Failure Context → Bool
  | .wait _ _ _ => true
  | _ => false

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

def synchronousRunDenotation (denotation : List Value → Outcome Value) (loopLimit : Nat) : MethodDenotation :=
  denoteMethod (synchronousRunProgram shell denotation loopLimit) shell.synchronousRun

def synchronousMethodProgram (denotation : List Value → Outcome Value) (loopLimit : Nat) : Program :=
  { methods := [("run", synchronousRunDenotation shell denotation loopLimit)] }

def synchronousMethodOutcome (returnsOutput : Bool) : Outcome Value → Outcome Value
  | .thrown _ => .trapped "try! found an error"
  | .completed value => .completed (if returnsOutput then value else .unit)
  | other => other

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
