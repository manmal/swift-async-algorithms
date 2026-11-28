import Primitives.LockedStateMachine.Theorems

namespace LockedStateMachine

variable {State Event Output Failure Context : Type}

inductive AdvanceStop (Output Failure Context : Type) where
  | complete (output : Output)
  | fail (error : Failure)
  | wait (handle : Nat) (cancellable : Bool) (context : Context)
  | trap (message : String)

inductive Path (component : Component State Event Output Failure Context)
    (permitted : System State Event Output Failure Context → Nat → Event → Prop) :
    System State Event Output Failure Context → System State Event Output Failure Context → Prop
  | refl (system : System State Event Output Failure Context) : Path component permitted system system
  | step {first second last : System State Event Output Failure Context} :
      Step component permitted first second → Path component permitted second last →
      Path component permitted first last

def transitionStep (component : Component State Event Output Failure Context)
    (system : System State Event Output Failure Context) (task : Nat) (event : Event) :
    System State Event Output Failure Context :=
  { system with component := (component.transition system.component event).2 }.setTask task
    ((system.tasks task).perform (component.transition system.component event).1)

def createStep (component : Component State Event Output Failure Context)
    (system : System State Event Output Failure Context) (task : Nat) (context : Context) :
    System State Event Output Failure Context :=
  { system with
      nextHandle := system.nextHandle + 1
      creators := updateAt system.creators system.nextHandle task }.setTask task
    { system.tasks task with phase := .running (component.created system.nextHandle context) }

def stopPhase : AdvanceStop Output Failure Context → Phase Event Context → Prop
  | .complete _, phase => phase = .idle
  | .fail _, phase => phase = .idle
  | .wait handle cancellable context, phase => phase = .entering handle cancellable context
  | .trap message, phase => phase = .trapped message

def driveTask (component : Component State Event Output Failure Context) (task : Nat) :
    Nat → System State Event Output Failure Context → Event →
      Option (AdvanceStop Output Failure Context × System State Event Output Failure Context ×
        List (CancellableContinuation.Action Nat Unit))
  | 0, _, _ => none
  | fuel + 1, system, event =>
    match (component.transition system.component event).1 with
    | .complete output => some (.complete output, transitionStep component system task event, [])
    | .fail error => some (.fail error, transitionStep component system task event, [])
    | .trap message => some (.trap message, transitionStep component system task event, [])
    | .wait handle cancellable context =>
      some (.wait handle cancellable context, transitionStep component system task event, [])
    | .create context =>
      driveTask component task fuel (createStep component (transitionStep component system task event) task context)
        (component.created (transitionStep component system task event).nextHandle context)
    | .resume handle context =>
      match ((transitionStep component system task event).signal handle (.resume ())).1 with
      | .trap message =>
        some (.trap message, (transitionStep component system task event).afterResume component task handle context,
          [.trap message])
      | action =>
        (driveTask component task fuel
            ((transitionStep component system task event).afterResume component task handle context)
            (component.resumed handle action.reportsDelivered context)).map
          fun (stop, final, actions) => (stop, final, action :: actions)

theorem setTask_tasks_same (system : System State Event Output Failure Context) (task : Nat)
    (value : Task Event Output Failure Context) : (system.setTask task value).tasks task = value := by
  simp [System.setTask, updateAt]

theorem transitionStep_is_step (component : Component State Event Output Failure Context)
    (permitted : System State Event Output Failure Context → Nat → Event → Prop)
    (system : System State Event Output Failure Context) (task : Nat) (event : Event)
    (running : (system.tasks task).phase = .running event) :
    Step component permitted system (transitionStep component system task event) :=
  Step.transition system task event running

theorem createStep_is_step (component : Component State Event Output Failure Context)
    (permitted : System State Event Output Failure Context → Nat → Event → Prop)
    (system : System State Event Output Failure Context) (task : Nat) (context : Context)
    (creating : (system.tasks task).phase = .creating context) :
    Step component permitted system (createStep component system task context) :=
  Step.create system task context creating

theorem afterResume_tasks_same (component : Component State Event Output Failure Context)
    (system : System State Event Output Failure Context) (task handle : Nat) (context : Context) :
    ((system.afterResume component task handle context).tasks task).phase =
      match (system.signal handle (.resume ())).1 with
      | .trap message => .trapped message
      | action => .running (component.resumed handle action.reportsDelivered context) := by
  unfold System.afterResume System.settle
  split <;> simp_all [setTask_tasks_same]

theorem driveTask_path (component : Component State Event Output Failure Context)
    (permitted : System State Event Output Failure Context → Nat → Event → Prop) (task : Nat) :
    ∀ (fuel : Nat) (system : System State Event Output Failure Context) (event : Event)
      (stop : AdvanceStop Output Failure Context) (final : System State Event Output Failure Context)
      (actions : List (CancellableContinuation.Action Nat Unit)),
      (system.tasks task).phase = .running event →
      driveTask component task fuel system event = some (stop, final, actions) →
      Path component permitted system final ∧ stopPhase stop (final.tasks task).phase := by
  intro fuel
  induction fuel with
  | zero => intro system event stop final actions _ driven; cases driven
  | succ fuel induction =>
    intro system event stop final actions running driven
    have transitioned := transitionStep_is_step component permitted system task event running
    have phase : ((transitionStep component system task event).tasks task).phase =
        ((system.tasks task).perform (component.transition system.component event).1).phase := by
      simp [transitionStep, setTask_tasks_same]
    rcases action : (component.transition system.component event).1 with
      output | error | message | context | ⟨handle, cancellable, context⟩ | ⟨handle, context⟩ <;>
      simp only [driveTask, action, Option.some.injEq, Prod.mk.injEq] at driven
    · obtain ⟨rfl, rfl, rfl⟩ := driven
      refine ⟨.step transitioned (.refl _), ?_⟩
      simp [stopPhase, phase, action, Task.perform]
    · obtain ⟨rfl, rfl, rfl⟩ := driven
      refine ⟨.step transitioned (.refl _), ?_⟩
      simp [stopPhase, phase, action, Task.perform]
    · obtain ⟨rfl, rfl, rfl⟩ := driven
      refine ⟨.step transitioned (.refl _), ?_⟩
      simp [stopPhase, phase, action, Task.perform]
    · have creating : ((transitionStep component system task event).tasks task).phase = .creating context := by
        simp [phase, action, Task.perform]
      have created := createStep_is_step component permitted _ task context creating
      have nextRunning : ((createStep component (transitionStep component system task event) task context).tasks
          task).phase = .running (component.created (transitionStep component system task event).nextHandle context) := by
        simp [createStep, setTask_tasks_same]
      obtain ⟨path, stopped⟩ := induction _ _ stop final actions nextRunning driven
      exact ⟨.step transitioned (.step created path), stopped⟩
    · obtain ⟨rfl, rfl, rfl⟩ := driven
      refine ⟨.step transitioned (.refl _), ?_⟩
      simp [stopPhase, phase, action, Task.perform]
    · have resuming : ((transitionStep component system task event).tasks task).phase = .resuming handle context := by
        simp [phase, action, Task.perform]
      have resumed : Step component permitted (transitionStep component system task event)
          ((transitionStep component system task event).afterResume component task handle context) :=
        Step.resume _ task handle context resuming
      have resumedPhase := afterResume_tasks_same component (transitionStep component system task event) task handle
        context
      generalize ((transitionStep component system task event).signal handle (.resume ())).1 = signalled
        at resumedPhase driven
      cases signalled <;> simp only [Option.some.injEq, Prod.mk.injEq, Option.map_eq_some_iff] at driven resumedPhase
      all_goals first
        | (obtain ⟨rfl, rfl, rfl⟩ := driven
           exact ⟨.step transitioned (.step resumed (.refl _)), by simp [stopPhase, resumedPhase]⟩)
        | (obtain ⟨⟨innerStop, innerFinal, innerActions⟩, inner, joined⟩ := driven
           simp only at joined
           obtain ⟨rfl, rfl, -⟩ := joined
           obtain ⟨path, stopped⟩ := induction _ _ _ _ _ resumedPhase inner
           exact ⟨.step transitioned (.step resumed path), stopped⟩)

theorem reachable_of_path {component : Component State Event Output Failure Context}
    {permitted : System State Event Output Failure Context → Nat → Event → Prop}
    {first last : System State Event Output Failure Context} (path : Path component permitted first last)
    (reachable : Reachable component permitted first) : Reachable component permitted last := by
  induction path with
  | refl => exact reachable
  | step step _ induction => exact induction (Reachable.step reachable step)

end LockedStateMachine
