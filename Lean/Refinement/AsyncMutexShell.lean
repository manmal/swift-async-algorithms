import Refinement.LockedShell
import Derived.AsyncMutex
import Operators.AsyncMutex.Theorems

open Swift Transpiler Shells LockedStateMachine

namespace Refinement

@[instance_reducible]
def handleEncoding : Encode Nat :=
  ⟨handleValue⟩

@[instance_reducible]
def mutexStateEncoding : Encode (AsyncMutex.State Nat) :=
  @AsyncMutex.State.instEncode Nat handleEncoding

@[instance_reducible]
def mutexEventEncoding : Encode (AsyncMutex.Event Nat) :=
  @AsyncMutex.Event.instEncode Nat handleEncoding

@[instance_reducible]
def mutexContextEncoding : Encode (AsyncMutex.Context Nat) :=
  @AsyncMutex.Context.instEncode Nat handleEncoding

@[instance_reducible]
def mutexFailureEncoding : Encode (AsyncMutex.Failure Nat) :=
  @AsyncMutex.Failure.instEncode Nat handleEncoding

attribute [local instance] mutexStateEncoding mutexEventEncoding mutexContextEncoding mutexFailureEncoding

def mutexAdvanceDenotation (loopLimit : Nat) : MethodDenotation :=
  advanceDenotation asyncMutex AsyncMutex.transition.swiftDenotation loopLimit

theorem mutex_transition_validated (state : AsyncMutex.State Nat) (event : AsyncMutex.Event Nat) :
    AsyncMutex.transition.swiftDenotation [encode state, encode event] =
      .completed (.tuple [encodeAction (AsyncMutex.component.transition state event).1,
        encode (AsyncMutex.component.transition state event).2]) := by
  rw [show AsyncMutex.transition.swiftDenotation [encode state, encode event] = _ from
    @AsyncMutex.transition.swift_validation Nat handleEncoding state event]
  simp only [AsyncMutex.component]
  rcases AsyncMutex.transition state event with ⟨action, nextState⟩
  cases action <;> rfl

theorem mutex_fresh (system : AsyncMutex.MutexSystem) (reachable : AsyncMutex.Reachable system) :
    system.continuations system.nextHandle = .idle :=
  (AsyncMutex.invariant_holds reachable).freshContinuations system.nextHandle (Nat.le_refl _)

theorem asyncMutex_advance_refines_driveTask (base : Machine) (task fuel : Nat) (system : AsyncMutex.MutexSystem)
    (event : AsyncMutex.Event Nat) (resumptions : List Resumption)
    (stop : AdvanceStop Bool (AsyncMutex.Failure Nat) (AsyncMutex.Context Nat)) (final : AsyncMutex.MutexSystem)
    (actions : List (CancellableContinuation.Action Nat Unit)) (reachable : AsyncMutex.Reachable system)
    (running : (system.tasks task).phase = .running event)
    (driven : driveTask AsyncMutex.component task fuel system event = some (stop, final, actions)) :
    mutexAdvanceDenotation fuel (.reference 0) [(none, encode event)] (systemMachine base system resumptions) =
      (stopOutcome stop, systemMachine base final (resumptions ++ actions.flatMap continuationResumptions)) ∧
    Path AsyncMutex.component AsyncMutex.permitted system final ∧ stopPhase stop (final.tasks task).phase :=
  ⟨advance_refines_driveTask asyncMutex AsyncMutex.component AsyncMutex.transition.swiftDenotation ["Void"]
      AsyncMutex.permitted AsyncMutex.Reachable task base rfl (fun _ _ => rfl) (fun _ _ _ => rfl)
      mutex_transition_validated (fun _ _ reachable step => Reachable.step reachable step) mutex_fresh fuel system
      event resumptions stop final actions reachable running driven,
    driveTask_path AsyncMutex.component AsyncMutex.permitted task fuel system event stop final actions running driven⟩

theorem asyncMutex_synchronousRun_refines_driveTask (base : Machine) (task fuel : Nat) (system : AsyncMutex.MutexSystem)
    (event : AsyncMutex.Event Nat) (resumptions : List Resumption)
    (stop : AdvanceStop Bool (AsyncMutex.Failure Nat) (AsyncMutex.Context Nat)) (final : AsyncMutex.MutexSystem)
    (actions : List (CancellableContinuation.Action Nat Unit)) (reachable : AsyncMutex.Reachable system)
    (running : (system.tasks task).phase = .running event)
    (driven : driveTask AsyncMutex.component task fuel system event = some (stop, final, actions)) :
    denoteMethod (synchronousRunProgram asyncMutex AsyncMutex.transition.swiftDenotation fuel) asyncMutex.synchronousRun
        (.reference 0) [(none, encode event)] (systemMachine base system resumptions) =
      (synchronousRunOutcome asyncMutex.name stop,
        systemMachine base final (resumptions ++ actions.flatMap continuationResumptions)) :=
  synchronousRun_refines_driveTask asyncMutex AsyncMutex.component AsyncMutex.transition.swiftDenotation ["Void"]
    AsyncMutex.permitted AsyncMutex.Reachable task base rfl (fun _ _ => rfl) (fun _ _ _ => rfl)
    mutex_transition_validated (fun _ _ reachable step => Reachable.step reachable step) mutex_fresh fuel system
    event resumptions stop final actions reachable running driven

theorem asyncMutex_tryLock_refines_driveTask (base : Machine) (task fuel : Nat) (system : AsyncMutex.MutexSystem)
    (resumptions : List Resumption) (stop : AdvanceStop Bool (AsyncMutex.Failure Nat) (AsyncMutex.Context Nat))
    (final : AsyncMutex.MutexSystem) (actions : List (CancellableContinuation.Action Nat Unit))
    (reachable : AsyncMutex.Reachable system) (running : (system.tasks task).phase = .running .tryLock)
    (driven : driveTask AsyncMutex.component task fuel system .tryLock = some (stop, final, actions)) :
    denoteMethod (synchronousMethodProgram asyncMutex AsyncMutex.transition.swiftDenotation fuel)
        (asyncMutexTryLock.declaration asyncMutex) (.reference 0) [] (systemMachine base system resumptions) =
      (synchronousMethodOutcome true (synchronousRunOutcome asyncMutex.name stop),
        systemMachine base final (resumptions ++ actions.flatMap continuationResumptions)) :=
  synchronousMethod_refines_driveTask asyncMutex AsyncMutex.component AsyncMutex.transition.swiftDenotation ["Void"]
    AsyncMutex.permitted AsyncMutex.Reachable task base rfl (fun _ _ => rfl) (fun _ _ _ => rfl)
    mutex_transition_validated (fun _ _ reachable step => Reachable.step reachable step) mutex_fresh asyncMutexTryLock
    rfl rfl "tryLock" rfl fuel system .tryLock rfl resumptions stop final actions reachable running driven

theorem asyncMutex_unlock_refines_driveTask (base : Machine) (task fuel : Nat) (system : AsyncMutex.MutexSystem)
    (resumptions : List Resumption) (stop : AdvanceStop Bool (AsyncMutex.Failure Nat) (AsyncMutex.Context Nat))
    (final : AsyncMutex.MutexSystem) (actions : List (CancellableContinuation.Action Nat Unit))
    (reachable : AsyncMutex.Reachable system) (running : (system.tasks task).phase = .running .unlock)
    (driven : driveTask AsyncMutex.component task fuel system .unlock = some (stop, final, actions)) :
    denoteMethod (synchronousMethodProgram asyncMutex AsyncMutex.transition.swiftDenotation fuel)
        (asyncMutexUnlock.declaration asyncMutex) (.reference 0) [] (systemMachine base system resumptions) =
      (synchronousMethodOutcome false (synchronousRunOutcome asyncMutex.name stop),
        systemMachine base final (resumptions ++ actions.flatMap continuationResumptions)) :=
  synchronousMethod_refines_driveTask asyncMutex AsyncMutex.component AsyncMutex.transition.swiftDenotation ["Void"]
    AsyncMutex.permitted AsyncMutex.Reachable task base rfl (fun _ _ => rfl) (fun _ _ _ => rfl)
    mutex_transition_validated (fun _ _ reachable step => Reachable.step reachable step) mutex_fresh asyncMutexUnlock
    rfl rfl "unlock" rfl fuel system .unlock rfl resumptions stop final actions reachable running driven

theorem asyncMutex_asynchronousRun_refines_driveTask_without_wait (base : Machine) (task fuel extraIterations : Nat)
    (system : AsyncMutex.MutexSystem) (event : AsyncMutex.Event Nat) (resumptions : List Resumption)
    (stop : AdvanceStop Bool (AsyncMutex.Failure Nat) (AsyncMutex.Context Nat)) (final : AsyncMutex.MutexSystem)
    (actions : List (CancellableContinuation.Action Nat Unit)) (reachable : AsyncMutex.Reachable system)
    (running : (system.tasks task).phase = .running event)
    (driven : driveTask AsyncMutex.component task fuel system event = some (stop, final, actions))
    (withoutWait : stopsToWait stop = false) :
    denoteMethod (asynchronousRunProgram asyncMutex AsyncMutex.transition.swiftDenotation fuel extraIterations)
        asyncMutex.asynchronousRun (.reference 0) [(none, encode event)] (systemMachine base system resumptions) =
      (synchronousRunOutcome asyncMutex.name stop,
        systemMachine base final (resumptions ++ actions.flatMap continuationResumptions)) :=
  asynchronousRun_refines_driveTask_without_wait asyncMutex AsyncMutex.component AsyncMutex.transition.swiftDenotation
    ["Void"] AsyncMutex.permitted AsyncMutex.Reachable task base rfl (fun _ _ => rfl) (fun _ _ _ => rfl)
    mutex_transition_validated (fun _ _ reachable step => Reachable.step reachable step) mutex_fresh fuel
    extraIterations system event resumptions stop final actions reachable running driven withoutWait

end Refinement
