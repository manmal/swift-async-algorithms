import Refinement.LockedShell
import Derived.AsyncMutex
import Operators.AsyncMutex.Theorems

/-!
# AsyncMutex Shell Refinement

In this file, we instantiate `Refinement.LockedShell` for the generated `AsyncMutex` shell.
Each theorem connects `AsyncMutexCore.transition` validation and `AsyncMutex.Reachable` invariants to the generated Swift shell.
The proofs cover `advance(_:)`, synchronous `run(_:)`, `tryLock()`, `unlock()`, and the fast path of asynchronous `run(_:)`.

Main laws:
- `asyncMutex_advance_refines_driveTask`: `AsyncMutex.advance(_:)` refines `driveTask` and forms a valid `Path` under `AsyncMutex.permitted`.
- `asyncMutex_synchronousRun_refines_driveTask`: synchronous `AsyncMutex.run(_:)` refines `driveTask`.
- `asyncMutex_tryLock_refines_driveTask` and `asyncMutex_unlock_refines_driveTask`: `tryLock()` and `unlock()` refine `driveTask` on every reachable state.
- `asyncMutex_asynchronousRun_refines_driveTask_without_wait`: asynchronous `AsyncMutex.run(_:)` refines `driveTask` on the non-waiting fast path.
-/

open Swift Transpiler Shells LockedStateMachine

namespace Refinement

/--
The refinement proof uses `handleEncoding` to encode `AsyncMutex` continuation handle indices as heap references via `handleValue`.
-/
@[instance_reducible]
def handleEncoding : Encode Nat :=
  ⟨handleValue⟩

/--
The refinement proof instantiates `AsyncMutex.State.instEncode` with `handleEncoding` so waiter handles encode as heap references.
-/
@[instance_reducible]
def mutexStateEncoding : Encode (AsyncMutex.State Nat) :=
  @AsyncMutex.State.instEncode Nat handleEncoding

/--
The refinement proof instantiates `AsyncMutex.Event.instEncode` with `handleEncoding` so event handles encode as heap references.
-/
@[instance_reducible]
def mutexEventEncoding : Encode (AsyncMutex.Event Nat) :=
  @AsyncMutex.Event.instEncode Nat handleEncoding

/--
The refinement proof instantiates `AsyncMutex.Context.instEncode` with `handleEncoding`.
-/
@[instance_reducible]
def mutexContextEncoding : Encode (AsyncMutex.Context Nat) :=
  @AsyncMutex.Context.instEncode Nat handleEncoding

/--
The refinement proof instantiates `AsyncMutex.Failure.instEncode` with `handleEncoding`.
-/
@[instance_reducible]
def mutexFailureEncoding : Encode (AsyncMutex.Failure Nat) :=
  @AsyncMutex.Failure.instEncode Nat handleEncoding

-- Install the handle-reference `Encode` instances locally for the `AsyncMutex` refinement theorems.
attribute [local instance] mutexStateEncoding mutexEventEncoding mutexContextEncoding mutexFailureEncoding

/--
The refinement proof uses `mutexAdvanceDenotation` to evaluate `AsyncMutex.advance(_:)` under `lockedProgram` with `AsyncMutex.transition.swiftDenotation`.
-/
def mutexAdvanceDenotation (loopLimit : Nat) : MethodDenotation :=
  advanceDenotation asyncMutex AsyncMutex.transition.swiftDenotation loopLimit

/--
We lift `AsyncMutex.transition.swift_validation` into the `encodeAction` pair shape expected by `Refinement.LockedShell`.
-/
theorem mutex_transition_validated (state : AsyncMutex.State Nat) (event : AsyncMutex.Event Nat) :
    AsyncMutex.transition.swiftDenotation [encode state, encode event] =
      .completed (.tuple [encodeAction (AsyncMutex.component.transition state event).1,
        encode (AsyncMutex.component.transition state event).2]) := by
  rw [show AsyncMutex.transition.swiftDenotation [encode state, encode event] = _ from
    @AsyncMutex.transition.swift_validation Nat handleEncoding state event]
  simp only [AsyncMutex.component]
  rcases AsyncMutex.transition state event with ⟨action, nextState⟩
  cases action <;> rfl

/--
We prove from `AsyncMutex.invariant_holds` that the next unallocated continuation handle in any reachable `AsyncMutex` system is `.idle`.
-/
theorem mutex_fresh (system : AsyncMutex.MutexSystem) (reachable : AsyncMutex.Reachable system) :
    system.continuations system.nextHandle = .idle :=
  (AsyncMutex.invariant_holds reachable).freshContinuations system.nextHandle (Nat.le_refl _)

/--
We prove that generated `AsyncMutex.advance(_:)` refines `driveTask` and corresponds to a valid `Path` under `AsyncMutex.permitted`.

For a Swift engineer, this theorem guarantees that `AsyncMutex.advance(_:)` preserves every reachable mutex invariant (mutual exclusion, FIFO handoff, and no traps under the client protocol) through every `.create` and `.resume` step.
The theorem assumes `Swift.Interpreter` sequential semantics, atomic `withLock`, a reachable starting state, and `driveTask` finishing within `fuel`.
-/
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

/--
We prove that generated synchronous `AsyncMutex.run(_:)` refines `driveTask`.

For a Swift engineer, this theorem guarantees that synchronous `run(_:)` returns the Boolean output, throws `Failure`, or traps if `.wait` or `.trap` occurs.
The theorem assumes `Swift.Interpreter` sequential semantics, atomic `withLock`, a reachable starting state, and `driveTask` finishing within `fuel`.
-/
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

/--
We prove that generated `AsyncMutex.tryLock()` refines `driveTask` on `.tryLock`.

For a Swift engineer, this theorem guarantees that `tryLock()` acquires the mutex and returns `true` when unlocked.
When locked, `tryLock()` returns `false` without blocking and never traps on a reachable state.
The theorem assumes `Swift.Interpreter` sequential semantics, atomic `withLock`, a reachable starting state, and `driveTask` finishing within `fuel`.
-/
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

/--
We prove that generated `AsyncMutex.unlock()` refines `driveTask` on `.unlock`.

For a Swift engineer, this theorem guarantees that `unlock()` releases the lock or skips canceled waiters to hand off to the oldest live waiter.
Every state change matches the Lean model.
The theorem assumes `Swift.Interpreter` sequential semantics, atomic `withLock`, a reachable starting state, the client protocol (`AsyncMutex.permitted`), and `driveTask` finishing within `fuel`.
-/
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

/--
We prove that generated asynchronous `AsyncMutex.run(_:)` refines `driveTask` when `advance` stops without `.wait`.

For a Swift engineer, this theorem guarantees that uncontended `lock()` and `lockUnlessCancelled()` calls acquire the mutex on the fast path identically to the Lean model.
The theorem assumes `Swift.Interpreter` sequential semantics, atomic `withLock`, a reachable starting state, `stopsToWait stop = false`, and `driveTask` finishing within `fuel`. Contended suspension in `.wait` is trusted.
-/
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
