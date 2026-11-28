import Coverage
import Primitives.LockedStateMachine.Model

namespace AsyncMutex

structure Waiter (Handle : Type) where
  identifier : Nat
  handle : Handle
  deriving DecidableEq, Repr

structure State (Handle : Type) where
  isLocked : Bool := false
  waiters : List (Waiter Handle) := []
  nextIdentifier : Nat := 0
  deriving DecidableEq, Repr

inductive Context (Handle : Type) where
  | acquiring (cancellable : Bool)
  | queued (identifier : Nat)
  | releasing
  deriving DecidableEq, Repr

inductive Failure (Handle : Type) where
  | cancelled
  deriving DecidableEq, Repr

inductive Event (Handle : Type) where
  | lock (cancellable : Bool)
  | tryLock
  | unlock
  | created (handle : Handle) (context : Context Handle)
  | waited (handle : Handle) (outcome : LockedStateMachine.WaitOutcome) (context : Context Handle)
  | resumed (handle : Handle) (delivered : Bool) (context : Context Handle)
  deriving DecidableEq, Repr

instrumented
def release {Handle : Type} (state : State Handle) : LockedStateMachine.Action Bool (Failure Handle) Handle (Context Handle) × State Handle :=
  match state.waiters with
  | [] => (.complete true, { state with isLocked := false })
  | waiter :: remaining => (.resume waiter.handle .releasing, { state with waiters := remaining })

instrumented
def enqueue {Handle : Type} (state : State Handle) (handle : Handle) (cancellable : Bool) :
    LockedStateMachine.Action Bool (Failure Handle) Handle (Context Handle) × State Handle :=
  if state.isLocked then
    (.wait handle cancellable (.queued state.nextIdentifier),
      { state with
        waiters := state.waiters ++ { identifier := state.nextIdentifier, handle := handle } :: []
        nextIdentifier := state.nextIdentifier + 1 })
  else
    (.complete true, { state with isLocked := true })

instrumented
def transition {Handle : Type} (state : State Handle) (event : Event Handle) :
    LockedStateMachine.Action Bool (Failure Handle) Handle (Context Handle) × State Handle :=
  match event with
  | .tryLock =>
    if state.isLocked then (.complete false, state) else (.complete true, { state with isLocked := true })
  | .lock cancellable =>
    if state.isLocked then (.create (.acquiring cancellable), state)
    else (.complete true, { state with isLocked := true })
  | .created handle (.acquiring cancellable) => enqueue state handle cancellable
  | .waited _ .resumed (.queued _) => (.complete true, state)
  | .waited _ .cancelled (.queued identifier) =>
    (.fail .cancelled,
      { state with waiters := List.filter (fun waiter => !(waiter.identifier == identifier)) state.waiters })
  | .unlock =>
    if state.isLocked then release state
    else (.trap "AsyncMutex.unlock() called while the mutex is not locked.", state)
  | .resumed _ true .releasing => (.complete true, state)
  | .resumed _ false .releasing => release state
  | _ => (.trap "AsyncMutex received a feedback event that does not match its context.", state)

end AsyncMutex
