import Primitives.LockedStateMachine.Model
import Primitives.CancellableContinuation.Theorems

namespace LockedStateMachine

def updateAt {Value : Type} (function : Nat → Value) (index : Nat) (value : Value) : Nat → Value :=
  fun other => if other = index then value else function other

structure Component (State Event Output Failure Context : Type) where
  initial : State
  transition : State → Event → Action Output Failure Nat Context × State
  created : Nat → Context → Event
  waited : Nat → WaitOutcome → Context → Event
  resumed : Nat → Bool → Context → Event

inductive Completion (Output Failure : Type) where
  | returned (output : Output)
  | threw (error : Failure)
  deriving DecidableEq, Repr

inductive Phase (Event Context : Type) where
  | idle
  | running (event : Event)
  | creating (context : Context)
  | entering (handle : Nat) (cancellable : Bool) (context : Context)
  | suspended (handle : Nat) (cancellable : Bool) (context : Context) (outcome : Option WaitOutcome)
  | resuming (handle : Nat) (context : Context)
  | trapped (message : String)
  deriving DecidableEq, Repr

structure Task (Event Output Failure Context : Type) where
  call : Option Event := none
  phase : Phase Event Context := .idle
  cancelled : Bool := false
  cancelSent : Bool := false
  completed : List (Option Event × Completion Output Failure) := []

structure System (State Event Output Failure Context : Type) where
  component : State
  continuations : Nat → CancellableContinuation.State Nat Unit
  rawResumes : Nat → Nat
  nextHandle : Nat
  creators : Nat → Nat
  tasks : Nat → Task Event Output Failure Context

variable {State Event Output Failure Context : Type}

def System.initial (component : Component State Event Output Failure Context) :
    System State Event Output Failure Context where
  component := component.initial
  continuations := fun _ => .idle
  rawResumes := fun _ => 0
  nextHandle := 0
  creators := fun _ => 0
  tasks := fun _ => {}

def Task.perform (task : Task Event Output Failure Context)
    (action : Action Output Failure Nat Context) : Task Event Output Failure Context :=
  match action with
  | .complete output => { task with phase := .idle, completed := (task.call, .returned output) :: task.completed }
  | .fail error => { task with phase := .idle, completed := (task.call, .threw error) :: task.completed }
  | .trap message => { task with phase := .trapped message }
  | .create context => { task with phase := .creating context }
  | .wait handle cancellable context =>
    { task with phase := .entering handle cancellable context, cancelSent := false }
  | .resume handle context => { task with phase := .resuming handle context }

def Phase.receive (outcome : WaitOutcome) : Phase Event Context → Phase Event Context
  | .suspended handle cancellable context none => .suspended handle cancellable context (some outcome)
  | phase => phase

def rawResumption : CancellableContinuation.Action Nat Unit → Option (Nat × WaitOutcome)
  | .resume (.returning raw _) => some (raw, .resumed)
  | .resume (.throwing raw) => some (raw, .cancelled)
  | .deliver raw _ => some (raw, .resumed)
  | _ => none

def System.setTask (system : System State Event Output Failure Context) (task : Nat)
    (value : Task Event Output Failure Context) : System State Event Output Failure Context :=
  { system with tasks := updateAt system.tasks task value }

def System.signal (system : System State Event Output Failure Context) (handle : Nat)
    (event : CancellableContinuation.Event Nat Unit) :
    CancellableContinuation.Action Nat Unit × System State Event Output Failure Context :=
  match rawResumption (CancellableContinuation.transition (system.continuations handle) event).1 with
  | none =>
    ((CancellableContinuation.transition (system.continuations handle) event).1,
      { system with
        continuations := updateAt system.continuations handle
          (CancellableContinuation.transition (system.continuations handle) event).2 })
  | some (raw, outcome) =>
    ((CancellableContinuation.transition (system.continuations handle) event).1,
      { system with
        continuations := updateAt system.continuations handle
          (CancellableContinuation.transition (system.continuations handle) event).2
        rawResumes := updateAt system.rawResumes handle (system.rawResumes handle + 1)
        tasks := updateAt system.tasks raw
          { system.tasks raw with phase := (system.tasks raw).phase.receive outcome } })

def System.settle (system : System State Event Output Failure Context) (task : Nat)
    (action : CancellableContinuation.Action Nat Unit)
    (phase : Phase Event Context) : System State Event Output Failure Context :=
  match action with
  | .trap message => system.setTask task { system.tasks task with phase := .trapped message }
  | _ => system.setTask task { system.tasks task with phase := phase }

def System.afterWait (system : System State Event Output Failure Context) (task handle : Nat)
    (cancellable : Bool) (context : Context) : System State Event Output Failure Context :=
  let prepared := system.setTask task
    { system.tasks task with phase := .suspended handle cancellable context none }
  let signalled := prepared.signal handle (.wait task)
  signalled.2.settle task signalled.1 (signalled.2.tasks task).phase

def System.afterResume (component : Component State Event Output Failure Context)
    (system : System State Event Output Failure Context) (task handle : Nat) (context : Context) :
    System State Event Output Failure Context :=
  let signalled := system.signal handle (.resume ())
  signalled.2.settle task signalled.1
    (.running (component.resumed handle signalled.1.reportsDelivered context))

def System.afterCancel (system : System State Event Output Failure Context) (task handle : Nat) :
    System State Event Output Failure Context :=
  let prepared := system.setTask task { system.tasks task with cancelSent := true }
  let signalled := prepared.signal handle .cancel
  signalled.2.settle task signalled.1 (signalled.2.tasks task).phase

inductive Step (component : Component State Event Output Failure Context)
    (permitted : System State Event Output Failure Context → Nat → Event → Prop) :
    System State Event Output Failure Context → System State Event Output Failure Context → Prop
  | start (system : System State Event Output Failure Context) (task : Nat) (event : Event)
      (idle : (system.tasks task).phase = .idle) (allowed : permitted system task event) :
      Step component permitted system
        (system.setTask task { system.tasks task with call := some event, phase := .running event })
  | transition (system : System State Event Output Failure Context) (task : Nat) (event : Event)
      (running : (system.tasks task).phase = .running event) :
      Step component permitted system
        ({ system with component := (component.transition system.component event).2 }.setTask task
          ((system.tasks task).perform (component.transition system.component event).1))
  | create (system : System State Event Output Failure Context) (task : Nat) (context : Context)
      (creating : (system.tasks task).phase = .creating context) :
      Step component permitted system
        ({ system with
            nextHandle := system.nextHandle + 1
            creators := updateAt system.creators system.nextHandle task }.setTask task
          { system.tasks task with phase := .running (component.created system.nextHandle context) })
  | wait (system : System State Event Output Failure Context) (task handle : Nat) (cancellable : Bool)
      (context : Context)
      (entering : (system.tasks task).phase = .entering handle cancellable context) :
      Step component permitted system (system.afterWait task handle cancellable context)
  | resume (system : System State Event Output Failure Context) (task handle : Nat) (context : Context)
      (resuming : (system.tasks task).phase = .resuming handle context) :
      Step component permitted system (system.afterResume component task handle context)
  | cancelTask (system : System State Event Output Failure Context) (task : Nat) :
      Step component permitted system (system.setTask task { system.tasks task with cancelled := true })
  | cancel (system : System State Event Output Failure Context) (task handle : Nat)
      (context : Context) (outcome : Option WaitOutcome)
      (cancelled : (system.tasks task).cancelled = true)
      (unsent : (system.tasks task).cancelSent = false)
      (waiting : (system.tasks task).phase = .entering handle true context ∨
        (system.tasks task).phase = .suspended handle true context outcome) :
      Step component permitted system (system.afterCancel task handle)
  | wake (system : System State Event Output Failure Context) (task handle : Nat) (cancellable : Bool)
      (context : Context) (outcome : WaitOutcome)
      (woken : (system.tasks task).phase = .suspended handle cancellable context (some outcome)) :
      Step component permitted system
        (system.setTask task
          { system.tasks task with phase := .running (component.waited handle outcome context) })

inductive Reachable (component : Component State Event Output Failure Context)
    (permitted : System State Event Output Failure Context → Nat → Event → Prop) :
    System State Event Output Failure Context → Prop
  | initial : Reachable component permitted (System.initial component)
  | step {system next : System State Event Output Failure Context} :
      Reachable component permitted system → Step component permitted system next →
      Reachable component permitted next

end LockedStateMachine
