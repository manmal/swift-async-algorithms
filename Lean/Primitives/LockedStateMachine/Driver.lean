import Primitives.LockedStateMachine.Model
import Primitives.CancellableContinuation.Theorems

/-!
# Locked State Machine Driver Model

In this file, we model concurrent execution of a locked state machine across an unbounded set of tasks (`Nat`).
Each task moves through fine-grained `Phase` steps so that any two tasks can interleave between lock acquisitions, continuation waits, resumes, and cancellations.
Because each handle maps to a `CancellableContinuation.State Nat Unit`, the model captures exact races between the component lock and continuation locks.

Main definitions:
- `Component`: plugs a concrete state machine (such as `AsyncMutex`) and its feedback-event constructors into the driver.
- `Completion`, `Phase`, `Task`, and `System`: the full concurrent state of all tasks and continuation handles.
- `Step` and `Reachable`: the small-step transition relation and reachable states under a client protocol predicate `permitted`.
-/

namespace LockedStateMachine

/--
You use `updateAt` to replace the output of a total map `Nat → Value` at a single index while every other index stays unchanged.
-/
def updateAt {Value : Type} (function : Nat → Value) (index : Nat) (value : Value) : Nat → Value :=
  fun other => if other = index then value else function other

/--
You pass a `Component` to `Step` and `Reachable` to instantiate the concurrent driver for a specific locked state machine.
-/
structure Component (State Event Output Failure Context : Type) where
  /-- The initial component state stored inside the lock before any task runs. -/
  initial : State
  /-- The pure state-machine transition that the driver runs atomically under the component lock. -/
  transition : State → Event → Action Output Failure Nat Context × State
  /-- The feedback event constructor that the driver uses after `.create` allocates a handle. -/
  created : Nat → Context → Event
  /-- The feedback event constructor that the driver uses after `.wait` wakes with a `WaitOutcome`. -/
  waited : Nat → WaitOutcome → Context → Event
  /-- The feedback event constructor that the driver uses after `.resume` receives a delivery boolean. -/
  resumed : Nat → Bool → Context → Event

/--
The driver records a `Completion` in `Task.completed` each time a call finishes normally or throws.
-/
inductive Completion (Output Failure : Type) where
  /-- The call completed normally and returned `output`. -/
  | returned (output : Output)
  /-- The call failed and threw `error`. -/
  | threw (error : Failure)
  deriving DecidableEq, Repr

/--
The driver uses `Phase` to track the exact step of one task inside the shell loop.

Because `.entering` is separate from `.suspended`, the model captures the window after lock release and before raw continuation registration.
-/
inductive Phase (Event Context : Type) where
  /-- The task has no active call and can start a new permitted call. -/
  | idle
  /-- The task is ready to acquire the component lock and submit `event` to `transition`. -/
  | running (event : Event)
  /-- The task received `.create context` and will allocate a new continuation handle outside the lock. -/
  | creating (context : Context)
  /-- The task received `.wait handle cancellable context` and did not register its raw continuation yet. -/
  | entering (handle : Nat) (cancellable : Bool) (context : Context)
  /-- The task registered its raw continuation on `handle` and waits until `outcome` becomes `some _`. -/
  | suspended (handle : Nat) (cancellable : Bool) (context : Context) (outcome : Option WaitOutcome)
  /-- The task received `.resume handle context` and will call `resume(returning: ())` on `handle` outside the lock. -/
  | resuming (handle : Nat) (context : Context)
  /-- The task hit a `.trap` action from either the component or `CancellableContinuation`. -/
  | trapped (message : String)
  deriving DecidableEq, Repr

/--
The driver stores the per-task execution state, cancellation flags, and completion history in `Task`.
-/
structure Task (Event Output Failure Context : Type) where
  /-- The most recent top-level call event that this task started. -/
  call : Option Event := none
  /-- The current execution phase of this task in the driver loop. -/
  phase : Phase Event Context := .idle
  /-- Whether Swift task cancellation was requested for this task. -/
  cancelled : Bool := false
  /-- Whether the task cancellation handler already sent `.cancel` for the current wait. -/
  cancelSent : Bool := false
  /-- The history of completed calls for this task, with the newest completion at the head of the list. -/
  completed : List (Option Event × Completion Output Failure) := []

/--
The driver stores the whole concurrent world in `System`.
-/
structure System (State Event Output Failure Context : Type) where
  /-- The component state protected by the state-machine lock. -/
  component : State
  /-- The `CancellableContinuation` state for each handle, where the raw continuation value is the waiter task index. -/
  continuations : Nat → CancellableContinuation.State Nat Unit
  /-- The total number of times the driver resumed the raw continuation for each handle. -/
  rawResumes : Nat → Nat
  /-- The next unused handle number that `.create` will allocate. -/
  nextHandle : Nat
  /-- Maps each allocated handle to the task that created it. -/
  creators : Nat → Nat
  /-- The per-task state indexed by task number. -/
  tasks : Nat → Task Event Output Failure Context

variable {State Event Output Failure Context : Type}

/--
When you start the driver with `System.initial`, the component starts at `component.initial`, all handles are `.idle`, and all tasks are `.idle`.
-/
def System.initial (component : Component State Event Output Failure Context) :
    System State Event Output Failure Context where
  component := component.initial
  continuations := fun _ => .idle
  rawResumes := fun _ => 0
  nextHandle := 0
  creators := fun _ => 0
  tasks := fun _ => {}

/--
When a component `transition` returns `action`, the driver applies `Task.perform` to update the caller task.

On `.complete` or `.fail`, the task returns to `.idle` and pushes `(task.call, ...)` onto `completed`.
On `.wait`, the driver clears `cancelSent` so a newly entered cancellable wait can still deliver a cancellation signal.
-/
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

/--
When a continuation resumes a raw waiter task with `outcome`, the driver delivers `outcome` into a `.suspended ... none` phase.
-/
def Phase.receive (outcome : WaitOutcome) : Phase Event Context → Phase Event Context
  | .suspended handle cancellable context none => .suspended handle cancellable context (some outcome)
  | phase => phase

/--
The driver uses `rawResumption` to extract the target waiter task and `WaitOutcome` from a `CancellableContinuation.Action`.
-/
def rawResumption : CancellableContinuation.Action Nat Unit → Option (Nat × WaitOutcome)
  | .resume (.returning raw _) => some (raw, .resumed)
  | .resume (.throwing raw) => some (raw, .cancelled)
  | .deliver raw _ => some (raw, .resumed)
  | _ => none

/--
The driver uses `System.setTask` to replace one task entry in `system.tasks`.
-/
def System.setTask (system : System State Event Output Failure Context) (task : Nat)
    (value : Task Event Output Failure Context) : System State Event Output Failure Context :=
  { system with tasks := updateAt system.tasks task value }

/--
When the driver calls `System.signal`, the system steps `CancellableContinuation.transition` for `handle` and applies any raw resumption.

If the continuation action resumes a raw continuation `raw`, the driver increments `rawResumes handle` and wakes task `raw` via `Phase.receive`.
-/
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

/--
After `System.signal`, the driver calls `System.settle` to move `task` to `.trapped` on `.trap`, or to `phase` otherwise.
-/
def System.settle (system : System State Event Output Failure Context) (task : Nat)
    (action : CancellableContinuation.Action Nat Unit)
    (phase : Phase Event Context) : System State Event Output Failure Context :=
  match action with
  | .trap message => system.setTask task { system.tasks task with phase := .trapped message }
  | _ => system.setTask task { system.tasks task with phase := phase }

/--
When an `.entering` task registers its raw continuation, the driver runs `System.afterWait`.

The driver first sets the task phase to `.suspended ... none`, then signals `.wait task` so an immediate resumption fills `outcome` in one step.
-/
def System.afterWait (system : System State Event Output Failure Context) (task handle : Nat)
    (cancellable : Bool) (context : Context) : System State Event Output Failure Context :=
  let prepared := system.setTask task
    { system.tasks task with phase := .suspended handle cancellable context none }
  let signalled := prepared.signal handle (.wait task)
  signalled.2.settle task signalled.1 (signalled.2.tasks task).phase

/--
When a `.resuming` task calls `resume(returning: ())`, the driver runs `System.afterResume`.

The driver signals `.resume ()` on `handle` and queues the `component.resumed` feedback event with `reportsDelivered`.
-/
def System.afterResume (component : Component State Event Output Failure Context)
    (system : System State Event Output Failure Context) (task handle : Nat) (context : Context) :
    System State Event Output Failure Context :=
  let signalled := system.signal handle (.resume ())
  signalled.2.settle task signalled.1
    (.running (component.resumed handle signalled.1.reportsDelivered context))

/--
When a task cancellation handler fires on a cancellable wait, the driver runs `System.afterCancel`.

The driver marks `cancelSent` as `true` and signals `.cancel` on `handle`.
-/
def System.afterCancel (system : System State Event Output Failure Context) (task handle : Nat) :
    System State Event Output Failure Context :=
  let prepared := system.setTask task { system.tasks task with cancelSent := true }
  let signalled := prepared.signal handle .cancel
  signalled.2.settle task signalled.1 (signalled.2.tasks task).phase

/--
The driver defines one atomic concurrent step of the system under client protocol `permitted`.
-/
inductive Step (component : Component State Event Output Failure Context)
    (permitted : System State Event Output Failure Context → Nat → Event → Prop) :
    System State Event Output Failure Context → System State Event Output Failure Context → Prop
  /-- An `.idle` task starts a new call `event` allowed by `permitted`. -/
  | start (system : System State Event Output Failure Context) (task : Nat) (event : Event)
      (idle : (system.tasks task).phase = .idle) (allowed : permitted system task event) :
      Step component permitted system
        (system.setTask task { system.tasks task with call := some event, phase := .running event })
  /-- A `.running` task acquires the component lock, runs `component.transition`, and performs the returned action. -/
  | transition (system : System State Event Output Failure Context) (task : Nat) (event : Event)
      (running : (system.tasks task).phase = .running event) :
      Step component permitted system
        ({ system with component := (component.transition system.component event).2 }.setTask task
          ((system.tasks task).perform (component.transition system.component event).1))
  /-- A `.creating` task allocates handle `system.nextHandle`, records itself as creator, and queues `component.created`. -/
  | create (system : System State Event Output Failure Context) (task : Nat) (context : Context)
      (creating : (system.tasks task).phase = .creating context) :
      Step component permitted system
        ({ system with
            nextHandle := system.nextHandle + 1
            creators := updateAt system.creators system.nextHandle task }.setTask task
          { system.tasks task with phase := .running (component.created system.nextHandle context) })
  /-- An `.entering` task registers its raw continuation on `handle` via `System.afterWait`. -/
  | wait (system : System State Event Output Failure Context) (task handle : Nat) (cancellable : Bool)
      (context : Context)
      (entering : (system.tasks task).phase = .entering handle cancellable context) :
      Step component permitted system (system.afterWait task handle cancellable context)
  /-- A `.resuming` task resumes `handle` outside the lock via `System.afterResume`. -/
  | resume (system : System State Event Output Failure Context) (task handle : Nat) (context : Context)
      (resuming : (system.tasks task).phase = .resuming handle context) :
      Step component permitted system (system.afterResume component task handle context)
  /-- The runtime marks `task` as canceled at any point (modeled as a sticky flag, as in Swift `Task`). -/
  | cancelTask (system : System State Event Output Failure Context) (task : Nat) :
      Step component permitted system (system.setTask task { system.tasks task with cancelled := true })
  /-- The cancellation handler of a canceled task sends `.cancel` once while the task is in a cancellable `.entering` or `.suspended` wait. -/
  | cancel (system : System State Event Output Failure Context) (task handle : Nat)
      (context : Context) (outcome : Option WaitOutcome)
      (cancelled : (system.tasks task).cancelled = true)
      (unsent : (system.tasks task).cancelSent = false)
      (waiting : (system.tasks task).phase = .entering handle true context ∨
        (system.tasks task).phase = .suspended handle true context outcome) :
      Step component permitted system (system.afterCancel task handle)
  /-- A `.suspended` task that received `some outcome` resumes execution and queues `component.waited`. -/
  | wake (system : System State Event Output Failure Context) (task handle : Nat) (cancellable : Bool)
      (context : Context) (outcome : WaitOutcome)
      (woken : (system.tasks task).phase = .suspended handle cancellable context (some outcome)) :
      Step component permitted system
        (system.setTask task
          { system.tasks task with phase := .running (component.waited handle outcome context) })

/--
You use `Reachable` to name all system states reachable from `System.initial component` through zero or more `Step` transitions.
-/
inductive Reachable (component : Component State Event Output Failure Context)
    (permitted : System State Event Output Failure Context → Nat → Event → Prop) :
    System State Event Output Failure Context → Prop
  /-- The initial system state is always reachable. -/
  | initial : Reachable component permitted (System.initial component)
  /-- If `system` is reachable and takes one valid `Step` to `next`, then `next` is reachable. -/
  | step {system next : System State Event Output Failure Context} :
      Reachable component permitted system → Step component permitted system next →
      Reachable component permitted next

end LockedStateMachine
