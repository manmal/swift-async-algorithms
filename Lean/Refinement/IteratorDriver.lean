import Shells.Components
import Derived.IteratorStateMachine
import Primitives.IteratorStateMachine.Theorems

/-!
# Generic Iterator Shell Refinement

In this file, we prove generically that any `IteratorShell.nextBody` evaluated by `Swift.Interpreter` refines `Primitives.callNext` from `Primitives.IteratorStateMachine.Driver`.
The proof handles both sequences that pull from an upstream iterator and source sequences that have no upstream iterator.

Main laws:
- `iterate_refines_drive`: the Swift `while true` loop matches `Primitives.drive` iteration by iteration when each loop step refines one transition action.
- `next_refines_callNext_with_upstream` and `next_refines_callNext_without_upstream`: whenever `callNext` completes within `pullLimit`, `IteratorShell.nextBody` completes with the same encoded element, `nil`, or thrown error and updates `self.state` and the upstream iterator identically.
- `next_refines_callNext_within_budget_with_upstream` and `next_refines_callNext_within_budget_without_upstream`: combine a `PullsAtMost` budget theorem with the refinement theorem so `next(isolation:)` never exceeds the pull limit.
-/

open Swift Transpiler Primitives Shells

set_option linter.unusedSimpArgs false

namespace Refinement

variable {State UpstreamElement Output Failure UpstreamFailure : Type}
  [Encode State] [Encode UpstreamElement] [Encode Output] [Encode Failure] [Encode UpstreamFailure]

/--
The refinement proof calls `encodeIterator` to lift a Lean `AsyncIterator` script into an `AsyncIterator Value Value` stored in `Machine.iterators`.
-/
def encodeIterator (upstream : AsyncIterator UpstreamElement UpstreamFailure) : AsyncIterator Value Value where
  script index :=
    match upstream.script index with
    | .element element => .element (encode element)
    | .finished => .finished
    | .failure error => .failure (encode error)

/--
The refinement proof uses `finishedUpstream` as the dummy always-finished upstream iterator for source shells whose `shell.upstream` is `none`.
-/
def finishedUpstream : AsyncIterator UpstreamElement UpstreamFailure where
  script _ := .finished

/--
The refinement proof uses `iteratorSelf` to build the `self` struct `.record` for `Iterator`, with `"state"` and (when present) the upstream iterator handle.
-/
def iteratorSelf (shell : IteratorShell) (state : State) (identifier : Nat) : Value :=
  .record (("state", encode state) ::
    match shell.upstream with
    | none => []
    | some upstream => [(upstream.name, .iterator identifier)])

/--
The refinement proof calls `iteratorsWith` to install `encodeIterator upstream` at `identifier` when `shell.upstream` is `some _`, or keep `machine.iterators` unchanged when `none`.
-/
def iteratorsWith (shell : IteratorShell) (machine : Machine) (identifier : Nat)
    (upstream : AsyncIterator UpstreamElement UpstreamFailure) : Nat → AsyncIterator Value Value :=
  match shell.upstream with
  | none => machine.iterators
  | some _ => fun other => if other = identifier then encodeIterator upstream else machine.iterators other

/--
The refinement proof uses `nextMachine` to construct the `Machine` on entry to `Iterator.next(isolation:)` with `actor` and `self` bound.
-/
def nextMachine (shell : IteratorShell) (machine : Machine) (actor : Value) (state : State) (identifier : Nat)
    (upstream : AsyncIterator UpstreamElement UpstreamFailure) : Machine :=
  { machine with
    locals := [("actor", actor), ("self", iteratorSelf shell state identifier)]
    iterators := iteratorsWith shell machine identifier upstream }

/--
The refinement proof uses `loopMachine` to construct the `Machine` at the top of each `while true` iteration with `event`, `actor`, and `self` bound.
-/
def loopMachine (shell : IteratorShell) (machine : Machine) (actor event : Value) (state : State)
    (identifier : Nat) (upstream : AsyncIterator UpstreamElement UpstreamFailure) : Machine :=
  { machine with
    locals := [("event", event), ("actor", actor), ("self", iteratorSelf shell state identifier)]
    iterators := iteratorsWith shell machine identifier upstream }

/--
The refinement proof defines `loopStep` as the exact one-iteration step function that `execStmt` passes to `iterate` for `while true`.
-/
def loopStep (program : Program) (body : List Stmt) (machine : Machine) : Evaluation Flow :=
  andThen (evalCondition program (.expression (.literal (.boolean true))) machine) fun holds inner =>
    if holds then withScope machine (execLines program body inner) else (.completed .broke, inner)

/--
The refinement proof uses `LoopRefines` to state that an `Evaluation Flow` from `iterate` matches the Lean `IterationStep`, next `state`, and next `upstream`.
-/
def LoopRefines (shell : IteratorShell) (machine : Machine) (actor : Value) (identifier : Nat) :
    IterationStep Output (CallFailure Failure UpstreamFailure) → State →
      AsyncIterator UpstreamElement UpstreamFailure → Evaluation Flow → Prop
  | .element output, state, upstream, evaluation =>
    ∃ event, evaluation =
      (.completed (.returned (encode output)), loopMachine shell machine actor event state identifier upstream)
  | .finished, state, upstream, evaluation =>
    ∃ event, evaluation = (.completed (.returned .none), loopMachine shell machine actor event state identifier upstream)
  | .failure (.own error), state, upstream, evaluation =>
    ∃ event, evaluation = (.thrown (encode error), loopMachine shell machine actor event state identifier upstream)
  | .failure (.upstream error), state, upstream, evaluation =>
    ∃ event, evaluation = (.thrown (encode error), loopMachine shell machine actor event state identifier upstream)

/--
The refinement proof uses `NextRefines` to state that the final `Evaluation Value` of `nextBody` returns `encode output`, `Value.none`, or `.thrown (encode error)` with matching updated state and upstream iterator.
-/
def NextRefines (shell : IteratorShell) (machine : Machine) (actor : Value) (identifier : Nat) :
    IterationStep Output (CallFailure Failure UpstreamFailure) → State →
      AsyncIterator UpstreamElement UpstreamFailure → Evaluation Value → Prop
  | .element output, state, upstream, evaluation =>
    ∃ event, evaluation = (.completed (encode output), loopMachine shell machine actor event state identifier upstream)
  | .finished, state, upstream, evaluation =>
    ∃ event, evaluation = (.completed .none, loopMachine shell machine actor event state identifier upstream)
  | .failure (.own error), state, upstream, evaluation =>
    ∃ event, evaluation = (.thrown (encode error), loopMachine shell machine actor event state identifier upstream)
  | .failure (.upstream error), state, upstream, evaluation =>
    ∃ event, evaluation = (.thrown (encode error), loopMachine shell machine actor event state identifier upstream)

omit [Encode State] [Encode UpstreamElement] [Encode Output] [Encode Failure] [Encode UpstreamFailure] in
/--
We unfold `encode (first, second)` to `.tuple [encode first, encode second]` for symbolic execution.
-/
theorem encode_pair {First Second : Type} [Encode First] [Encode Second] (first : First) (second : Second) :
    encode (first, second) = .tuple [encode first, encode second] := rfl

omit [Encode State] [Encode UpstreamElement] [Encode UpstreamFailure] in
/--
We unfold `encode (IteratorAction.emit output)` for symbolic execution of `IteratorShell.cases`.
-/
theorem encode_emit (output : Output) :
    encode (IteratorAction.emit output : IteratorAction Output Failure) = .enumCase "emit" [encode output] := rfl

omit [Encode State] [Encode UpstreamElement] [Encode UpstreamFailure] in
/--
We unfold `encode IteratorAction.finish` for symbolic execution of `IteratorShell.cases`.
-/
theorem encode_finish :
    encode (IteratorAction.finish : IteratorAction Output Failure) = .enumCase "finish" [] := rfl

omit [Encode State] [Encode UpstreamElement] [Encode UpstreamFailure] in
/--
We unfold `encode (IteratorAction.fail error)` for symbolic execution of `IteratorShell.cases`.
-/
theorem encode_fail (error : Failure) :
    encode (IteratorAction.fail error : IteratorAction Output Failure) = .enumCase "fail" [encode error] := rfl

omit [Encode State] [Encode UpstreamElement] [Encode UpstreamFailure] in
/--
We unfold `encode IteratorAction.pull` for symbolic execution of `IteratorShell.cases`.
-/
theorem encode_pull :
    encode (IteratorAction.pull : IteratorAction Output Failure) = .enumCase "pull" [] := rfl

omit [Encode State] [Encode Output] [Encode Failure] [Encode UpstreamFailure] in
/--
We unfold `encode IteratorEvent.next` to `.enumCase "next" []` for symbolic execution.
-/
theorem encode_next : encode (IteratorEvent.next : IteratorEvent UpstreamElement) = .enumCase "next" [] := rfl

omit [Encode State] [Encode Output] [Encode Failure] [Encode UpstreamFailure] in
/--
We unfold `encode (IteratorEvent.pulled (some element))` for symbolic execution.
-/
theorem encode_pulled_some (element : UpstreamElement) :
    encode (IteratorEvent.pulled (some element)) = .enumCase "pulled" [Value.some (encode element)] := rfl

omit [Encode State] [Encode Output] [Encode Failure] [Encode UpstreamFailure] in
/--
We unfold `encode (IteratorEvent.pulled none)` for symbolic execution.
-/
theorem encode_pulled_none :
    encode (IteratorEvent.pulled none : IteratorEvent UpstreamElement) = .enumCase "pulled" [Value.none] := rfl

/--
The proof file defines `interpret_loop` to unfold one iteration of `IteratorShell.loopBody` under `Swift.Interpreter`.
-/
syntax "interpret_loop " "[" Lean.Parser.Tactic.simpArg,* "]" : tactic

macro_rules
  | `(tactic| interpret_loop [$extra,*]) => `(tactic|
      simp [loopStep, IteratorShell.loopBody, transitionStatements, evalCondition, evalExpr,
        andThen, execLines, execStmt, evalArguments, readPlace, Expr.place, Machine.read, Machine.resolve,
        loopMachine, iteratorsWith, callStatic, Literal.value, call, Machine.bind, withScope, Machine.leaveScope,
        Pattern.bindingsAny, Pattern.bindings, Pattern.bindingsAll, execCases, execBlock, leaveSwitch, project,
        projectMember, assign, store, Machine.write, writeFields, setFirst, readFields, iteratorSelf, encode_pair,
        encode_emit, encode_finish, encode_fail, encode_pull, encode_next, encode_pulled_some, encode_pulled_none,
        caseLines, Machine.bindAll, List.lookup, IteratorShell.pulled, invokeMethod, callMethod,
        advanceIterator, AsyncIterator.next, encodeIterator, labeled, nilLiteral, $extra,*])

/--
We prove that `tryIf` does not change `evalExpr` because `.tryOperator .propagate` propagates outcomes transparently.
-/
theorem evalExpr_tryIf (program : Program) (throwing : Bool) (expression : Expr) (machine : Machine) :
    evalExpr program (tryIf throwing expression) machine = evalExpr program expression machine := by
  cases throwing with
  | false => rfl
  | true =>
    simp only [tryIf, ite_true, evalExpr]

/--
We prove that dispatching `.enumCase "pull" []` against `shell.cases` always reaches the `.pull` assignment branch regardless of `shell.emits` and `shell.fails`.
-/
theorem execCases_pull (shell : IteratorShell) (program : Program) (machine : Machine) :
    execCases program (.enumCase "pull" []) shell.cases machine =
      execLines program [.assignment "event" (call (.implicitMember "pulled") [shell.pulled])] machine := by
  unfold IteratorShell.cases
  cases shell.emits <;> cases shell.fails <;> rfl

section Steps

variable (shell : IteratorShell) (coreName : String) (coreArguments : List Ty)
  (transition : Transition State UpstreamElement Output Failure) (denotation : List Value → Outcome Value)
  (program : Program) (machine : Machine) (actor : Value) (identifier : Nat)

/--
We prove that when `transition` returns `.emit output` and `shell.emits = true`, one `loopStep` updates `self.state` and returns `encode output`.
-/
theorem loopStep_of_emit (coreIsNamed : shell.core = .named coreName coreArguments)
    (validated : ∀ state event, denotation [encode state, encode event] = .completed (encode (transition state event)))
    (lookup : program.functions.lookup (coreName ++ "." ++ "transition") = some denotation)
    (emits : shell.emits = true) (state nextState : State) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (event : IteratorEvent UpstreamElement) (output : Output) (action : transition state event = (.emit output, nextState)) :
    loopStep program shell.loopBody (loopMachine shell machine actor (encode event) state identifier upstream) =
      (.completed (.returned (encode output)),
        loopMachine shell machine actor (encode event) nextState identifier upstream) := by
  interpret_loop [IteratorShell.cases, coreIsNamed, emits, lookup, validated, action]

/--
We prove that when `transition` returns `.finish`, one `loopStep` updates `self.state` and returns `Value.none` (`nil`).
-/
theorem loopStep_of_finish (coreIsNamed : shell.core = .named coreName coreArguments)
    (validated : ∀ state event, denotation [encode state, encode event] = .completed (encode (transition state event)))
    (lookup : program.functions.lookup (coreName ++ "." ++ "transition") = some denotation)
    (state nextState : State) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (event : IteratorEvent UpstreamElement) (action : transition state event = (.finish, nextState)) :
    loopStep program shell.loopBody (loopMachine shell machine actor (encode event) state identifier upstream) =
      (.completed (.returned .none), loopMachine shell machine actor (encode event) nextState identifier upstream) := by
  cases emits : shell.emits <;> interpret_loop [IteratorShell.cases, coreIsNamed, emits, lookup, validated, action]

/--
We prove that when `transition` returns `.fail error` and `shell.fails = true`, one `loopStep` updates `self.state` and throws `encode error`.
-/
theorem loopStep_of_fail (coreIsNamed : shell.core = .named coreName coreArguments)
    (validated : ∀ state event, denotation [encode state, encode event] = .completed (encode (transition state event)))
    (lookup : program.functions.lookup (coreName ++ "." ++ "transition") = some denotation)
    (fails : shell.fails = true) (state nextState : State) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (event : IteratorEvent UpstreamElement) (error : Failure) (action : transition state event = (.fail error, nextState)) :
    loopStep program shell.loopBody (loopMachine shell machine actor (encode event) state identifier upstream) =
      (.thrown (encode error), loopMachine shell machine actor (encode event) nextState identifier upstream) := by
  cases emits : shell.emits <;> interpret_loop [IteratorShell.cases, coreIsNamed, emits, fails, lookup, validated, action]

/--
We prove that for a shell with no upstream (`shell.upstream = none`), a `.pull` action updates `self.state`, sets `event` to `.pulled none`, and continues the loop.
-/
theorem loopStep_of_pull_without_upstream (coreIsNamed : shell.core = .named coreName coreArguments)
    (validated : ∀ state event, denotation [encode state, encode event] = .completed (encode (transition state event)))
    (lookup : program.functions.lookup (coreName ++ "." ++ "transition") = some denotation)
    (absent : shell.upstream = none) (state nextState : State) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (event : IteratorEvent UpstreamElement) (action : transition state event = (.pull, nextState)) :
    loopStep program shell.loopBody (loopMachine shell machine actor (encode event) state identifier upstream) =
      (.completed .next,
        loopMachine shell machine actor (encode (IteratorEvent.pulled none : IteratorEvent UpstreamElement)) nextState
          identifier upstream) := by
  interpret_loop [coreIsNamed, execCases_pull, lookup, validated, action, absent]

/--
We prove that for a shell with a distinct upstream property name, a `.pull` action advances the upstream iterator.
The loop then feeds `.pulled` back into `event` or throws the upstream error.
-/
theorem loopStep_of_pull_with_upstream (coreIsNamed : shell.core = .named coreName coreArguments)
    (validated : ∀ state event, denotation [encode state, encode event] = .completed (encode (transition state event)))
    (lookup : program.functions.lookup (coreName ++ "." ++ "transition") = some denotation)
    (property : Upstream) (present : shell.upstream = some property)
    (distinct : property.name ∉ ["state", "step", "event", "actor", "self"])
    (state nextState : State) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (event : IteratorEvent UpstreamElement) (action : transition state event = (.pull, nextState)) :
    loopStep program shell.loopBody (loopMachine shell machine actor (encode event) state identifier upstream) =
      match upstream.script 0 with
      | .element element =>
        (.completed .next,
          loopMachine shell machine actor (encode (IteratorEvent.pulled (some element))) nextState identifier
            upstream.next.2)
      | .finished =>
        (.completed .next,
          loopMachine shell machine actor (encode (IteratorEvent.pulled none : IteratorEvent UpstreamElement))
            nextState identifier upstream.next.2)
      | .failure error =>
        (.thrown (encode error), loopMachine shell machine actor (encode event) nextState identifier upstream.next.2) := by
  simp only [List.mem_cons, List.not_mem_nil, not_or] at distinct
  obtain ⟨notState, notStep, notEvent, notActor, notSelf, -⟩ := distinct
  have differentState : (property.name == "state") = false := by simpa using notState
  have differentStep : (property.name == "step") = false := by simpa using notStep
  have differentEvent : (property.name == "event") = false := by simpa using notEvent
  have differentActor : (property.name == "actor") = false := by simpa using notActor
  have differentSelf : (property.name == "self") = false := by simpa using notSelf
  rcases script : upstream.script 0 with element | _ | error <;>
    interpret_loop [coreIsNamed, execCases_pull, evalExpr_tryIf, lookup, validated, action, present, script,
      differentState, differentStep, differentEvent, differentActor, differentSelf] <;>
    (funext other; by_cases same : other = identifier <;> simp [same])

end Steps

section Loop

variable (shell : IteratorShell) (transition : Transition State UpstreamElement Output Failure) (machine : Machine)
  (actor : Value) (identifier : Nat) (step : Machine → Evaluation Flow)
  (Admissible : AsyncIterator UpstreamElement UpstreamFailure → Prop)

/--
We prove by induction on `remaining` that `iterate (remaining + 1) step` satisfies `LoopRefines` whenever `Primitives.drive` completes within `remaining` pulls.

For a Swift engineer, this lemma lifts single-step correctness of `loopBody` into full multi-pull loop equivalence.
The lemma assumes each of the four action branches (`emit`, `finish`, `fail`, `pull`) refines the corresponding `drive` case on `Admissible` upstream iterators.
-/
theorem iterate_refines_drive
    (admissibleNext : ∀ upstream, Admissible upstream → Admissible upstream.next.2)
    (stepOfEmit : ∀ state nextState upstream event output, Admissible upstream →
      transition state event = (.emit output, nextState) →
      step (loopMachine shell machine actor (encode event) state identifier upstream) =
        (.completed (.returned (encode output)),
          loopMachine shell machine actor (encode event) nextState identifier upstream))
    (stepOfFinish : ∀ state nextState upstream event, Admissible upstream →
      transition state event = (.finish, nextState) →
      step (loopMachine shell machine actor (encode event) state identifier upstream) =
        (.completed (.returned .none), loopMachine shell machine actor (encode event) nextState identifier upstream))
    (stepOfFail : ∀ state nextState upstream event error, Admissible upstream →
      transition state event = (.fail error, nextState) →
      step (loopMachine shell machine actor (encode event) state identifier upstream) =
        (.thrown (encode error), loopMachine shell machine actor (encode event) nextState identifier upstream))
    (stepOfPull : ∀ state nextState upstream event, Admissible upstream →
      transition state event = (.pull, nextState) →
      step (loopMachine shell machine actor (encode event) state identifier upstream) =
        match upstream.script 0 with
        | .element element =>
          (.completed .next,
            loopMachine shell machine actor (encode (IteratorEvent.pulled (some element))) nextState identifier
              upstream.next.2)
        | .finished =>
          (.completed .next,
            loopMachine shell machine actor (encode (IteratorEvent.pulled none : IteratorEvent UpstreamElement))
              nextState identifier upstream.next.2)
        | .failure error =>
          (.thrown (encode error),
            loopMachine shell machine actor (encode event) nextState identifier upstream.next.2)) :
    ∀ (remaining pulls : Nat) (event : IteratorEvent UpstreamElement) (state : State)
      (upstream : AsyncIterator UpstreamElement UpstreamFailure)
      (result : IterationStep Output (CallFailure Failure UpstreamFailure)) (finalState : State)
      (finalUpstream : AsyncIterator UpstreamElement UpstreamFailure) (finalPulls : Nat),
      Admissible upstream →
      drive transition remaining pulls event state upstream = .completed result finalState finalUpstream finalPulls →
      LoopRefines shell machine actor identifier result finalState finalUpstream
        (iterate (remaining + 1) step (loopMachine shell machine actor (encode event) state identifier upstream)) := by
  intro remaining
  induction remaining with
  | zero =>
    intro pulls event state upstream result finalState finalUpstream finalPulls admissible completed
    rcases action : transition state event with ⟨kind, nextState⟩
    cases kind with
    | emit output =>
      rw [drive_of_emit transition _ _ _ action] at completed
      cases completed
      simp only [iterate, stepOfEmit _ _ _ _ _ admissible action]
      exact ⟨_, rfl⟩
    | finish =>
      rw [drive_of_finish transition _ _ _ action] at completed
      cases completed
      simp only [iterate, stepOfFinish _ _ _ _ admissible action]
      exact ⟨_, rfl⟩
    | fail error =>
      rw [drive_of_fail transition _ _ _ action] at completed
      cases completed
      simp only [iterate, stepOfFail _ _ _ _ _ admissible action]
      exact ⟨_, rfl⟩
    | pull =>
      rw [drive_of_pull_without_remaining_pulls transition _ _ action] at completed
      cases completed
  | succ remaining induction =>
    intro pulls event state upstream result finalState finalUpstream finalPulls admissible completed
    rcases action : transition state event with ⟨kind, nextState⟩
    cases kind with
    | emit output =>
      rw [drive_of_emit transition _ _ _ action] at completed
      cases completed
      simp only [iterate, stepOfEmit _ _ _ _ _ admissible action]
      exact ⟨_, rfl⟩
    | finish =>
      rw [drive_of_finish transition _ _ _ action] at completed
      cases completed
      simp only [iterate, stepOfFinish _ _ _ _ admissible action]
      exact ⟨_, rfl⟩
    | fail error =>
      rw [drive_of_fail transition _ _ _ action] at completed
      cases completed
      simp only [iterate, stepOfFail _ _ _ _ _ admissible action]
      exact ⟨_, rfl⟩
    | pull =>
      have pulled := stepOfPull state nextState upstream event admissible action
      rcases script : upstream.script 0 with element | _ | error
      · rw [drive_of_pull_of_upstream_element transition _ _ _ action script] at completed
        rw [script] at pulled
        rw [iterate, pulled]
        exact induction _ _ _ _ _ _ _ _ (admissibleNext upstream admissible) completed
      · rw [drive_of_pull_of_upstream_finished transition _ _ _ action script] at completed
        rw [script] at pulled
        rw [iterate, pulled]
        exact induction _ _ _ _ _ _ _ _ (admissibleNext upstream admissible) completed
      · rw [drive_of_pull_of_upstream_failure transition _ _ _ action script] at completed
        cases completed
        rw [script] at pulled
        simp only [iterate, pulled]
        exact ⟨_, rfl⟩

end Loop

/--
The refinement proof uses `leaveLoop` to match the empty tail `execLines program []` that follows the `while` statement inside `IteratorShell.nextBody`.
-/
def leaveLoop (program : Program) (evaluation : Evaluation Flow) : Evaluation Flow :=
  match evaluation with
  | (.completed .next, machine) => execLines program [] machine
  | other => other

/--
We unfold `runBody` on `shell.nextBody` directly to `finishBody (leaveLoop ... (iterate ...))` starting from `IteratorEvent.next`.
-/
theorem runBody_nextBody (shell : IteratorShell) (program : Program) (machine : Machine) (actor : Value) (state : State)
    (identifier : Nat) (upstream : AsyncIterator UpstreamElement UpstreamFailure) :
    runBody program (.lines shell.nextBody) (nextMachine shell machine actor state identifier upstream) =
      finishBody (leaveLoop program (iterate program.loopLimit (loopStep program shell.loopBody)
        (loopMachine shell machine actor (encode (IteratorEvent.next : IteratorEvent UpstreamElement)) state
          identifier upstream))) := rfl

/--
We prove that `finishBody (leaveLoop program evaluation)` turns a `LoopRefines` result into the matching `NextRefines` result.
-/
theorem finishBody_of_loopRefines (shell : IteratorShell) (program : Program) (machine : Machine) (actor : Value)
    (identifier : Nat) (result : IterationStep Output (CallFailure Failure UpstreamFailure)) (state : State)
    (upstream : AsyncIterator UpstreamElement UpstreamFailure) (evaluation : Evaluation Flow)
    (refines : LoopRefines shell machine actor identifier result state upstream evaluation) :
    NextRefines shell machine actor identifier result state upstream
      (finishBody (leaveLoop program evaluation)) := by
  rcases result with output | _ | error
  · obtain ⟨event, rfl⟩ := refines
    exact ⟨event, rfl⟩
  · obtain ⟨event, rfl⟩ := refines
    exact ⟨event, rfl⟩
  · rcases error with error | error
    · obtain ⟨event, rfl⟩ := refines
      exact ⟨event, rfl⟩
    · obtain ⟨event, rfl⟩ := refines
      exact ⟨event, rfl⟩

section Next

variable (shell : IteratorShell) (coreName : String) (coreArguments : List Ty)
  (transition : Transition State UpstreamElement Output Failure) (denotation : List Value → Outcome Value)
  (program : Program) (machine : Machine) (actor : Value) (identifier : Nat)

/--
We prove that `IteratorShell.nextBody` with an upstream iterator refines `Primitives.callNext` when `callNext` completes within `pullLimit`.

For a Swift engineer, this theorem guarantees that one call to `next(isolation:)` emits, finishes, or throws identically to the Lean iterator driver.
The call also leaves `state` and `upstream` in the exact modeled states.
The theorem assumes `Swift.Interpreter` semantics, a validated `transition`, `program.loopLimit = pullLimit + 1`, `shell.emits`/`shell.fails` matching reachable actions, and an upstream property name distinct from local variables.
-/
theorem next_refines_callNext_with_upstream (coreIsNamed : shell.core = .named coreName coreArguments)
    (validated : ∀ state event, denotation [encode state, encode event] = .completed (encode (transition state event)))
    (lookup : program.functions.lookup (coreName ++ "." ++ "transition") = some denotation)
    (handlesEmit : ∀ state event output nextState, transition state event = (.emit output, nextState) →
      shell.emits = true)
    (handlesFail : ∀ state event error nextState, transition state event = (.fail error, nextState) →
      shell.fails = true)
    (property : Upstream) (present : shell.upstream = some property)
    (distinct : property.name ∉ ["state", "step", "event", "actor", "self"])
    (pullLimit : Nat) (limit : program.loopLimit = pullLimit + 1) (state : State)
    (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (result : IterationStep Output (CallFailure Failure UpstreamFailure)) (finalState : State)
    (finalUpstream : AsyncIterator UpstreamElement UpstreamFailure) (pulls : Nat)
    (completed : callNext transition pullLimit state upstream = .completed result finalState finalUpstream pulls) :
    NextRefines shell machine actor identifier result finalState finalUpstream
      (runBody program (.lines shell.nextBody) (nextMachine shell machine actor state identifier upstream)) := by
  rw [runBody_nextBody, limit]
  apply finishBody_of_loopRefines
  exact iterate_refines_drive shell transition machine actor identifier (loopStep program shell.loopBody)
    (fun _ => True) (fun _ _ => trivial)
    (fun _ _ _ _ _ _ action => loopStep_of_emit shell coreName coreArguments transition denotation program machine
      actor identifier coreIsNamed validated lookup (handlesEmit _ _ _ _ action) _ _ _ _ _ action)
    (fun _ _ _ _ _ action => loopStep_of_finish shell coreName coreArguments transition denotation program machine
      actor identifier coreIsNamed validated lookup _ _ _ _ action)
    (fun _ _ _ _ _ _ action => loopStep_of_fail shell coreName coreArguments transition denotation program machine
      actor identifier coreIsNamed validated lookup (handlesFail _ _ _ _ action) _ _ _ _ _ action)
    (fun _ _ _ _ _ action => loopStep_of_pull_with_upstream shell coreName coreArguments transition denotation program
      machine actor identifier coreIsNamed validated lookup property present distinct _ _ _ _ action)
    pullLimit 0 .next state upstream result finalState finalUpstream pulls trivial completed

/--
We prove that `IteratorShell.nextBody` for a source shell (`shell.upstream = none`) refines `Primitives.callNext` against `finishedUpstream`.

For a Swift engineer, this theorem guarantees that a source sequence's `next(isolation:)` emits, finishes, or throws identically to the Lean driver with no upstream iterator.
The theorem assumes `Swift.Interpreter` semantics, a validated `transition`, `program.loopLimit = pullLimit + 1`, and `shell.emits`/`shell.fails` covering every reachable action.
-/
theorem next_refines_callNext_without_upstream (coreIsNamed : shell.core = .named coreName coreArguments)
    (validated : ∀ state event, denotation [encode state, encode event] = .completed (encode (transition state event)))
    (lookup : program.functions.lookup (coreName ++ "." ++ "transition") = some denotation)
    (handlesEmit : ∀ state event output nextState, transition state event = (.emit output, nextState) →
      shell.emits = true)
    (handlesFail : ∀ state event error nextState, transition state event = (.fail error, nextState) →
      shell.fails = true)
    (absent : shell.upstream = none) (pullLimit : Nat) (limit : program.loopLimit = pullLimit + 1) (state : State)
    (result : IterationStep Output (CallFailure Failure UpstreamFailure)) (finalState : State)
    (finalUpstream : AsyncIterator UpstreamElement UpstreamFailure) (pulls : Nat)
    (completed : callNext transition pullLimit state finishedUpstream =
      .completed result finalState finalUpstream pulls) :
    NextRefines shell machine actor identifier result finalState finalUpstream
      (runBody program (.lines shell.nextBody)
        (nextMachine shell machine actor state identifier
          (finishedUpstream : AsyncIterator UpstreamElement UpstreamFailure))) := by
  have independent : ∀ (event : Value) (state : State) (upstream other : AsyncIterator UpstreamElement UpstreamFailure),
      loopMachine shell machine actor event state identifier upstream =
        loopMachine shell machine actor event state identifier other := by
    intro event state upstream other
    simp [loopMachine, iteratorsWith, absent]
  rw [runBody_nextBody, limit]
  apply finishBody_of_loopRefines
  exact iterate_refines_drive shell transition machine actor identifier (loopStep program shell.loopBody)
    (fun upstream => ∀ index, upstream.script index = .finished) (fun _ finished index => finished (index + 1))
    (fun _ _ _ _ _ _ action => loopStep_of_emit shell coreName coreArguments transition denotation program machine
      actor identifier coreIsNamed validated lookup (handlesEmit _ _ _ _ action) _ _ _ _ _ action)
    (fun _ _ _ _ _ action => loopStep_of_finish shell coreName coreArguments transition denotation program machine
      actor identifier coreIsNamed validated lookup _ _ _ _ action)
    (fun _ _ _ _ _ _ action => loopStep_of_fail shell coreName coreArguments transition denotation program machine
      actor identifier coreIsNamed validated lookup (handlesFail _ _ _ _ action) _ _ _ _ _ action)
    (fun _ _ upstream _ finished action => by
      rw [loopStep_of_pull_without_upstream shell coreName coreArguments transition denotation program machine actor
        identifier coreIsNamed validated lookup absent _ _ _ _ action, finished 0, independent _ _ upstream.next.2])
    pullLimit 0 .next state finishedUpstream result finalState finalUpstream pulls (fun _ => rfl) completed

/--
We prove that if a state machine obeys `PullsAtMost transition budget .next state`, then `next(isolation:)` with an upstream iterator always completes and refines `callNext` for any `program.loopLimit ≥ budget + 1`.

For a Swift engineer, this theorem guarantees both termination within `budget` pulls and exact functional equivalence to the Lean model for every upstream script.
The theorem assumes `Swift.Interpreter` semantics, a validated `transition`, `PullsAtMost`, `budget + 1 ≤ program.loopLimit`, and well-formed shell configuration.
-/
theorem next_refines_callNext_within_budget_with_upstream (coreIsNamed : shell.core = .named coreName coreArguments)
    (validated : ∀ state event, denotation [encode state, encode event] = .completed (encode (transition state event)))
    (lookup : program.functions.lookup (coreName ++ "." ++ "transition") = some denotation)
    (handlesEmit : ∀ state event output nextState, transition state event = (.emit output, nextState) →
      shell.emits = true)
    (handlesFail : ∀ state event error nextState, transition state event = (.fail error, nextState) →
      shell.fails = true)
    (property : Upstream) (present : shell.upstream = some property)
    (distinct : property.name ∉ ["state", "step", "event", "actor", "self"])
    (budget : Nat) (enough : budget + 1 ≤ program.loopLimit) (state : State)
    (within : PullsAtMost transition budget .next state) (upstream : AsyncIterator UpstreamElement UpstreamFailure) :
    ∃ result finalState finalUpstream pulls,
      callNext transition budget state upstream = .completed result finalState finalUpstream pulls ∧
      NextRefines shell machine actor identifier result finalState finalUpstream
        (runBody program (.lines shell.nextBody) (nextMachine shell machine actor state identifier upstream)) := by
  obtain ⟨result, finalState, finalUpstream, pulls, completed, -⟩ :=
    drive_completes_within_budget transition budget (program.loopLimit - 1) 0 .next state upstream within (by omega)
  have same : callNext transition budget state upstream = callNext transition (program.loopLimit - 1) state upstream :=
    drive_independent_of_pull_limit_within_budget transition budget budget (program.loopLimit - 1) 0 .next state
      upstream within (Nat.le_refl budget) (by omega)
  exact ⟨result, finalState, finalUpstream, pulls, same.trans completed,
    next_refines_callNext_with_upstream shell coreName coreArguments transition denotation program machine actor
      identifier coreIsNamed validated lookup handlesEmit handlesFail property present distinct
      (program.loopLimit - 1) (by omega) state upstream result finalState finalUpstream pulls completed⟩

/--
We prove that if a source state machine obeys `PullsAtMost transition budget .next state`, then `next(isolation:)` with no upstream always completes and refines `callNext` for any `program.loopLimit ≥ budget + 1`.

For a Swift engineer, this theorem guarantees bounded termination and exact agreement with the Lean model without an upstream sequence.
The theorem assumes `Swift.Interpreter` semantics, a validated `transition`, `PullsAtMost`, and `budget + 1 ≤ program.loopLimit`.
-/
theorem next_refines_callNext_within_budget_without_upstream (coreIsNamed : shell.core = .named coreName coreArguments)
    (validated : ∀ state event, denotation [encode state, encode event] = .completed (encode (transition state event)))
    (lookup : program.functions.lookup (coreName ++ "." ++ "transition") = some denotation)
    (handlesEmit : ∀ state event output nextState, transition state event = (.emit output, nextState) →
      shell.emits = true)
    (handlesFail : ∀ state event error nextState, transition state event = (.fail error, nextState) →
      shell.fails = true)
    (absent : shell.upstream = none) (budget : Nat) (enough : budget + 1 ≤ program.loopLimit) (state : State)
    (within : PullsAtMost transition budget .next state) :
    ∃ result finalState finalUpstream pulls,
      callNext transition budget state (finishedUpstream : AsyncIterator UpstreamElement UpstreamFailure) =
        .completed result finalState finalUpstream pulls ∧
      NextRefines shell machine actor identifier result finalState finalUpstream
        (runBody program (.lines shell.nextBody)
          (nextMachine shell machine actor state identifier
            (finishedUpstream : AsyncIterator UpstreamElement UpstreamFailure))) := by
  obtain ⟨result, finalState, finalUpstream, pulls, completed, -⟩ :=
    drive_completes_within_budget transition budget (program.loopLimit - 1) 0 .next state
      (finishedUpstream : AsyncIterator UpstreamElement UpstreamFailure) within (by omega)
  have same : callNext transition budget state (finishedUpstream : AsyncIterator UpstreamElement UpstreamFailure) =
      callNext transition (program.loopLimit - 1) state finishedUpstream :=
    drive_independent_of_pull_limit_within_budget transition budget budget (program.loopLimit - 1) 0 .next state
      finishedUpstream within (Nat.le_refl budget) (by omega)
  exact ⟨result, finalState, finalUpstream, pulls, same.trans completed,
    next_refines_callNext_without_upstream shell coreName coreArguments transition denotation program machine actor
      identifier coreIsNamed validated lookup handlesEmit handlesFail absent (program.loopLimit - 1) (by omega) state
      result finalState finalUpstream pulls completed⟩

end Next

end Refinement
