import Shells.Components
import Derived.IteratorStateMachine
import Primitives.IteratorStateMachine.Theorems

open Swift Transpiler Primitives Shells

set_option linter.unusedSimpArgs false

namespace Refinement

variable {State UpstreamElement Output Failure UpstreamFailure : Type}
  [Encode State] [Encode UpstreamElement] [Encode Output] [Encode Failure] [Encode UpstreamFailure]

def encodeIterator (upstream : AsyncIterator UpstreamElement UpstreamFailure) : AsyncIterator Value Value where
  script index :=
    match upstream.script index with
    | .element element => .element (encode element)
    | .finished => .finished
    | .failure error => .failure (encode error)

def finishedUpstream : AsyncIterator UpstreamElement UpstreamFailure where
  script _ := .finished

def iteratorSelf (shell : IteratorShell) (state : State) (identifier : Nat) : Value :=
  .record (("state", encode state) ::
    match shell.upstream with
    | none => []
    | some upstream => [(upstream.name, .iterator identifier)])

def iteratorsWith (shell : IteratorShell) (machine : Machine) (identifier : Nat)
    (upstream : AsyncIterator UpstreamElement UpstreamFailure) : Nat → AsyncIterator Value Value :=
  match shell.upstream with
  | none => machine.iterators
  | some _ => fun other => if other = identifier then encodeIterator upstream else machine.iterators other

def nextMachine (shell : IteratorShell) (machine : Machine) (actor : Value) (state : State) (identifier : Nat)
    (upstream : AsyncIterator UpstreamElement UpstreamFailure) : Machine :=
  { machine with
    locals := [("actor", actor), ("self", iteratorSelf shell state identifier)]
    iterators := iteratorsWith shell machine identifier upstream }

def loopMachine (shell : IteratorShell) (machine : Machine) (actor event : Value) (state : State)
    (identifier : Nat) (upstream : AsyncIterator UpstreamElement UpstreamFailure) : Machine :=
  { machine with
    locals := [("event", event), ("actor", actor), ("self", iteratorSelf shell state identifier)]
    iterators := iteratorsWith shell machine identifier upstream }

def loopStep (program : Program) (body : List Stmt) (machine : Machine) : Evaluation Flow :=
  andThen (evalCondition program (.expression (.literal (.boolean true))) machine) fun holds inner =>
    if holds then withScope machine (execLines program body inner) else (.completed .broke, inner)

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
theorem encode_pair {First Second : Type} [Encode First] [Encode Second] (first : First) (second : Second) :
    encode (first, second) = .tuple [encode first, encode second] := rfl

omit [Encode State] [Encode UpstreamElement] [Encode UpstreamFailure] in
theorem encode_emit (output : Output) :
    encode (IteratorAction.emit output : IteratorAction Output Failure) = .enumCase "emit" [encode output] := rfl

omit [Encode State] [Encode UpstreamElement] [Encode UpstreamFailure] in
theorem encode_finish :
    encode (IteratorAction.finish : IteratorAction Output Failure) = .enumCase "finish" [] := rfl

omit [Encode State] [Encode UpstreamElement] [Encode UpstreamFailure] in
theorem encode_fail (error : Failure) :
    encode (IteratorAction.fail error : IteratorAction Output Failure) = .enumCase "fail" [encode error] := rfl

omit [Encode State] [Encode UpstreamElement] [Encode UpstreamFailure] in
theorem encode_pull :
    encode (IteratorAction.pull : IteratorAction Output Failure) = .enumCase "pull" [] := rfl

omit [Encode State] [Encode Output] [Encode Failure] [Encode UpstreamFailure] in
theorem encode_next : encode (IteratorEvent.next : IteratorEvent UpstreamElement) = .enumCase "next" [] := rfl

omit [Encode State] [Encode Output] [Encode Failure] [Encode UpstreamFailure] in
theorem encode_pulled_some (element : UpstreamElement) :
    encode (IteratorEvent.pulled (some element)) = .enumCase "pulled" [Value.some (encode element)] := rfl

omit [Encode State] [Encode Output] [Encode Failure] [Encode UpstreamFailure] in
theorem encode_pulled_none :
    encode (IteratorEvent.pulled none : IteratorEvent UpstreamElement) = .enumCase "pulled" [Value.none] := rfl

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

theorem evalExpr_tryIf (program : Program) (throwing : Bool) (expression : Expr) (machine : Machine) :
    evalExpr program (tryIf throwing expression) machine = evalExpr program expression machine := by
  cases throwing with
  | false => rfl
  | true =>
    simp only [tryIf, ite_true, evalExpr]

theorem execCases_pull (shell : IteratorShell) (program : Program) (machine : Machine) :
    execCases program (.enumCase "pull" []) shell.cases machine =
      execLines program [.assignment "event" (call (.implicitMember "pulled") [shell.pulled])] machine := by
  unfold IteratorShell.cases
  cases shell.emits <;> cases shell.fails <;> rfl

section Steps

variable (shell : IteratorShell) (coreName : String) (coreArguments : List Ty)
  (transition : Transition State UpstreamElement Output Failure) (denotation : List Value → Outcome Value)
  (program : Program) (machine : Machine) (actor : Value) (identifier : Nat)

theorem loopStep_of_emit (coreIsNamed : shell.core = .named coreName coreArguments)
    (validated : ∀ state event, denotation [encode state, encode event] = .completed (encode (transition state event)))
    (lookup : program.functions.lookup (coreName ++ "." ++ "transition") = some denotation)
    (emits : shell.emits = true) (state nextState : State) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (event : IteratorEvent UpstreamElement) (output : Output) (action : transition state event = (.emit output, nextState)) :
    loopStep program shell.loopBody (loopMachine shell machine actor (encode event) state identifier upstream) =
      (.completed (.returned (encode output)),
        loopMachine shell machine actor (encode event) nextState identifier upstream) := by
  interpret_loop [IteratorShell.cases, coreIsNamed, emits, lookup, validated, action]

theorem loopStep_of_finish (coreIsNamed : shell.core = .named coreName coreArguments)
    (validated : ∀ state event, denotation [encode state, encode event] = .completed (encode (transition state event)))
    (lookup : program.functions.lookup (coreName ++ "." ++ "transition") = some denotation)
    (state nextState : State) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (event : IteratorEvent UpstreamElement) (action : transition state event = (.finish, nextState)) :
    loopStep program shell.loopBody (loopMachine shell machine actor (encode event) state identifier upstream) =
      (.completed (.returned .none), loopMachine shell machine actor (encode event) nextState identifier upstream) := by
  cases emits : shell.emits <;> interpret_loop [IteratorShell.cases, coreIsNamed, emits, lookup, validated, action]

theorem loopStep_of_fail (coreIsNamed : shell.core = .named coreName coreArguments)
    (validated : ∀ state event, denotation [encode state, encode event] = .completed (encode (transition state event)))
    (lookup : program.functions.lookup (coreName ++ "." ++ "transition") = some denotation)
    (fails : shell.fails = true) (state nextState : State) (upstream : AsyncIterator UpstreamElement UpstreamFailure)
    (event : IteratorEvent UpstreamElement) (error : Failure) (action : transition state event = (.fail error, nextState)) :
    loopStep program shell.loopBody (loopMachine shell machine actor (encode event) state identifier upstream) =
      (.thrown (encode error), loopMachine shell machine actor (encode event) nextState identifier upstream) := by
  cases emits : shell.emits <;> interpret_loop [IteratorShell.cases, coreIsNamed, emits, fails, lookup, validated, action]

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

def leaveLoop (program : Program) (evaluation : Evaluation Flow) : Evaluation Flow :=
  match evaluation with
  | (.completed .next, machine) => execLines program [] machine
  | other => other

theorem runBody_nextBody (shell : IteratorShell) (program : Program) (machine : Machine) (actor : Value) (state : State)
    (identifier : Nat) (upstream : AsyncIterator UpstreamElement UpstreamFailure) :
    runBody program (.lines shell.nextBody) (nextMachine shell machine actor state identifier upstream) =
      finishBody (leaveLoop program (iterate program.loopLimit (loopStep program shell.loopBody)
        (loopMachine shell machine actor (encode (IteratorEvent.next : IteratorEvent UpstreamElement)) state
          identifier upstream))) := rfl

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
