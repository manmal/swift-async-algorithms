import Lean
import Transpiler.Encode
import Transpiler.Lemmas

/-!
# Automatic Validation Tactic (`swift_validation`)

In this file, we define the `swift_validation` tactic that proves equivalence between each derived Swift function and its source Lean definition under `Swift.Interpreter`.
The tactic introduces all arguments and finds the variables or Boolean terms that block kernel reduction.
It splits on those blockers, rewrites list and filter lemmas, and discharges leaves with `kernelReflexivity`.

Main definitions:
- `kernelReflexivity`: checks definitional equality directly in the Lean kernel through an auxiliary lemma.
- `Blocker`, `guardedWhnf`, `majorBlocker?`, `stuckBlocker?`, and `collectBlockers`: locate the exact variables, lists, or Boolean terms that stop reduction without unfolding opaque list operations.
- `normalizeGoal`, `simplifyLists`, `splitBoolean`, and `proveByCases`: alternate case splits, guarded reduction, and list simplification up to depth 8.
- `swift_validation`: the custom tactic invoked by `derive_swift` for every non-manual function.
-/

open Lean Meta Elab Tactic

namespace Transpiler

/--
The tactic calls `kernelReflexivity` to close an equality goal directly in the Lean kernel with `rfl` via an auxiliary lemma.

It disables `Elab.async` so kernel type checking fails immediately on non-defeq goals and returns `false`.
-/
def kernelReflexivity (goal : MVarId) : MetaM Bool := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let some (_, lhs, _) := target.eq? | return false
  let freeVariables := (← getLCtx).foldl (init := #[]) fun freeVariables declaration =>
    if declaration.isImplementationDetail then freeVariables else freeVariables.push declaration.toExpr
  let type ← mkForallFVars freeVariables target
  let value ← mkLambdaFVars freeVariables (← mkEqRefl lhs)
  try
    let name ← withOptions (Elab.async.set · false) (mkAuxLemma [] type value)
    goal.assign (mkAppN (mkConst name) freeVariables)
    return true
  catch _ =>
    return false

/--
The tactic calls `isSplittable` to check whether a local variable has a non-`Nat`, non-`String`, non-class, non-`Prop` inductive type suitable for `cases`.
-/
def isSplittable (freeVariable : FVarId) : MetaM Bool := do
  let declaration ← freeVariable.getDecl
  if declaration.isImplementationDetail then return false
  let type ← whnf declaration.type
  match type.getAppFn with
  | .const name _ =>
    if name == ``Nat || name == ``String then return false
    if (← isClass? type).isSome then return false
    match (← getEnv).find? name with
    | some (.inductInfo _) => return !(← isProp type)
    | _ => return false
  | _ => return false

/--
The tactic calls `isListVariable` to check whether a local variable has type `List _`.
-/
def isListVariable (freeVariable : FVarId) : MetaM Bool := do
  return (← whnf (← freeVariable.getType)).isAppOf ``List

/--
The tactic uses `Blocker` to classify a term that stops kernel reduction of a validation goal.
-/
inductive Blocker where
  /-- A splittable non-list inductive local variable that blocks a `match` or projection. -/
  | freeVariable (identifier : FVarId)
  /-- A `List` local variable that blocks a guarded list or filter operation. -/
  | listOperand (identifier : FVarId)
  /-- A Boolean expression inside a stuck `ite` condition that the tactic splits via `generalize` and `cases`. -/
  | booleanTerm (term : Expr)

/--
The tactic lists in `guardedFunctions` each list or filter function together with the argument index of its list operand.

The tactic refuses to unfold these functions in `guardedWhnf` when that list argument does not reduce to a constructor so list lemmas match cleanly.
-/
def guardedFunctions : List (Name × Nat) := [
  (``List.map, 3), (``List.length, 1), (``List.isEmpty, 1), (``List.append, 1), (``List.filter, 2),
  (``List.head?, 1), (``List.tail, 1), (``Swift.filterValues, 1), (``Transpiler.filterMapped, 3)
]

/--
The tactic calls `kernelValue?` to reduce `term` in the Lean kernel and succeed only when the result is a literal or constructor application.
-/
def kernelValue? (term : Expr) : MetaM (Option Expr) := do
  match Kernel.whnf (← getEnv) (← getLCtx) term with
  | .ok reduced =>
    if reduced.isLit then return some reduced
    if (← isConstructorApp? reduced).isSome then return some reduced
    return none
  | .error _ => return none

/--
The tactic calls `stuckCondition?` to detect an `ite (condition = true) ...` whose `Decidable.decide` value does not reduce in the kernel.
-/
def stuckCondition? (term : Expr) : MetaM (Option Expr) := do
  if term.isAppOfArity ``ite 5 then
    let arguments := term.getAppArgs
    let decision := mkApp2 (mkConst ``Decidable.decide) arguments[1]! arguments[2]!
    if (← kernelValue? decision).isNone then
      match arguments[1]!.eq? with
      | some (_, condition, .const ``Bool.true _) => return some condition
      | _ => return none
  return none

/--
The tactic calls `deltaStep?` to unfold the head `defnInfo` constant of `term` by one step and beta-reduce its arguments.
-/
def deltaStep? (term : Expr) : MetaM (Option Expr) := do
  match term.getAppFn with
  | .const name levels =>
    match (← getEnv).find? name with
    | some (.defnInfo information) =>
      return some ((← instantiateValueLevelParams (.defnInfo information) levels).betaRev term.getAppRevArgs)
    | _ => return none
  | _ => return none

/--
The tactic calls `reducibleArguments` to mark which argument positions of an application are explicit non-proof arguments worth descending into.
-/
def reducibleArguments (term : Expr) : MetaM (Array Bool) := do
  let information ← getFunInfoNArgs term.getAppFn term.getAppNumArgs
  return (List.range term.getAppNumArgs).toArray.map fun index =>
    match information.paramInfo[index]? with
    | some parameter => parameter.isExplicit && !parameter.isProp
    | none => true

/--
The tactic calls `isGuardedStuck` to check whether `term` is either a stuck `ite` or a `guardedFunctions` call on a symbolic list.
-/
def isGuardedStuck (term : Expr) : MetaM Bool := do
  if (← stuckCondition? term).isSome then return true
  match term.getAppFn with
  | .const name _ =>
    match guardedFunctions.lookup name with
    | some index =>
      match term.getAppArgs[index]? with
      | some list => return (← kernelValue? list).isNone
      | none => return false
    | none => return false
  | _ => return false

mutual

/--
The tactic calls `guardedWhnf` to return a kernel literal or constructor value if `term` reduces to one, or else step with `guardedSteps`.
-/
partial def guardedWhnf (term : Expr) : MetaM Expr := do
  if let some value ← kernelValue? term then return value
  guardedSteps term

/--
The tactic calls `guardedSteps` to beta-, zeta-, projection-, matcher-, recursor-, and delta-reduce `term` while stopping at `isGuardedStuck` terms.
-/
partial def guardedSteps (term : Expr) : MetaM Expr := do
  let term := term.headBeta
  match term with
  | .mdata _ inner => guardedSteps inner
  | .letE _ _ value body _ => guardedSteps (body.instantiate1 value)
  | .proj _ index base =>
    let base ← guardedWhnf base
    match ← projectCore? base index with
    | some projected => guardedSteps projected
    | none => return term.updateProj! base
  | _ =>
    if let .proj _ index base := term.getAppFn then
      let base ← guardedWhnf base
      match ← projectCore? base index with
      | some projected => return ← guardedSteps (mkAppN projected term.getAppArgs)
      | none => return mkAppN (term.getAppFn.updateProj! base) term.getAppArgs
    if ← isGuardedStuck term then return term
    if let some application ← matchMatcherApp? term then
      let mut discriminants := #[]
      for discriminant in application.discrs do
        match ← kernelValue? discriminant with
        | some value => discriminants := discriminants.push value
        | none => return term
      let rebuilt := mkAppN (.const application.matcherName application.matcherLevels.toList)
        (application.params ++ #[application.motive] ++ discriminants ++ application.alts ++ application.remaining)
      let reduced ← whnfCore rebuilt
      if reduced == rebuilt then return term
      return ← guardedSteps reduced
    if let .const name _ := term.getAppFn then
      if let some (.recInfo recursor) := (← getEnv).find? name then
        let arguments := term.getAppArgs
        match arguments[recursor.getMajorIdx]? with
        | some major =>
          match ← kernelValue? major with
          | some value =>
            let rebuilt := mkAppN term.getAppFn (arguments.set! recursor.getMajorIdx value)
            let reduced ← whnfCore rebuilt
            if reduced == rebuilt then return term
            return ← guardedSteps reduced
          | none => return term
        | none => return term
    match ← deltaStep? term with
    | some unfolded => guardedSteps unfolded
    | none => return term

end

mutual

/--
The tactic calls `majorBlocker?` to trace the major premise of a stuck eliminator back to a splittable variable or Boolean condition.
-/
partial def majorBlocker? (major : Expr) : MetaM (Option Blocker) := do
  let major ← guardedWhnf major
  if let some condition ← stuckCondition? major then
    match ← majorBlocker? condition with
    | some (.freeVariable identifier) => return some (.freeVariable identifier)
    | _ => return some (.booleanTerm condition)
  match major with
  | .fvar identifier =>
    if ← isSplittable identifier then return some (.freeVariable identifier) else return none
  | _ =>
    if (← isConstructorApp? major).isSome then return none
    stuckBlocker? major

/--
The tactic calls `stuckBlocker?` to inspect a stuck projection, matcher, recursor, or projection function and return the first `Blocker` on its major premise.
-/
partial def stuckBlocker? (term : Expr) : MetaM (Option Blocker) := do
  match term with
  | .mdata _ inner => stuckBlocker? inner
  | .proj _ _ base => majorBlocker? base
  | .app .. =>
    let arguments := term.getAppArgs
    match term.getAppFn with
    | .const name _ =>
      if let some application ← matchMatcherApp? term then
        let mut allConstructors := true
        for discriminant in application.discrs do
          if let some blocker ← majorBlocker? discriminant then
            return some blocker
          if (← isConstructorApp? (← guardedWhnf discriminant)).isNone then
            allConstructors := false
        unless allConstructors do return none
        match ← deltaStep? term with
        | some unfolded =>
          let reduced ← guardedSteps unfolded
          if reduced == term then return none
          return ← stuckBlocker? reduced
        | none => return none
      match (← getEnv).find? name with
      | some (.recInfo recursor) =>
        match arguments[recursor.getMajorIdx]? with
        | some major =>
          match ← majorBlocker? major with
          | some (.freeVariable identifier) =>
            if ← isListVariable identifier then return some (.listOperand identifier)
            return some (.freeVariable identifier)
          | other => return other
        | none => return none
      | _ =>
        if let some projection ← getProjectionFnInfo? name then
          if !projection.fromClass then
            if let some major := arguments[projection.numParams]? then
              return ← majorBlocker? major
        if guardedFunctions.lookup name |>.isSome then return none
        match ← deltaStep? term with
        | some unfolded =>
          let reduced ← guardedSteps unfolded
          if reduced == term then return none
          stuckBlocker? reduced
        | none => return none
    | _ => return none
  | _ => return none

end

/--
The tactic calls `listBlocker?` to unwrap nested `guardedFunctions` calls and find the underlying `List` variable or major blocker.
-/
partial def listBlocker? (list : Expr) : MetaM (Option Blocker) := do
  let list ← guardedWhnf list
  if let .fvar identifier := list then
    if ← isSplittable identifier then return some (.listOperand identifier)
    return none
  match list.getAppFn with
  | .const name _ =>
    match guardedFunctions.lookup name with
    | some index =>
      match list.getAppArgs[index]? with
      | some inner => listBlocker? inner
      | none => return none
    | none => majorBlocker? list
  | _ => majorBlocker? list

/--
The tactic calls `collectBlockers` to walk `term` up to `depth` steps and gather every `Blocker` that prevents further reduction.
-/
partial def collectBlockers (term : Expr) (found : Array Blocker) (depth : Nat) : MetaM (Array Blocker) := do
  if depth == 0 then return found
  if term.hasLooseBVars || !term.hasFVar then return found
  let term ← guardedWhnf term
  if let some condition ← stuckCondition? term then
    match ← majorBlocker? condition with
    | some (.freeVariable identifier) => return found.push (.freeVariable identifier)
    | _ => return found.push (.booleanTerm condition)
  match ← isConstructorApp? term with
  | some constructor =>
    let mut found := found
    for argument in term.getAppArgs.extract constructor.numParams term.getAppArgs.size do
      found ← collectBlockers argument found (depth - 1)
    return found
  | none =>
    match ← stuckBlocker? term with
    | some blocker => return found.push blocker
    | none =>
      if let .const name _ := term.getAppFn then
        if let some index := guardedFunctions.lookup name then
          if let some list := term.getAppArgs[index]? then
            if let some blocker ← listBlocker? list then
              return found.push blocker
      if term.getAppFn.isConst then return found
      let mut found := found
      for argument in term.getAppArgs, reducible in ← reducibleArguments term do
        if reducible then
          found ← collectBlockers argument found (depth - 1)
      return found

/--
The tactic calls `sideBlockers` to collect blockers from either the left side (`left = true`) or the right side (`left = false`) of an equality goal.
-/
def sideBlockers (goal : MVarId) (left : Bool) : MetaM (Array Blocker) := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := target.eq? | return #[]
  collectBlockers (if left then lhs else rhs) #[] 64

/--
The tactic calls `blockers` to collect blockers from the right-hand (Lean) side first and the left-hand (Swift) side second.
-/
def blockers (goal : MVarId) : MetaM (Array Blocker) := do
  return (← sideBlockers goal false) ++ (← sideBlockers goal true)

/--
The tactic calls `guardedReduce` to normalize subexpressions across `term` with `guardedWhnf` while preserving `guardedFunctions` boundaries and descending under `Transpiler.filterMapped` lambdas.
-/
partial def guardedReduce (term : Expr) : MetaM Expr := do
  if !term.hasFVar then return term
  let term ← guardedWhnf term
  if let some condition ← stuckCondition? term then
    let arguments := term.getAppArgs
    let reducedCondition ← guardedReduce condition
    let decidable := mkApp2 (mkConst ``instDecidableEqBool) reducedCondition (mkConst ``Bool.true)
    return mkApp5 term.getAppFn arguments[0]! (← mkEq reducedCondition (mkConst ``Bool.true)) decidable
      arguments[3]! arguments[4]!
  if let some application ← matchMatcherApp? term then
    let discriminants ← application.discrs.mapM guardedReduce
    return mkAppN (.const application.matcherName application.matcherLevels.toList)
      (application.params ++ #[application.motive] ++ discriminants ++ application.alts ++ application.remaining)
  if let .const name _ := term.getAppFn then
    if let some (.recInfo recursor) := (← getEnv).find? name then
      let arguments := term.getAppArgs
      if let some major := arguments[recursor.getMajorIdx]? then
        return mkAppN term.getAppFn (arguments.set! recursor.getMajorIdx (← guardedReduce major))
  match term with
  | .app .. =>
    let function := term.getAppFn
    let underBinders := function.isConstOf ``Transpiler.filterMapped
    let mut arguments := #[]
    for argument in term.getAppArgs, reducible in ← reducibleArguments term do
      if reducible then
        if underBinders && argument.isLambda then
          arguments := arguments.push (← lambdaTelescope argument fun freeVariables body => do
            mkLambdaFVars freeVariables (← guardedReduce body))
        else
          arguments := arguments.push (← guardedReduce argument)
      else
        arguments := arguments.push argument
    return mkAppN function arguments
  | .lam .. => return term
  | .proj structureName index base => return .proj structureName index (← guardedReduce base)
  | .mdata _ inner => guardedReduce inner
  | other => return other

/--
The tactic calls `normalizeGoal` to replace both sides of an equality goal with their definitionally equal `guardedReduce` forms.
-/
def normalizeGoal (goal : MVarId) : MetaM MVarId := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := target.eq? | return goal
  goal.replaceTargetDefEq (← mkEq (← guardedReduce lhs) (← guardedReduce rhs))

/--
The tactic calls `simplifyLists` to apply the fixed `List`, `Option`, and `Transpiler.filterValues_map`/`filterMapped_boolean` `simp` set to `goal`.
-/
def simplifyLists (goal : MVarId) : TacticM (Option MVarId) := do
  let goals ← Tactic.run goal do
    evalTactic (← `(tactic| simp only [List.map_append, List.length_map, List.isEmpty_map, List.append_eq,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.head?_map, List.head?_cons,
      List.length_append, List.length_cons, List.length_nil,
      List.tail_cons, Option.map_some, Option.map_none, Transpiler.filterValues_map,
      Transpiler.filterMapped_boolean]))
  return goals.head?

/--
The tactic calls `splitBoolean` to generalize a Boolean expression `term` into a fresh `Bool` variable and split it into `true` and `false` subgoals.
-/
def splitBoolean (goal : MVarId) (term : Expr) : MetaM (List MVarId) := goal.withContext do
  let (variables, generalized) ← goal.generalize #[{ expr := term, xName? := `condition }]
  let subgoals ← generalized.cases variables[0]!
  return subgoals.toList.map (·.mvarId)

/--
The tactic calls `partitionBlockers` to separate discovered blockers into non-list inductive variables, list variables, and Boolean conditions.
-/
def partitionBlockers (found : Array Blocker) : List FVarId × List FVarId × List Expr :=
  let variables := found.toList.filterMap fun
    | .freeVariable identifier => some identifier
    | _ => none
  let operands := found.toList.filterMap fun
    | .listOperand identifier => some identifier
    | _ => none
  let terms := found.toList.filterMap fun
    | .booleanTerm term => some term
    | _ => none
  (variables, operands, terms)

/--
The tactic calls `proveByCases` to discharge `goal` within `fuel` case splits.

At each step, the tactic prioritizes Lean-side variable splits, tries `kernelReflexivity`, normalizes both sides, and tries Swift-side variable splits.
Then the tactic runs up to four rounds of `simplifyLists` and `normalizeGoal`, splits Boolean conditions, and falls back to list splits on the pre-simplification goal.
-/
partial def proveByCases (goal : MVarId) (fuel : Nat) : TacticM Unit := do
  let fail := fun (goal : MVarId) (message : String) =>
    throwError "swift_validation: {message}{indentD (MessageData.ofGoal goal)}"
  -- Split Lean-side inductive variables first so both sides expose their branch structure together.
  let (leanVariables, _, _) := partitionBlockers (← (sideBlockers goal false))
  if let identifier :: _ := leanVariables then
    if fuel == 0 then fail goal "the case split limit is reached"
    for subgoal in ← goal.cases identifier do
      proveByCases subgoal.mvarId (fuel - 1)
    return
  if ← (kernelReflexivity goal) then return
  if fuel == 0 then fail goal "the case split limit is reached"
  let normalized ← (normalizeGoal goal)
  if ← (kernelReflexivity normalized) then return
  let mut current := normalized
  let (variables, lists, _) := partitionBlockers (← (sideBlockers current true))
  if let identifier :: _ := variables then
    for subgoal in ← current.cases identifier do
      proveByCases subgoal.mvarId (fuel - 1)
    return
  let beforeSimplifying ← saveState
  for _ in [0:4] do
    let simplified ← (tryCatchRuntimeEx (simplifyLists current) fun _ => pure (some current))
    let some simplified := simplified | return
    if simplified == current then break
    current ← (normalizeGoal simplified)
    if ← (kernelReflexivity current) then return
  let (_, _, terms) := partitionBlockers (← (blockers current))
  if let term :: _ := terms then
    for subgoal in ← splitBoolean current term do
      proveByCases subgoal (fuel - 1)
    return
  -- If simplification did not solve the goal, restore state and split on a Swift-side list variable.
  beforeSimplifying.restore
  match lists with
  | identifier :: _ =>
    for subgoal in ← normalized.cases identifier do
      proveByCases subgoal.mvarId (fuel - 1)
  | [] => fail goal "cannot prove the goal"

/--
The tactic calls `introduceAll` to unfold the goal head with `whnf` and introduce every quantified type parameter, `Encode` instance, and function argument.
-/
def introduceAll (goal : MVarId) : MetaM MVarId := do
  let target ← whnf (← goal.getType)
  let goal ← goal.replaceTargetDefEq target
  let (_, goal) ← goal.intros
  return goal

/--
You run `swift_validation` to prove a `swiftValidation` equality goal between `Swift.denoteFunction` and the source Lean function automatically.

The tactic raises `maxHeartbeats` by 20x and runs `proveByCases` with a depth limit of 8 case splits.
-/
elab "swift_validation" : tactic => do
  let goal ← introduceAll (← getMainGoal)
  withTheReader Core.Context (fun context => { context with maxHeartbeats := context.maxHeartbeats * 20 }) do
    proveByCases goal 8
  replaceMainGoal []

end Transpiler
