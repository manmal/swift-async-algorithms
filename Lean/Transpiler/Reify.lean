import Lean
import Transpiler.Names
import Transpiler.Registry
import Transpiler.Term

open Lean Meta

namespace Transpiler

structure OwnType where
  leanName : Name
  swiftName : String
  arity : Nat
  isStructure : Bool
  deriving Inhabited

structure OwnFunction where
  leanName : Name
  swiftName : String
  typeArity : Nat
  explicitArity : Nat
  deriving Inhabited

structure Known where
  namespaceName : Name
  swiftName : String
  parameterNames : List String
  types : List OwnType := []
  functions : List OwnFunction := []

structure Scope where
  parameters : List (FVarId × String) := []
  locals : List (FVarId × String) := []
  taken : List String := []

def Scope.bind (scope : Scope) (freeVariable : FVarId) (raw : Name) : String × Scope :=
  let name := freshName scope.taken raw.eraseMacroScopes.toString
  (name, { scope with locals := (freeVariable, name) :: scope.locals, taken := name :: scope.taken })

def requireIdentifier (name : String) (role : String) : MetaM Unit := do
  unless isSwiftIdentifier name do
    throwError "the {role} name `{name}` is not a valid Swift identifier"

def lastComponent (name : Name) : String :=
  match name with
  | .str _ last => last
  | _ => name.toString

def isTypeUniverse (type : Expr) : MetaM Bool := do
  return (← whnf type) matches .sort (.succ .zero)

partial def reifyType (known : Known) (scope : Scope) (type : Expr) : MetaM TypeTerm := do
  let type := (← instantiateMVars type).cleanupAnnotations
  let arguments := type.getAppArgs
  match type.getAppFn with
  | .fvar freeVariable =>
    match scope.parameters.lookup freeVariable, arguments.isEmpty with
    | some name, true => return .parameter name
    | _, _ => throwError "unsupported type `{type}`: only type parameters of the component can occur as variables"
  | .const name _ =>
    match name, arguments with
    | ``Bool, #[] => return .boolean
    | ``Nat, #[] => return .natural
    | ``String, #[] => return .string
    | ``Unit, #[] => return .unit
    | ``PUnit, #[] => return .unit
    | ``Empty, #[] => return .empty
    | ``Option, #[wrapped] => return .option (← reifyType known scope wrapped)
    | ``Prod, #[first, second] => return .pair (← reifyType known scope first) (← reifyType known scope second)
    | ``List, #[element] => return .list (← reifyType known scope element)
    | ``Except, #[failure, success] =>
      return .except (← reifyType known scope failure) (← reifyType known scope success)
    | _, _ =>
      if let some own := known.types.find? (·.leanName == name) then
        unless arguments.size == own.arity do
          throwError "unsupported type `{type}`: the type is not fully applied"
        return .component own.swiftName (← arguments.toList.mapM (reifyType known scope))
      if let some (component, entry) := findForeignType? (← getEnv) name then
        unless arguments.size == entry.arity do
          throwError "unsupported type `{type}`: the type is not fully applied"
        let reified ← arguments.toList.mapM (reifyType known scope)
        return .foreign component.swiftName entry.swiftName
          (reified ++ List.replicate (component.arity - entry.arity) .empty)
      throwError "unsupported type `{type}`"
  | _ => throwError "unsupported type `{type}`"

def swiftCaseName (constructor : Name) : String :=
  match constructor with
  | ``Option.some => "some"
  | ``Option.none => "none"
  | ``Except.ok => "success"
  | ``Except.error => "failure"
  | _ => lastComponent constructor

def isEnumerationConstructor (known : Known) (environment : Environment) (constructor : ConstructorVal) : Bool :=
  constructor.induct == ``Option || constructor.induct == ``Except ||
    (known.types.any fun own => own.leanName == constructor.induct && !own.isStructure) ||
    ((findForeignType? environment constructor.induct).isSome && !isStructure environment constructor.induct)

partial def reifyPattern (known : Known) (names : List (FVarId × String)) (pattern : Expr) : MetaM PatternTerm := do
  let pattern := pattern.cleanupAnnotations
  let arguments := pattern.getAppArgs
  match pattern.getAppFn with
  | .fvar freeVariable =>
    match names.lookup freeVariable with
    | some name => return .binding name
    | none => return .wildcard
  | .const name _ =>
    match name with
    | ``Bool.true => return .boolean true
    | ``Bool.false => return .boolean false
    | ``Unit.unit | ``PUnit.unit => return .wildcard
    | ``Prod.mk =>
      return .pair (← reifyPattern known names arguments[2]!) (← reifyPattern known names arguments[3]!)
    | ``List.nil => return .nil
    | ``List.cons =>
      return .cons (← reifyPattern known names arguments[1]!) (← reifyPattern known names arguments[2]!)
    | _ =>
      match (← getEnv).find? name with
      | some (.ctorInfo constructor) =>
        unless isEnumerationConstructor known (← getEnv) constructor do
          throwError "unsupported pattern `{pattern}`: bind a variable and use field access instead of a structure pattern"
        let payload ← (arguments.extract constructor.numParams arguments.size).toList.mapM
          (reifyPattern known names)
        return .enumCase (swiftCaseName name) payload
      | _ => throwError "unsupported pattern `{pattern}`: only constructor patterns, variables, and _ are supported"
  | _ => throwError "unsupported pattern `{pattern}`: only constructor patterns, variables, and _ are supported"

def lambdaBinderNames (term : Expr) (count : Nat) : List (Option Name) :=
  match count, term.consumeMData with
  | 0, _ => []
  | count + 1, .lam name _ body _ => some name :: lambdaBinderNames body count
  | count + 1, _ => none :: lambdaBinderNames term count

def typeArgumentsMatch (scope : Scope) (arguments : Array Expr) : Bool :=
  arguments.toList.zip (scope.parameters.reverse.take arguments.size) |>.all fun (argument, (freeVariable, _)) =>
    argument.cleanupAnnotations == .fvar freeVariable

mutual

partial def reifyTerm (known : Known) (scope : Scope) (term : Expr) : MetaM Term := do
  let term := (← instantiateMVars term).cleanupAnnotations.headBeta
  match term with
  | .fvar freeVariable =>
    match scope.locals.lookup freeVariable with
    | some name => return .reference name
    | none => throwError "unsupported term `{term}`: the variable is not a local variable of the function"
  | .lit (.strVal value) => return .string value
  | .lit (.natVal value) => return .natural value
  | .letE name type value body _ =>
    let typeTerm ← reifyType known scope type
    let valueTerm ← reifyTerm known scope value
    withLocalDeclD name type fun freeVariable => do
      let (swiftName, inner) := scope.bind freeVariable.fvarId! name
      return .letTerm swiftName typeTerm valueTerm (← reifyTerm known inner (body.instantiate1 freeVariable))
  | .proj structureName index base =>
    if structureName == ``Prod then
      if index == 0 then return .first (← reifyTerm known scope base)
      else return .second (← reifyTerm known scope base)
    let fields := getStructureFields (← getEnv) structureName
    match fields[index]? with
    | some field => return .field (← reifyTerm known scope base) (lastComponent field)
    | none => throwError "unsupported projection `{term}`"
  | .lam .. => throwError "unsupported term `{term}`: a function value can occur only as the argument of List.filter"
  | _ =>
    if let some application ← matchMatcherApp? term then
      return ← reifyMatch known scope application
    let arguments := term.getAppArgs
    match term.getAppFn with
    | .const name _ => reifyApplication known scope term name arguments
    | _ => throwError "unsupported term `{term}`"

partial def reifyApplication (known : Known) (scope : Scope) (term : Expr) (name : Name) (arguments : Array Expr) :
    MetaM Term := do
  let reify := reifyTerm known scope
  match name, arguments with
  | ``Bool.true, #[] => return .boolean true
  | ``Bool.false, #[] => return .boolean false
  | ``id, #[_, value] => reify value
  | ``Coverage.hit, #[_, _, continuation] => reify (mkApp continuation (mkConst ``Unit.unit))
  | ``Unit.unit, #[] => return .unit
  | ``PUnit.unit, #[] => return .unit
  | ``OfNat.ofNat, #[type, literal, _] =>
    unless (← isDefEq type (mkConst ``Nat)) do
      throwError "unsupported numeral `{term}`: numerals are supported only for Nat"
    match literal.cleanupAnnotations with
    | .lit (.natVal value) => return .natural value
    | _ => throwError "unsupported numeral `{term}`"
  | ``ite, #[_, condition, _, thenBranch, elseBranch] =>
    match condition.cleanupAnnotations.eq? with
    | some (_, boolean, .const ``Bool.true _) =>
      return .ifThenElse (← reify boolean) (← reify thenBranch) (← reify elseBranch)
    | _ => throwError "unsupported condition in `{term}`: the condition of if must be a Bool value"
  | ``cond, #[_, condition, thenBranch, elseBranch] =>
    return .ifThenElse (← reify condition) (← reify thenBranch) (← reify elseBranch)
  | ``Bool.not, #[operand] => return .not (← reify operand)
  | ``Bool.and, #[lhs, rhs] => return .binary .and (← reify lhs) (← reify rhs)
  | ``Bool.or, #[lhs, rhs] => return .binary .or (← reify lhs) (← reify rhs)
  | ``BEq.beq, #[type, _, lhs, rhs] =>
    let type := type.cleanupAnnotations
    unless type.isConstOf ``Nat || type.isConstOf ``Bool || type.isConstOf ``String do
      throwError "unsupported equality `{term}`: == is supported only on Nat, Bool, and String"
    return .binary .equal (← reify lhs) (← reify rhs)
  | ``HAdd.hAdd, #[type, _, _, _, lhs, rhs] =>
    unless type.cleanupAnnotations.isConstOf ``Nat do
      throwError "unsupported addition `{term}`: + is supported only on Nat"
    return .binary .add (← reify lhs) (← reify rhs)
  | ``HAppend.hAppend, #[type, _, _, _, lhs, rhs] =>
    unless type.cleanupAnnotations.isAppOf ``List do
      throwError "unsupported append `{term}`: ++ is supported only on List"
    return .binary .append (← reify lhs) (← reify rhs)
  | ``List.filter, #[elementType, predicate, list] =>
    let listTerm ← reify list
    withLocalDeclD `element elementType fun freeVariable => do
      let binderName := match predicate.cleanupAnnotations with
        | .lam binderName .. => binderName
        | _ => `element
      let (swiftName, inner) := scope.bind freeVariable.fvarId! binderName
      let condition ← reifyTerm known inner (mkApp predicate freeVariable).headBeta
      return .filter swiftName condition listTerm
  | ``List.isEmpty, #[_, list] => return .isEmpty (← reify list)
  | ``List.length, #[_, list] => return .length (← reify list)
  | ``Prod.fst, #[_, _, pair] => return .first (← reify pair)
  | ``Prod.snd, #[_, _, pair] => return .second (← reify pair)
  | ``Prod.mk, #[_, _, first, second] => return .pair (← reify first) (← reify second)
  | ``List.nil, #[_] => return .nil
  | ``List.cons, #[_, head, tail] => return .cons (← reify head) (← reify tail)
  | _, _ =>
    let environment ← getEnv
    if let some (.ctorInfo constructor) := environment.find? name then
      unless arguments.size == constructor.numParams + constructor.numFields do
        throwError "unsupported term `{term}`: the constructor is not fully applied"
      let fields := arguments.extract constructor.numParams arguments.size
      if isEnumerationConstructor known environment constructor then
        return .enumCase (swiftCaseName name) (← fields.toList.mapM reify)
      if isStructure environment constructor.induct &&
          ((known.types.any (·.leanName == constructor.induct)) ||
            (findForeignType? environment constructor.induct).isSome) then
        let fieldNames := (getStructureFields environment constructor.induct).toList.map lastComponent
        let type ← reifyType known scope (← inferType term)
        return .structure type (fieldNames.zip (← fields.toList.mapM reify))
      throwError "unsupported constructor `{term}`"
    if let some projection ← getProjectionFnInfo? name then
      if !projection.fromClass && arguments.size == projection.numParams + 1 then
        let structureName := (← getConstInfoCtor projection.ctorName).induct
        let fields := getStructureFields environment structureName
        if (known.types.any (·.leanName == structureName)) || (findForeignType? environment structureName).isSome then
          return .field (← reify arguments[projection.numParams]!) (lastComponent fields[projection.i]!)
    if let some own := known.functions.find? (·.leanName == name) then
      unless arguments.size == own.typeArity + own.explicitArity do
        throwError "unsupported call `{term}`: the function {own.swiftName} is not fully applied"
      unless typeArgumentsMatch scope (arguments.extract 0 own.typeArity) do
        throwError "unsupported call `{term}`: a call of {own.swiftName} must use the type parameters of the component"
      return .call (.own own.swiftName)
        (← (arguments.extract own.typeArity arguments.size).toList.mapM reify)
    if let some (component, entry) := findForeignFunction? environment name then
      unless arguments.size == entry.typeArity + entry.explicitArity do
        throwError "unsupported call `{term}`: the function {entry.swiftName} is not fully applied"
      let typeArguments := (← (arguments.extract 0 entry.typeArity).toList.mapM (reifyType known scope)) ++
        List.replicate (component.arity - entry.typeArity) .empty
      return .call (.foreign component.swiftName typeArguments entry.swiftName)
        (← (arguments.extract entry.typeArity arguments.size).toList.mapM reify)
    throwError "unsupported term `{term}`"

partial def reifyMatch (known : Known) (scope : Scope) (application : MatcherApp) : MetaM Term := do
  unless application.remaining.isEmpty do
    throwError "unsupported match: the match gives a function"
  let discriminants ← application.discrs.toList.mapM (reifyTerm known scope)
  let motiveType ← inferType application.motive
  withLocalDeclD `motive motiveType fun motive => do
    let matcher := mkAppN (.const application.matcherName application.matcherLevels.toList)
      (application.params ++ #[motive] ++ application.discrs)
    let matcherType ← inferType matcher
    forallBoundedTelescope matcherType (some application.alts.size) fun alternativeVariables _ => do
      let mut alternatives := #[]
      for alternative in application.alts, freeVariable in alternativeVariables,
          numberOfParameters in application.altNumParams do
        let alternativeType ← inferType freeVariable
        let next ← forallBoundedTelescope alternativeType (some numberOfParameters)
          fun patternVariables conclusion => do
            let body := (mkAppN alternative patternVariables).headBeta
            let patternExpressions := conclusion.getAppArgs
            let binderNames := lambdaBinderNames alternative patternVariables.size
            let mut inner := scope
            let mut names := []
            for patternVariable in patternVariables, binderName in binderNames do
              let declaration ← patternVariable.fvarId!.getDecl
              if ← isProp declaration.type then
                throwError "unsupported match: a match with an equation hypothesis is not supported"
              let occursInPattern := patternExpressions.any (·.containsFVar patternVariable.fvarId!)
              if occursInPattern && body.containsFVar patternVariable.fvarId! then
                let (name, bound) := inner.bind patternVariable.fvarId! (binderName.getD declaration.userName)
                inner := bound
                names := (patternVariable.fvarId!, name) :: names
            let patterns ← patternExpressions.toList.mapM (reifyPattern known names)
            return Alternative.mk patterns (← reifyTerm known inner body)
        alternatives := alternatives.push next
      return .matchTerm discriminants alternatives.toList

end

def typeParameterCount (type : Expr) (explicit : Bool) : MetaM Nat :=
  forallTelescope type fun freeVariables _ => do
    let mut count := 0
    for freeVariable in freeVariables do
      let declaration ← freeVariable.fvarId!.getDecl
      let expected := if explicit then BinderInfo.default else BinderInfo.implicit
      if declaration.binderInfo == expected && (← isTypeUniverse declaration.type) then
        count := count + 1
      else
        break
    return count

def parameterScope (known : Known) (typeVariables : Array Expr) : Scope :=
  let parameters := (typeVariables.toList.zip known.parameterNames).map fun (freeVariable, name) =>
    (freeVariable.fvarId!, name)
  { parameters := parameters.reverse, taken := known.parameterNames ++ known.functions.map (·.swiftName) ++
      ["Array", "Int", "Bool", "String", "Void", "Never", "Result"] }

def reifyStructure (known : Known) (name : Name) : MetaM (DeclarationTerm × OwnType) := do
  let environment ← getEnv
  let some information := getStructureInfo? environment name
    | throwError "{name} is not a structure"
  let swiftName := lastComponent name
  requireIdentifier swiftName "type"
  let inductiveType ← getConstInfoInduct name
  let constructor ← getConstInfoCtor inductiveType.ctors.head!
  let arity ← typeParameterCount inductiveType.type true
  unless arity == inductiveType.numParams do
    throwError "unsupported structure {name}: every parameter must be an explicit type parameter"
  let fields ← forallTelescope constructor.type fun freeVariables _ => do
    let typeVariables := freeVariables.extract 0 arity
    let scope := parameterScope known typeVariables
    let mut fields := #[]
    for fieldName in information.fieldNames, freeVariable in freeVariables.extract arity freeVariables.size do
      let swiftFieldName := lastComponent fieldName
      requireIdentifier swiftFieldName "field"
      let type ← reifyType known scope (← inferType freeVariable)
      let defaultValue ← match getDefaultFnForField? environment name fieldName with
        | some defaultName =>
          let value := (mkAppN (← getConstInfo defaultName).value! typeVariables).headBeta
          pure (some (← reifyTerm known scope value))
        | none => pure none
      fields := fields.push { name := swiftFieldName, type, defaultValue : FieldTerm }
    return fields.toList
  return (.structure swiftName fields, { leanName := name, swiftName, arity, isStructure := true })

def reifyInductive (known : Known) (name : Name) : MetaM (DeclarationTerm × OwnType) := do
  let inductiveType ← getConstInfoInduct name
  let swiftName := lastComponent name
  requireIdentifier swiftName "type"
  if inductiveType.numIndices != 0 then
    throwError "unsupported inductive type {name}: indices are not supported"
  if inductiveType.isRec then
    throwError "unsupported inductive type {name}: recursive types are not supported"
  let arity ← typeParameterCount inductiveType.type true
  unless arity == inductiveType.numParams do
    throwError "unsupported inductive type {name}: every parameter must be an explicit type parameter"
  let cases ← inductiveType.ctors.mapM fun constructorName => do
    let constructor ← getConstInfoCtor constructorName
    let caseName := lastComponent constructorName
    requireIdentifier caseName "case"
    forallTelescope constructor.type fun freeVariables _ => do
      let scope := parameterScope known (freeVariables.extract 0 arity)
      let mut payload := #[]
      for freeVariable in freeVariables.extract arity freeVariables.size do
        unless (← freeVariable.fvarId!.getDecl).binderInfo == .default do
          throwError "unsupported constructor {constructorName}: every argument must be explicit"
        payload := payload.push (← reifyType known scope (← inferType freeVariable))
      return { name := caseName, payload := payload.toList : CaseTerm }
  return (.enumeration swiftName cases, { leanName := name, swiftName, arity, isStructure := false })

def reifyFunction (known : Known) (name : Name) : MetaM (FunctionTerm × OwnFunction) := do
  let information ← getConstInfoDefn name
  let swiftName := lastComponent name
  requireIdentifier swiftName "function"
  if information.value.find? (fun part => part.isConst && (part.constName!.isStr && part.constName!.getString! == "brecOn" || part.constName! == ``WellFounded.fix)) |>.isSome then
    throwError "unsupported function {name}: recursive functions are not supported"
  let typeArity ← typeParameterCount information.type false
  forallTelescope information.type fun freeVariables resultType => do
    let typeVariables := freeVariables.extract 0 typeArity
    let mut scope := parameterScope known typeVariables
    let mut parameters := #[]
    for freeVariable in freeVariables.extract typeArity freeVariables.size do
      let declaration ← freeVariable.fvarId!.getDecl
      unless declaration.binderInfo == .default do
        throwError "unsupported function {name}: every argument after the type parameters must be explicit"
      let type ← reifyType known scope declaration.type
      let (parameterName, bound) := scope.bind freeVariable.fvarId! declaration.userName
      scope := bound
      parameters := parameters.push (parameterName, type)
    let result ← reifyType known scope resultType
    let body ← reifyTerm known scope (mkAppN information.value freeVariables).headBeta
    return ({ name := swiftName, parameters := parameters.toList, result, body },
      { leanName := name, swiftName, typeArity, explicitArity := parameters.size })

end Transpiler
