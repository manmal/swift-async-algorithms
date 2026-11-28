import Coverage
import Swift.Shorthand
import Transpiler.Term

open Swift

namespace Transpiler

structure Context where
  swiftName : String
  parameters : List String
  deriving Inhabited

instrumented
mutual

def TypeTerm.toSwift (context : Context) : TypeTerm → Except String Ty
  | .boolean => .ok "Bool"
  | .natural => .ok "Int"
  | .string => .ok "String"
  | .unit => .ok "Void"
  | .empty => .ok "Never"
  | .option wrapped => (wrapped.toSwift context).map .optional
  | .pair firstType secondType =>
    (firstType.toSwift context).bind fun swiftFirst =>
      (secondType.toSwift context).map fun swiftSecond => .tuple [swiftFirst, swiftSecond]
  | .list element => (element.toSwift context).map .array
  | .except failure success =>
    match failure with
    | .parameter _ | .empty =>
      (success.toSwift context).bind fun swiftSuccess =>
        (failure.toSwift context).map fun swiftFailure => .named "Result" [swiftSuccess, swiftFailure]
    | _ => .error "Except needs a type parameter or Empty as the error type, because Swift Result needs an Error type"
  | .parameter name => .ok (.named name [])
  | .component name arguments =>
    if arguments.length == context.parameters.length && arguments == context.parameters.map .parameter then
      .ok (.named name [])
    else
      (TypeTerm.toSwiftAll context arguments).map fun swiftArguments =>
        .member (.named context.swiftName
          (swiftArguments ++ List.replicate (context.parameters.length - arguments.length) (.named "Never" []))) name
  | .foreign owner name arguments =>
    (TypeTerm.toSwiftAll context arguments).map fun swiftArguments => .member (.named owner swiftArguments) name

def TypeTerm.toSwiftAll (context : Context) : List TypeTerm → Except String (List Ty)
  | [] => .ok []
  | type :: rest =>
    (type.toSwift context).bind fun swiftType =>
      (TypeTerm.toSwiftAll context rest).map (swiftType :: ·)

end

instrumented
mutual

def TypeTerm.failureParameters : TypeTerm → List String
  | .option wrapped => wrapped.failureParameters
  | .pair firstType secondType => firstType.failureParameters ++ secondType.failureParameters
  | .list element => element.failureParameters
  | .except failure success =>
    match failure with
    | .parameter name => name :: success.failureParameters
    | _ => failure.failureParameters ++ success.failureParameters
  | .component _ arguments => TypeTerm.failureParametersAll arguments
  | .foreign _ _ arguments => TypeTerm.failureParametersAll arguments
  | _ => []

def TypeTerm.failureParametersAll : List TypeTerm → List String
  | [] => []
  | type :: rest => type.failureParameters ++ TypeTerm.failureParametersAll rest

end

instrumented
def BinaryOperator.symbol : BinaryOperator → String
  | .and => "&&"
  | .or => "||"
  | .equal => "=="
  | .add => "+"
  | .append => "+"

instrumented
def Term.isListLiteral : Term → Bool
  | .nil => true
  | .cons _ tail => tail.isListLiteral
  | _ => false

instrumented
def Term.needsParentheses : Term → Bool
  | .not _ | .binary _ _ _ => true
  | .cons _ tail => !tail.isListLiteral
  | _ => false

def Term.wrap (term : Term) (expression : Expr) : Expr :=
  if term.needsParentheses then .parenthesized expression else expression

instrumented
mutual

def Term.containsFilter : Term → Bool
  | .filter _ _ _ => true
  | .enumCase _ payload => Term.containsFilterAll payload
  | .pair firstTerm secondTerm => firstTerm.containsFilter || secondTerm.containsFilter
  | .cons head tail => head.containsFilter || tail.containsFilter
  | .structure _ fields => Term.containsFilterFields fields
  | .field base _ => base.containsFilter
  | .first pairTerm => pairTerm.containsFilter
  | .second pairTerm => pairTerm.containsFilter
  | .not operand => operand.containsFilter
  | .binary _ lhs rhs => lhs.containsFilter || rhs.containsFilter
  | .isEmpty list => list.containsFilter
  | .length list => list.containsFilter
  | .call _ arguments => Term.containsFilterAll arguments
  | _ => false

def Term.containsFilterAll : List Term → Bool
  | [] => false
  | term :: rest => term.containsFilter || Term.containsFilterAll rest

def Term.containsFilterFields : List (String × Term) → Bool
  | [] => false
  | (_, term) :: rest => term.containsFilter || Term.containsFilterFields rest

end

def Term.statementSafe (term : Term) (expression : Expr) : Expr :=
  if term.containsFilter then .parenthesized expression else expression

def tailPositionError (construct : String) : Except String Expr :=
  .error s!"{construct} occurs outside of a tail position; only a function body, a match arm, an if branch, or a let body can contain it"

instrumented
mutual

def Term.toExpr (context : Context) : Term → Except String Expr
  | .reference name => .ok (.identifier name)
  | .boolean value => .ok (.literal (.boolean value))
  | .natural value => .ok (.literal (.integer value))
  | .string value => .ok (.literal (.string value))
  | .unit => .ok (.tuple [])
  | .enumCase name payload =>
    match payload with
    | [] => .ok (.implicitMember name)
    | _ =>
      (Term.toExprAll context payload).map fun arguments => Swift.call (.implicitMember name) (arguments.map (.mk none))
  | .pair firstTerm secondTerm =>
    (firstTerm.toExpr context).bind fun swiftFirst =>
      (secondTerm.toExpr context).map fun swiftSecond => .tuple [swiftFirst, swiftSecond]
  | .nil => .ok (.array [])
  | .cons head tail =>
    (head.toExpr context).bind fun swiftHead =>
      (tail.toExpr context).map fun swiftTail =>
        match swiftTail with
        | .array elements => .array (swiftHead :: elements)
        | .binaryOperator (.array elements) "+" rest => .binaryOperator (.array (swiftHead :: elements)) "+" rest
        | _ => .binaryOperator (.array [swiftHead]) "+" (tail.wrap swiftTail)
  | .structure type fields =>
    (type.toSwift context).bind fun swiftType =>
      (Term.toArgumentsLabeled context fields).map fun arguments => Swift.call (.typeReference swiftType) arguments
  | .field base name => (base.toExpr context).map fun swiftBase => .member (base.wrap swiftBase) name
  | .first pairTerm => (pairTerm.toExpr context).map fun swiftPair => .member (pairTerm.wrap swiftPair) "0"
  | .second pairTerm => (pairTerm.toExpr context).map fun swiftPair => .member (pairTerm.wrap swiftPair) "1"
  | .not operand => (operand.toExpr context).map fun swiftOperand => .prefixOperator "!" (operand.wrap swiftOperand)
  | .binary operator lhs rhs =>
    (lhs.toExpr context).bind fun swiftLhs =>
      (rhs.toExpr context).map fun swiftRhs =>
        .binaryOperator (lhs.wrap swiftLhs) operator.symbol (rhs.wrap swiftRhs)
  | .filter name condition list =>
    (condition.toExpr context).bind fun swiftCondition =>
      (list.toExpr context).map fun swiftList =>
        callWithTrailingClosure (.member (list.wrap swiftList) "filter") []
          (.mk (.parameters [name]) (.inline (.expression swiftCondition)))
  | .isEmpty list => (list.toExpr context).map fun swiftList => .member (list.wrap swiftList) "isEmpty"
  | .length list => (list.toExpr context).map fun swiftList => .member (list.wrap swiftList) "count"
  | .call callee arguments =>
    (Term.toExprAll context arguments).bind fun swiftArguments =>
      match callee with
      | .own name => .ok (Swift.call (.identifier name) (swiftArguments.map (.mk none)))
      | .foreign owner typeArguments name =>
        (TypeTerm.toSwiftAll context typeArguments).map fun swiftTypeArguments =>
          Swift.call (.member (.typeReference (.named owner swiftTypeArguments)) name) (swiftArguments.map (.mk none))
  | .matchTerm _ _ => tailPositionError "a match"
  | .ifThenElse _ _ _ => tailPositionError "an if"
  | .letTerm _ _ _ _ => tailPositionError "a let"

def Term.toExprAll (context : Context) : List Term → Except String (List Expr)
  | [] => .ok []
  | term :: rest =>
    (term.toExpr context).bind fun expression =>
      (Term.toExprAll context rest).map (expression :: ·)

def Term.toArgumentsLabeled (context : Context) : List (String × Term) → Except String (List Argument)
  | [] => .ok []
  | (name, term) :: rest =>
    (term.toExpr context).bind fun expression =>
      (Term.toArgumentsLabeled context rest).map (Swift.labeled name expression :: ·)

end

instrumented
mutual

def PatternTerm.toSwift : PatternTerm → Except String Pattern
  | .binding name => .ok (.valueBinding name)
  | .wildcard => .ok .wildcard
  | .enumCase name payload => (PatternTerm.toSwiftAll payload).map (.enumCase name)
  | .pair firstPattern secondPattern =>
    firstPattern.toSwift.bind fun swiftFirst =>
      secondPattern.toSwift.map fun swiftSecond => .tuple [swiftFirst, swiftSecond]
  | .boolean value => .ok (.literal (.boolean value))
  | .nil | .cons _ _ =>
    .error "a list pattern occurs inside of another pattern or in a match with more than one discriminant"

def PatternTerm.toSwiftAll : List PatternTerm → Except String (List Pattern)
  | [] => .ok []
  | pattern :: rest =>
    pattern.toSwift.bind fun swiftPattern => (PatternTerm.toSwiftAll rest).map (swiftPattern :: ·)

end

instrumented
def PatternTerm.isListPattern : PatternTerm → Bool
  | .nil | .cons _ _ => true
  | _ => false

instrumented
def Alternative.hasListPattern : Alternative → Bool
  | .mk patterns _ => patterns.any PatternTerm.isListPattern

instrumented
def PatternTerm.matchesNonEmpty : PatternTerm → Bool
  | .cons _ _ | .binding _ | .wildcard => true
  | _ => false

instrumented
def PatternTerm.matchesEmpty : PatternTerm → Bool
  | .nil | .binding _ | .wildcard => true
  | _ => false

instrumented
def switchPattern : List PatternTerm → Except String Pattern
  | [pattern] => pattern.toSwift
  | patterns => (PatternTerm.toSwiftAll patterns).map .tuple

instrumented
def switchSubject : List Expr → Expr
  | [subject] => subject
  | subjects => .tuple subjects

instrumented
def listBranch (base : Expr) (pattern : PatternTerm) (body : List Stmt) : Except String (String × List Stmt) :=
  match pattern with
  | .cons head tail =>
    match head, tail with
    | .binding headName, .binding tailName =>
      .ok (headName, .binding .letKeyword tailName none (call "Array" [call (.member base "dropFirst")]) :: body)
    | .binding headName, .wildcard => .ok (headName, body)
    | .wildcard, .binding tailName =>
      .ok ("_", .binding .letKeyword tailName none (call "Array" [call (.member base "dropFirst")]) :: body)
    | .wildcard, .wildcard => .ok ("_", body)
    | _, _ => .error "a list pattern needs a variable or _ as the head and as the tail"
  | .binding name => .ok ("_", .binding .letKeyword name none base :: body)
  | _ => .ok ("_", body)

instrumented
def singlePattern : List PatternTerm → Except String PatternTerm
  | [pattern] => .ok pattern
  | _ => .error "a match on a list must have exactly one discriminant"

instrumented
def singleArms : List (List PatternTerm × List Stmt) → Except String (List (PatternTerm × List Stmt))
  | [] => .ok []
  | (patterns, statements) :: rest =>
    (singlePattern patterns).bind fun pattern => (singleArms rest).map ((pattern, statements) :: ·)

def Term.statementSafeAll (terms : List Term) (expression : Expr) : Expr :=
  if Term.containsFilterAll terms then .parenthesized expression else expression

instrumented
def firstWith (selects : PatternTerm → Bool) :
    List (PatternTerm × List Stmt) → Option (PatternTerm × List Stmt)
  | [] => none
  | (pattern, body) :: rest => if selects pattern then some (pattern, body) else firstWith selects rest

instrumented
def listMatch (base : Expr) (first : Expr) (arms : List (PatternTerm × List Stmt)) : Except String (List Stmt) :=
  match firstWith PatternTerm.matchesNonEmpty arms, firstWith PatternTerm.matchesEmpty arms with
  | some (nonEmptyPattern, nonEmptyStatements), some (_, emptyStatements) =>
    (listBranch base nonEmptyPattern nonEmptyStatements).map fun (headName, branch) =>
      [.ifStatement (.optionalBinding headName first) branch emptyStatements]
  | _, _ => .error "a match on a list does not cover the empty and the non-empty list"

def toCase (arm : List PatternTerm × List Stmt) : Except String SwitchCase :=
  (switchPattern arm.1).map fun pattern => .mk [pattern] (.lines arm.2)

instrumented
mutual

def Term.toStatements (context : Context) : Term → Except String (List Stmt)
  | .matchTerm discriminants alternatives =>
    (Term.toArms context alternatives).bind fun arms =>
      if alternatives.any Alternative.hasListPattern then
        match discriminants with
        | [discriminant] =>
          (discriminant.toExpr context).bind fun subject =>
            (singleArms arms).bind fun singleArms =>
              listMatch (discriminant.wrap subject)
                (discriminant.statementSafe (.member (discriminant.wrap subject) "first")) singleArms
        | _ => .error "a match on a list must have exactly one discriminant"
      else
        (Term.toExprAll context discriminants).bind fun subjects =>
          (arms.mapM toCase).map fun cases =>
            [.switchStatement (Term.statementSafeAll discriminants (switchSubject subjects)) cases]
  | .ifThenElse condition thenBranch elseBranch =>
    (condition.toExpr context).bind fun swiftCondition =>
      (thenBranch.toStatements context).bind fun thenStatements =>
        (elseBranch.toStatements context).map fun elseStatements =>
          [.ifStatement (.expression (condition.statementSafe swiftCondition)) thenStatements elseStatements]
  | .letTerm name type value body =>
    (type.toSwift context).bind fun swiftType =>
      (value.toExpr context).bind fun swiftValue =>
        (body.toStatements context).map fun statements =>
          .binding .letKeyword name (some swiftType) swiftValue :: statements
  | term => (term.toExpr context).map fun expression => [.returnStatement expression]

def Term.toArms (context : Context) : List Alternative → Except String (List (List PatternTerm × List Stmt))
  | [] => .ok []
  | .mk patterns body :: rest =>
    (body.toStatements context).bind fun statements =>
      (Term.toArms context rest).map ((patterns, statements) :: ·)

end

def FieldTerm.toSwift (context : Context) (field : FieldTerm) : Except String Decl :=
  (field.type.toSwift context).bind fun swiftType =>
    match field.defaultValue with
    | none => .ok (.storedProperty { keyword := .varKeyword, name := field.name, type := some swiftType })
    | some value =>
      (value.toExpr context).map fun initializer =>
        .storedProperty { keyword := .varKeyword, name := field.name, type := some swiftType, initializer }

def CaseTerm.toSwift (context : Context) (enumCase : CaseTerm) : Except String Decl :=
  (TypeTerm.toSwiftAll context enumCase.payload).map (.enumCase enumCase.name)

def FunctionTerm.toSwift (context : Context) (function : FunctionTerm) : Except String Decl :=
  (function.parameters.mapM fun ((name, type) : String × TypeTerm) =>
    (type.toSwift context).map fun swiftType => ({ label := some "_", name, type := swiftType } : Parameter)).bind
    fun parameters =>
      (function.result.toSwift context).bind fun result =>
        (function.body.toStatements context).map fun statements =>
          .function { modifiers := ["static"], name := .function function.name, parameters, result := some result }
            (.lines statements)

instrumented
def DeclarationTerm.toSwift (context : Context) : DeclarationTerm → Except String Decl
  | .structure name fields =>
    (fields.mapM (FieldTerm.toSwift context)).map (.type { keyword := .structKeyword, name })
  | .enumeration name cases =>
    (cases.mapM (CaseTerm.toSwift context)).map (.type { keyword := .enumKeyword, name })
  | .function functionTerm => functionTerm.toSwift context

instrumented
def DeclarationTerm.types : DeclarationTerm → List TypeTerm
  | .structure _ fields => fields.map (·.type)
  | .enumeration _ cases => cases.flatMap (·.payload)
  | .function functionTerm => functionTerm.result :: functionTerm.parameters.map (·.2)

def ComponentTerm.context (component : ComponentTerm) : Context :=
  { swiftName := component.swiftName, parameters := component.parameters }

instrumented
def ComponentTerm.genericParameters (component : ComponentTerm) : List GenericParameter :=
  let failures := TypeTerm.failureParametersAll (component.declarations.flatMap DeclarationTerm.types)
  component.parameters.map fun name =>
    if failures.contains name then { name, constraint := some "Error" } else { name }

instrumented
mutual

def TypeTerm.parameterNames : TypeTerm → List String
  | .option wrapped => wrapped.parameterNames
  | .pair firstType secondType => firstType.parameterNames ++ secondType.parameterNames
  | .list element => element.parameterNames
  | .except failure success => failure.parameterNames ++ success.parameterNames
  | .parameter name => [name]
  | .component _ arguments => TypeTerm.parameterNamesAll arguments
  | .foreign _ _ arguments => TypeTerm.parameterNamesAll arguments
  | _ => []

def TypeTerm.parameterNamesAll : List TypeTerm → List String
  | [] => []
  | type :: rest => type.parameterNames ++ TypeTerm.parameterNamesAll rest

end

def sendableRequirements (used : List String) (parameters : List String) : List Requirement :=
  (parameters.filter used.contains).map fun name => .conformance (.named name []) "Sendable"

def sendableExtension (component : ComponentTerm) (typeName : String) (types : List TypeTerm) : Decl :=
  let header : TypeHeader := {
    keyword := .extensionKeyword
    name := component.swiftName ++ "." ++ typeName
    inheritance := [.named "Sendable" []]
    whereClause := sendableRequirements (TypeTerm.parameterNamesAll types) component.parameters
  }
  .type header []

instrumented
def DeclarationTerm.sendableExtension? (component : ComponentTerm) : DeclarationTerm → Option Decl
  | .structure name fields => some (sendableExtension component name (fields.map (·.type)))
  | .enumeration name cases => some (sendableExtension component name (cases.flatMap (·.payload)))
  | .function _ => none

def ComponentTerm.sendableExtensions (component : ComponentTerm) : List Decl :=
  component.declarations.filterMap (DeclarationTerm.sendableExtension? component)

end Transpiler
