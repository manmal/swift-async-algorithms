import Coverage
import Swift.Shorthand
import Transpiler.Term

/-!
# Intermediate Representation to Swift Translation

In this file, we translate pure `Transpiler.Term` intermediate declarations into `Swift.Syntax` types, functions, and `Sendable` extensions.
Because this module has zero Lean compiler dependencies, tests can exercise every translation branch directly and measure 100% branch coverage.

## Translation-Side Constraints

In addition to the Lean reification rules in `Transpiler.Reify`, this module enforces these Swift translation constraints:
- `Except failure success` translates to `Result<success, failure>` only when `failure` is a component type parameter or `Empty` (`Never`), because Swift `Result` requires an `Error` failure type.
- `match`, `if`, and `let` terms must occur only in tail positions (a function body, a match arm, an `if` branch, or a `let` body), because Swift statements cannot appear inside arbitrary expressions.
- List patterns (`[]` and `head :: tail`) must occur in a single-discriminant match and cover both empty and non-empty lists. The `head` and `tail` subpatterns must be variables or `_`.
- Expressions containing `.filter` receive extra parentheses when placed in `if` or `switch` subjects so Swift does not misparse the trailing closure as the statement body.

Main definitions:
- `Context`: names the current component `enum` and its generic type parameters.
- `TypeTerm.toSwift`, `Term.toExpr`, `Term.toStatements`, and `DeclarationTerm.toSwift`: translate types, expressions, tail statements, and declarations.
- `ComponentTerm.genericParameters` and `ComponentTerm.sendableExtensions`: add `: Error` constraints and conditional `Sendable` conformances.
-/

open Swift

namespace Transpiler

/--
The translator passes `Context` to resolve self-referential component types and pad fewer type arguments with `Never`.
-/
structure Context where
  /-- The Swift name of the enclosing component namespace `enum`. -/
  swiftName : String
  /-- The component's generic type parameter names in declaration order. -/
  parameters : List String
  deriving Inhabited

instrumented
mutual

/--
The translator calls `TypeTerm.toSwift` to map one `TypeTerm` into a `Swift.Ty`.

An own `.component` type applied to the exact component type parameters translates to an unqualified nested name.
Any other specialization qualifies through `context.swiftName<...>` and pads missing trailing parameters with `Never`.
An `.except` type rejects any failure type other than a type parameter or `.empty`.
-/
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

/--
The translator calls `TypeTerm.toSwiftAll` to translate a list of type arguments in order.
-/
def TypeTerm.toSwiftAll (context : Context) : List TypeTerm → Except String (List Ty)
  | [] => .ok []
  | type :: rest =>
    (type.toSwift context).bind fun swiftType =>
      (TypeTerm.toSwiftAll context rest).map (swiftType :: ·)

end

instrumented
mutual

/--
The translator calls `TypeTerm.failureParameters` to collect all component type parameters used in the failure position of `.except`.

The translator reads this list in `ComponentTerm.genericParameters` to add `: Error` constraints on those generic parameters.
-/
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

/--
The translator calls `TypeTerm.failureParametersAll` to collect failure-position type parameters across a list of types.
-/
def TypeTerm.failureParametersAll : List TypeTerm → List String
  | [] => []
  | type :: rest => type.failureParameters ++ TypeTerm.failureParametersAll rest

end

instrumented
/--
The translator calls `BinaryOperator.symbol` to map each intermediate binary operator to its Swift infix operator string.
-/
def BinaryOperator.symbol : BinaryOperator → String
  | .and => "&&"
  | .or => "||"
  | .equal => "=="
  | .add => "+"
  | .append => "+"

instrumented
/--
The translator calls `Term.isListLiteral` to check whether a chain of `.cons` constructors terminates in `.nil` and prints as one Swift array literal.
-/
def Term.isListLiteral : Term → Bool
  | .nil => true
  | .cons _ tail => tail.isListLiteral
  | _ => false

instrumented
/--
The translator calls `Term.needsParentheses` to identify expressions (negation, binary operators, and non-literal list cons) that need parentheses as suboperands or receivers.
-/
def Term.needsParentheses : Term → Bool
  | .not _ | .binary _ _ _ => true
  | .cons _ tail => !tail.isListLiteral
  | _ => false

/--
The translator calls `Term.wrap` to wrap `expression` in `.parenthesized` when `term.needsParentheses` is `true`.
-/
def Term.wrap (term : Term) (expression : Expr) : Expr :=
  if term.needsParentheses then .parenthesized expression else expression

instrumented
mutual

/--
The translator calls `Term.containsFilter` to check whether `term` contains a `.filter` trailing closure.

Swift rejects an unparenthesized trailing closure directly before the `{` of an `if` or `switch` statement.
-/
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

/--
The translator calls `Term.containsFilterAll` to check whether any term in a list contains a `.filter` expression.
-/
def Term.containsFilterAll : List Term → Bool
  | [] => false
  | term :: rest => term.containsFilter || Term.containsFilterAll rest

/--
The translator calls `Term.containsFilterFields` to check whether any structure field expression contains a `.filter` expression.
-/
def Term.containsFilterFields : List (String × Term) → Bool
  | [] => false
  | (_, term) :: rest => term.containsFilter || Term.containsFilterFields rest

end

/--
The translator calls `Term.statementSafe` to parenthesize `expression` when `term` contains a `.filter` trailing closure.
-/
def Term.statementSafe (term : Term) (expression : Expr) : Expr :=
  if term.containsFilter then .parenthesized expression else expression

/--
The translator calls `tailPositionError` to report that a `match`, `if`, or `let` construct occurs in an expression position rather than a tail position.
-/
def tailPositionError (construct : String) : Except String Expr :=
  .error s!"{construct} occurs outside of a tail position; only a function body, a match arm, an if branch, or a let body can contain it"

instrumented
mutual

/--
The translator calls `Term.toExpr` to translate one pure value-position `Term` into a `Swift.Expr`.

Chains of `.cons` ending in `.nil` fold into a single array literal `[a, b]`.
Chains ending in another expression fold into `[a, b] + rest`.
Any `.matchTerm`, `.ifThenElse`, or `.letTerm` fails with `tailPositionError`.
-/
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

/--
The translator calls `Term.toExprAll` to translate a list of value-position terms in order.
-/
def Term.toExprAll (context : Context) : List Term → Except String (List Expr)
  | [] => .ok []
  | term :: rest =>
    (term.toExpr context).bind fun expression =>
      (Term.toExprAll context rest).map (expression :: ·)

/--
The translator calls `Term.toArgumentsLabeled` to translate `(fieldName, value)` pairs into labeled Swift initializer arguments.
-/
def Term.toArgumentsLabeled (context : Context) : List (String × Term) → Except String (List Argument)
  | [] => .ok []
  | (name, term) :: rest =>
    (term.toExpr context).bind fun expression =>
      (Term.toArgumentsLabeled context rest).map (Swift.labeled name expression :: ·)

end

instrumented
mutual

/--
The translator calls `PatternTerm.toSwift` to convert a non-list `PatternTerm` into a `Swift.Pattern`.

List patterns (`.nil` and `.cons`) fail here because Swift `switch` does not support head-and-tail array destructuring.
-/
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

/--
The translator calls `PatternTerm.toSwiftAll` to translate a list of subpatterns in order.
-/
def PatternTerm.toSwiftAll : List PatternTerm → Except String (List Pattern)
  | [] => .ok []
  | pattern :: rest =>
    pattern.toSwift.bind fun swiftPattern => (PatternTerm.toSwiftAll rest).map (swiftPattern :: ·)

end

instrumented
/--
The translator calls `PatternTerm.isListPattern` to check whether a top-level pattern is `.nil` or `.cons`.
-/
def PatternTerm.isListPattern : PatternTerm → Bool
  | .nil | .cons _ _ => true
  | _ => false

instrumented
/--
The translator calls `Alternative.hasListPattern` to check whether any pattern in a match arm is a top-level list pattern.
-/
def Alternative.hasListPattern : Alternative → Bool
  | .mk patterns _ => patterns.any PatternTerm.isListPattern

instrumented
/--
The translator calls `PatternTerm.matchesNonEmpty` to check whether a list-match pattern matches a non-empty list.
-/
def PatternTerm.matchesNonEmpty : PatternTerm → Bool
  | .cons _ _ | .binding _ | .wildcard => true
  | _ => false

instrumented
/--
The translator calls `PatternTerm.matchesEmpty` to check whether a list-match pattern matches the empty list.
-/
def PatternTerm.matchesEmpty : PatternTerm → Bool
  | .nil | .binding _ | .wildcard => true
  | _ => false

instrumented
/--
The translator calls `switchPattern` to translate one or more discriminant patterns into a single `Swift.Pattern` or tuple pattern.
-/
def switchPattern : List PatternTerm → Except String Pattern
  | [pattern] => pattern.toSwift
  | patterns => (PatternTerm.toSwiftAll patterns).map .tuple

instrumented
/--
The translator calls `switchSubject` to wrap multiple discriminant expressions in a Swift tuple and leave one discriminant unwrapped.
-/
def switchSubject : List Expr → Expr
  | [subject] => subject
  | subjects => .tuple subjects

instrumented
/--
The translator calls `listBranch` to lower a non-empty list pattern into the `if let head = base.first` binding name and optional `let tail = Array(base.dropFirst())` statement.

Nested patterns inside `head` or `tail` fail with an error.
-/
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
/--
The translator calls `singlePattern` to enforce that each arm of a list match has exactly one discriminant pattern.
-/
def singlePattern : List PatternTerm → Except String PatternTerm
  | [pattern] => .ok pattern
  | _ => .error "a match on a list must have exactly one discriminant"

instrumented
/--
The translator calls `singleArms` to unwrap single-pattern lists across every arm of a list match.
-/
def singleArms : List (List PatternTerm × List Stmt) → Except String (List (PatternTerm × List Stmt))
  | [] => .ok []
  | (patterns, statements) :: rest =>
    (singlePattern patterns).bind fun pattern => (singleArms rest).map ((pattern, statements) :: ·)

/--
The translator calls `Term.statementSafeAll` to parenthesize a `switch` subject if any discriminant contains a `.filter` trailing closure.
-/
def Term.statementSafeAll (terms : List Term) (expression : Expr) : Expr :=
  if Term.containsFilterAll terms then .parenthesized expression else expression

instrumented
/--
The translator calls `firstWith` to find the first arm whose pattern satisfies `selects`, preserving top-to-bottom match priority.
-/
def firstWith (selects : PatternTerm → Bool) :
    List (PatternTerm × List Stmt) → Option (PatternTerm × List Stmt)
  | [] => none
  | (pattern, body) :: rest => if selects pattern then some (pattern, body) else firstWith selects rest

instrumented
/--
The translator calls `listMatch` to lower a single-discriminant list match into `if let head = list.first { ... } else { ... }`.

Both an empty-list arm and a non-empty-list arm must exist in `arms`.
-/
def listMatch (base : Expr) (first : Expr) (arms : List (PatternTerm × List Stmt)) : Except String (List Stmt) :=
  match firstWith PatternTerm.matchesNonEmpty arms, firstWith PatternTerm.matchesEmpty arms with
  | some (nonEmptyPattern, nonEmptyStatements), some (_, emptyStatements) =>
    (listBranch base nonEmptyPattern nonEmptyStatements).map fun (headName, branch) =>
      [.ifStatement (.optionalBinding headName first) branch emptyStatements]
  | _, _ => .error "a match on a list does not cover the empty and the non-empty list"

/--
The translator calls `toCase` to convert one translated match arm into a `Swift.SwitchCase`.
-/
def toCase (arm : List PatternTerm × List Stmt) : Except String SwitchCase :=
  (switchPattern arm.1).map fun pattern => .mk [pattern] (.lines arm.2)

instrumented
mutual

/--
The translator calls `Term.toStatements` to lower a tail-position `Term` into Swift statements ending in `return`.

List matches lower to `if let ... = list.first`, and all other matches lower to `switch`.
An `ifThenElse` lowers to `if`/`else`, a `letTerm` lowers to a `let` statement, and plain expressions lower to `return`.
-/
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

/--
The translator calls `Term.toArms` to translate every alternative body in a match into statements.
-/
def Term.toArms (context : Context) : List Alternative → Except String (List (List PatternTerm × List Stmt))
  | [] => .ok []
  | .mk patterns body :: rest =>
    (body.toStatements context).bind fun statements =>
      (Term.toArms context rest).map ((patterns, statements) :: ·)

end

/--
The translator calls `FieldTerm.toSwift` to emit one mutable `var` stored property with its translated type and optional default initializer.
-/
def FieldTerm.toSwift (context : Context) (field : FieldTerm) : Except String Decl :=
  (field.type.toSwift context).bind fun swiftType =>
    match field.defaultValue with
    | none => .ok (.storedProperty { keyword := .varKeyword, name := field.name, type := some swiftType })
    | some value =>
      (value.toExpr context).map fun initializer =>
        .storedProperty { keyword := .varKeyword, name := field.name, type := some swiftType, initializer }

/--
The translator calls `CaseTerm.toSwift` to emit one Swift `case` declaration with unlabeled associated-value types.
-/
def CaseTerm.toSwift (context : Context) (enumCase : CaseTerm) : Except String Decl :=
  (TypeTerm.toSwiftAll context enumCase.payload).map (.enumCase enumCase.name)

/--
The translator calls `FunctionTerm.toSwift` to emit a `static func` whose parameters all use the unlabeled `_` external label.
-/
def FunctionTerm.toSwift (context : Context) (function : FunctionTerm) : Except String Decl :=
  (function.parameters.mapM fun ((name, type) : String × TypeTerm) =>
    (type.toSwift context).map fun swiftType => ({ label := some "_", name, type := swiftType } : Parameter)).bind
    fun parameters =>
      (function.result.toSwift context).bind fun result =>
        (function.body.toStatements context).map fun statements =>
          .function { modifiers := ["static"], name := .function function.name, parameters, result := some result }
            (.lines statements)

instrumented
/--
The translator calls `DeclarationTerm.toSwift` to translate a structure, enumeration, or function IR declaration into a `Swift.Decl`.
-/
def DeclarationTerm.toSwift (context : Context) : DeclarationTerm → Except String Decl
  | .structure name fields =>
    (fields.mapM (FieldTerm.toSwift context)).map (.type { keyword := .structKeyword, name })
  | .enumeration name cases =>
    (cases.mapM (CaseTerm.toSwift context)).map (.type { keyword := .enumKeyword, name })
  | .function functionTerm => functionTerm.toSwift context

instrumented
/--
The translator calls `DeclarationTerm.types` to collect every `TypeTerm` that appears in the signature or stored fields of a declaration.
-/
def DeclarationTerm.types : DeclarationTerm → List TypeTerm
  | .structure _ fields => fields.map (·.type)
  | .enumeration _ cases => cases.flatMap (·.payload)
  | .function functionTerm => functionTerm.result :: functionTerm.parameters.map (·.2)

/--
The translator calls `ComponentTerm.context` to build the `Context` for translating declarations inside `component`.
-/
def ComponentTerm.context (component : ComponentTerm) : Context :=
  { swiftName := component.swiftName, parameters := component.parameters }

instrumented
/--
The translator calls `ComponentTerm.genericParameters` to build the component's generic parameter list and add `: Error` constraints on parameters used as `Result` failure types.
-/
def ComponentTerm.genericParameters (component : ComponentTerm) : List GenericParameter :=
  let failures := TypeTerm.failureParametersAll (component.declarations.flatMap DeclarationTerm.types)
  component.parameters.map fun name =>
    if failures.contains name then { name, constraint := some "Error" } else { name }

instrumented
mutual

/--
The translator calls `TypeTerm.parameterNames` to list all generic parameter names referenced inside a `TypeTerm`.
-/
def TypeTerm.parameterNames : TypeTerm → List String
  | .option wrapped => wrapped.parameterNames
  | .pair firstType secondType => firstType.parameterNames ++ secondType.parameterNames
  | .list element => element.parameterNames
  | .except failure success => failure.parameterNames ++ success.parameterNames
  | .parameter name => [name]
  | .component _ arguments => TypeTerm.parameterNamesAll arguments
  | .foreign _ _ arguments => TypeTerm.parameterNamesAll arguments
  | _ => []

/--
The translator calls `TypeTerm.parameterNamesAll` to collect referenced generic parameter names across a list of types.
-/
def TypeTerm.parameterNamesAll : List TypeTerm → List String
  | [] => []
  | type :: rest => type.parameterNames ++ TypeTerm.parameterNamesAll rest

end

/--
The translator calls `sendableRequirements` to build `P: Sendable` `where`-clause constraints for each parameter in `parameters` that appears in `used`.
-/
def sendableRequirements (used : List String) (parameters : List String) : List Requirement :=
  (parameters.filter used.contains).map fun name => .conformance (.named name []) "Sendable"

/--
The translator calls `sendableExtension` to generate `extension Component.TypeName: Sendable where ... {}` for one derived type.
-/
def sendableExtension (component : ComponentTerm) (typeName : String) (types : List TypeTerm) : Decl :=
  let header : TypeHeader := {
    keyword := .extensionKeyword
    name := component.swiftName ++ "." ++ typeName
    inheritance := [.named "Sendable" []]
    whereClause := sendableRequirements (TypeTerm.parameterNamesAll types) component.parameters
  }
  .type header []

instrumented
/--
The translator calls `DeclarationTerm.sendableExtension?` to produce a `Sendable` extension for each structure or enumeration and `none` for functions.
-/
def DeclarationTerm.sendableExtension? (component : ComponentTerm) : DeclarationTerm → Option Decl
  | .structure name fields => some (sendableExtension component name (fields.map (·.type)))
  | .enumeration name cases => some (sendableExtension component name (cases.flatMap (·.payload)))
  | .function _ => none

/--
You call `ComponentTerm.sendableExtensions` to generate the ordered list of conditional `Sendable` extensions for all types in `component`.
-/
def ComponentTerm.sendableExtensions (component : ComponentTerm) : List Decl :=
  component.declarations.filterMap (DeclarationTerm.sendableExtension? component)

end Transpiler
