import Coverage
import Swift.Syntax

/-!
# Swift Source Printer

In this file, we define the deterministic source printer that renders `Swift.Syntax` trees to `.swift` text.
The `transpile` executable calls `SourceFile.print` to emit every derived core and generated shell file under `Sources/TranspiledAsyncAlgorithms/`.
Each printer function formats syntax with two-space indentation and preserves exact operator, layout, and blank-line decisions stored in the syntax tree.

Main definitions:
- `Ty.print` and `Throws.print`: render Swift type expressions and `throws` clauses.
- `Expr.print`, `Stmt.print`, `Pattern.print`, and `Condition.print`: render Swift expressions, statements, patterns, and control-flow conditions.
- `Decl.print` and `SourceFile.print`: render declarations and complete Swift source files.
-/

namespace Swift

/--
The printer calls `indentation` to produce `2 * level` space characters for one indentation level.
-/
def indentation (level : Nat) : String :=
  "".pushn ' ' (2 * level)

/--
The printer calls `indentedLines` to indent each line in `lines` to `level` and join them with `,\n`.
-/
def indentedLines (level : Nat) (lines : List String) : String :=
  ",\n".intercalate (lines.map (indentation level ++ ·))

instrumented
mutual

/--
The printer calls `Ty.print` to render a `Ty` as Swift type syntax.

For an optional existential type, the printer adds parentheses as `(any P)?`.
All other optional types print directly as `T?` without extra parentheses.
-/
def Ty.print : Ty → String
  | .named name arguments =>
    match Ty.printAll arguments with
    | [] => name
    | printedArguments => name ++ "<" ++ ", ".intercalate printedArguments ++ ">"
  | .member base name => base.print ++ "." ++ name
  | .optional wrapped =>
    match wrapped with
    | .existential constraint => "(any " ++ constraint.print ++ ")?"
    | other => other.print ++ "?"
  | .array element => "[" ++ element.print ++ "]"
  | .tuple elements => "(" ++ ", ".intercalate (Ty.printAll elements) ++ ")"
  | .function parameters isAsync throwing result =>
    "(" ++ ", ".intercalate (Ty.printAll parameters) ++ ")"
      ++ (if isAsync then " async" else "")
      ++ throwing.print
      ++ " -> " ++ result.print
  | .existential constraint => "any " ++ constraint.print
  | .isolated wrapped => "isolated " ++ wrapped.print

/--
The printer calls `Ty.printAll` to render each `Ty` in a list for generic arguments, tuples, or parameter lists.
-/
def Ty.printAll : List Ty → List String
  | [] => []
  | type :: rest => type.print :: Ty.printAll rest

/--
The printer calls `Throws.print` to render a `Throws` effect as `""`, `" throws"`, or `" throws(T)"`.
-/
def Throws.print : Throws → String
  | .never => ""
  | .untyped => " throws"
  | .typed failure => " throws(" ++ failure.print ++ ")"

end

/--
The printer calls `printAttributes` to render each attribute on its own `@name` line followed by indentation at `level`.
-/
def printAttributes (level : Nat) (attributes : List Attribute) : String :=
  String.join (attributes.map ("@" ++ ·.name ++ "\n" ++ indentation level))

/--
The printer calls `printModifiers` to join declaration modifiers with a trailing space after each modifier.
-/
def printModifiers (modifiers : List String) : String :=
  String.join (modifiers.map (· ++ " "))

instrumented
/--
The printer calls `GenericParameter.print` to render one generic type parameter with its optional `: constraint` suffix.
-/
def GenericParameter.print (parameter : GenericParameter) : String :=
  match parameter.constraint with
  | none => parameter.name
  | some constraint => parameter.name ++ ": " ++ constraint.print

instrumented
/--
The printer calls `printGenericParameters` to render a generic parameter list as `""` when empty or `<...>` otherwise.
-/
def printGenericParameters (parameters : List GenericParameter) : String :=
  match parameters with
  | [] => ""
  | _ => "<" ++ ", ".intercalate (parameters.map (·.print)) ++ ">"

instrumented
/--
The printer calls `Requirement.print` to render one `where`-clause conformance (`:`) or same-type (`==`) constraint.
-/
def Requirement.print : Requirement → String
  | .conformance subject constraint => subject.print ++ ": " ++ constraint.print
  | .sameType subject other => subject.print ++ " == " ++ other.print

/--
The printer calls `Requirement.printAll` to join rendered `where`-clause requirements with `", "`.
-/
def Requirement.printAll (requirements : List Requirement) : String :=
  ", ".intercalate (requirements.map (·.print))

instrumented
/--
The printer calls `printWhereClause` to render the space or ` where ... ` segment before a declaration body brace.
-/
def printWhereClause : List Requirement → String
  | [] => " "
  | requirements => " where " ++ Requirement.printAll requirements ++ " "

instrumented
/--
The printer calls `Literal.print` to render a `Literal` as Swift source text.

For `.string`, the printer wraps `value` in double quotes without escape processing, so callers must supply already-valid Swift string text.
-/
def Literal.print : Literal → String
  | .nil => "nil"
  | .boolean value => if value then "true" else "false"
  | .integer value => toString value
  | .string value => "\"" ++ value ++ "\""

instrumented
mutual

/--
The printer calls `Pattern.print` to render a `Pattern` for `switch` cases and `case` conditions.
-/
def Pattern.print : Pattern → String
  | .enumCase name payload =>
    match Pattern.printAll payload with
    | [] => "." ++ name
    | printedPayload => "." ++ name ++ "(" ++ ", ".intercalate printedPayload ++ ")"
  | .valueBinding name => "let " ++ name
  | .tuple elements => "(" ++ ", ".intercalate (Pattern.printAll elements) ++ ")"
  | .wildcard => "_"
  | .literal value => value.print

/--
The printer calls `Pattern.printAll` to render a list of subpatterns for enum payloads, tuples, or multi-pattern cases.
-/
def Pattern.printAll : List Pattern → List String
  | [] => []
  | pattern :: rest => pattern.print :: Pattern.printAll rest

end

instrumented
/--
The printer calls `BindingKeyword.print` to render `.letKeyword` as `"let"` and `.varKeyword` as `"var"`.
-/
def BindingKeyword.print : BindingKeyword → String
  | .letKeyword => "let"
  | .varKeyword => "var"

instrumented
mutual

/--
The printer calls `Expr.print` to render a Swift expression at indentation `level`.

For `.call` with a trailing closure and an empty argument list, the printer omits the empty `()` parentheses.
The printer inserts no automatic precedence parentheses around operators, so syntax builders must insert `.parenthesized` explicitly when Swift precedence requires it.
-/
def Expr.print (level : Nat) : Expr → String
  | .identifier name => name
  | .member base name => base.print level ++ "." ++ name
  | .implicitMember name => "." ++ name
  | .call callee arguments layout trailingClosure =>
    let printedArguments :=
      match layout with
      | .sameLine => "(" ++ ", ".intercalate (Argument.printAll level arguments) ++ ")"
      | .ownLines =>
        "(\n" ++ indentedLines (level + 1) (Argument.printAll (level + 1) arguments)
          ++ "\n" ++ indentation level ++ ")"
    match trailingClosure, arguments with
    | none, _ => callee.print level ++ printedArguments
    | some closure, [] => callee.print level ++ " " ++ closure.print level
    | some closure, _ => callee.print level ++ printedArguments ++ " " ++ closure.print level
  | .closure closure => closure.print level
  | .literal value => value.print
  | .array elements => "[" ++ ", ".intercalate (Expr.printAll level elements) ++ "]"
  | .tuple elements => "(" ++ ", ".intercalate (Expr.printAll level elements) ++ ")"
  | .prefixOperator operator operand => operator ++ operand.print level
  | .binaryOperator lhs operator rhs => lhs.print level ++ " " ++ operator ++ " " ++ rhs.print level
  | .tryOperator mode operand =>
    match mode with
    | .propagate => "try " ++ operand.print level
    | .force => "try! " ++ operand.print level
  | .awaitOperator operand => "await " ++ operand.print level
  | .parenthesized inner => "(" ++ inner.print level ++ ")"
  | .typeReference type => type.print

/--
The printer calls `Expr.printAll` to render a list of expressions at indentation `level`.
-/
def Expr.printAll (level : Nat) : List Expr → List String
  | [] => []
  | expression :: rest => expression.print level :: Expr.printAll level rest

/--
The printer calls `Argument.printAll` to render each call argument with its optional `label: ` prefix at indentation `level`.
-/
def Argument.printAll (level : Nat) : List Argument → List String
  | [] => []
  | .mk label value :: rest =>
    match label with
    | none => value.print level :: Argument.printAll level rest
    | some label => (label ++ ": " ++ value.print level) :: Argument.printAll level rest

/--
The printer calls `Closure.print` to render a closure header and body block at indentation `level`.
-/
def Closure.print (level : Nat) : Closure → String
  | .mk header body =>
    match header with
    | .none => body.print level "{"
    | .parameters names => body.print level ("{ " ++ ", ".intercalate names ++ " in")

/--
The printer calls `Block.print` to render a braced statement block after `opening` at indentation `level`.
-/
def Block.print (level : Nat) (opening : String) : Block → String
  | .inline statement => opening ++ " " ++ statement.print level ++ " }"
  | .lines [] => opening ++ "}"
  | .lines (statement :: rest) =>
    opening ++ "\n" ++ Stmt.printLines (level + 1) (statement :: rest) ++ indentation level ++ "}"

/--
The printer calls `Stmt.print` to render one Swift statement without its leading indentation or trailing newline.
-/
def Stmt.print (level : Nat) : Stmt → String
  | .expression expression => expression.print level
  | .binding keyword name type initializer =>
    match type with
    | none => keyword.print ++ " " ++ name ++ " = " ++ initializer.print level
    | some type => keyword.print ++ " " ++ name ++ ": " ++ type.print ++ " = " ++ initializer.print level
  | .assignment target value => target.print level ++ " = " ++ value.print level
  | .returnStatement value => "return " ++ value.print level
  | .throwStatement error => "throw " ++ error.print level
  | .breakStatement => "break"
  | .continueStatement => "continue"
  | .guardStatement condition elseBody =>
    elseBody.print level ("guard " ++ condition.print level ++ " else {")
  | .switchStatement subject cases =>
    "switch " ++ subject.print level ++ " {\n" ++ SwitchCase.printAll level cases
      ++ indentation level ++ "}"
  | .ifStatement condition thenBody elseBody =>
    "if " ++ condition.print level ++ " {\n" ++ Stmt.printLines (level + 1) thenBody ++ indentation level
      ++ match elseBody with
        | [] => "}"
        | statements => "} else {\n" ++ Stmt.printLines (level + 1) statements ++ indentation level ++ "}"
  | .whileStatement condition body =>
    "while " ++ condition.print level ++ " {\n" ++ Stmt.printLines (level + 1) body
      ++ indentation level ++ "}"
  | .deferStatement body => body.print level "defer {"
  | .doCatch body handler =>
    "do {\n" ++ Stmt.printLines (level + 1) body ++ indentation level ++ "} catch {\n"
      ++ Stmt.printLines (level + 1) handler ++ indentation level ++ "}"
  | .blankLine => ""

/--
The printer calls `Stmt.printLines` to render a sequence of statements as newline-terminated lines at indentation `level`.

For `.blankLine`, the printer emits a bare newline with no leading spaces.
-/
def Stmt.printLines (level : Nat) : List Stmt → String
  | [] => ""
  | .blankLine :: rest => "\n" ++ Stmt.printLines level rest
  | statement :: rest =>
    indentation level ++ statement.print level ++ "\n" ++ Stmt.printLines level rest

/--
The printer calls `Condition.print` to render an `if`, `guard`, or `while` condition at indentation `level`.
-/
def Condition.print (level : Nat) : Condition → String
  | .expression expression => expression.print level
  | .optionalBinding name value => "let " ++ name ++ " = " ++ value.print level
  | .patternMatch pattern value => "case " ++ pattern.print ++ " = " ++ value.print level

/--
The printer calls `SwitchCase.printAll` to render all `case` branches inside a `switch` body at indentation `level`.
-/
def SwitchCase.printAll (level : Nat) : List SwitchCase → String
  | [] => ""
  | .mk patterns body :: rest =>
    match body with
    | .inline statement =>
      indentation level ++ "case " ++ ", ".intercalate (Pattern.printAll patterns) ++ ": "
        ++ statement.print level ++ "\n" ++ SwitchCase.printAll level rest
    | .lines statements =>
      indentation level ++ "case " ++ ", ".intercalate (Pattern.printAll patterns) ++ ":\n"
        ++ Stmt.printLines (level + 1) statements ++ SwitchCase.printAll level rest

end

instrumented
/--
The printer calls `Parameter.print` to render one function parameter declaration, with any default value printed at indentation level `0`.
-/
def Parameter.print (parameter : Parameter) : String :=
  match parameter.label, parameter.defaultValue with
  | none, none => parameter.name ++ ": " ++ parameter.type.print
  | none, some value => parameter.name ++ ": " ++ parameter.type.print ++ " = " ++ value.print 0
  | some label, none => label ++ " " ++ parameter.name ++ ": " ++ parameter.type.print
  | some label, some value =>
    label ++ " " ++ parameter.name ++ ": " ++ parameter.type.print ++ " = " ++ value.print 0

instrumented
/--
The printer calls `TypeKeyword.print` to render a `TypeKeyword` as `struct`, `class`, `enum`, or `extension`.
-/
def TypeKeyword.print : TypeKeyword → String
  | .structKeyword => "struct"
  | .classKeyword => "class"
  | .enumKeyword => "enum"
  | .extensionKeyword => "extension"

instrumented
/--
The printer calls `TypeHeader.print` to render the signature line of a type or extension up to the opening brace.
-/
def TypeHeader.print (level : Nat) (header : TypeHeader) : String :=
  printAttributes level header.attributes ++ printModifiers header.modifiers
    ++ header.keyword.print ++ " " ++ header.name
    ++ printGenericParameters header.genericParameters
    ++ (match header.inheritance with
      | [] => ""
      | inheritance => ": " ++ ", ".intercalate (inheritance.map (·.print)))
    ++ printWhereClause header.whereClause

instrumented
/--
The printer calls `FunctionHeader.print` to render a `func` or `init` signature up to the opening brace.
-/
def FunctionHeader.print (level : Nat) (header : FunctionHeader) : String :=
  printAttributes level header.attributes ++ printModifiers header.modifiers
    ++ (match header.name with
      | .function name => "func " ++ name
      | .initializer => "init")
    ++ printGenericParameters header.genericParameters
    ++ "(" ++ ", ".intercalate (header.parameters.map (·.print)) ++ ")"
    ++ (if header.isAsync then " async" else "")
    ++ header.throws.print
    ++ (match header.result with
      | none => ""
      | some result => " -> " ++ result.print)
    ++ printWhereClause header.whereClause

instrumented
/--
The printer calls `StoredProperty.print` to render a stored `let` or `var` property declaration at indentation `level`.
-/
def StoredProperty.print (level : Nat) (property : StoredProperty) : String :=
  printAttributes level property.attributes
    ++ printModifiers property.modifiers ++ property.keyword.print ++ " " ++ property.name
    ++ (match property.type with
      | none => ""
      | some type => ": " ++ type.print)
    ++ (match property.initializer with
      | none => ""
      | some initializer => " = " ++ initializer.print level)

instrumented
mutual

/--
The printer calls `Decl.print` to render one declaration at indentation `level` without its leading indentation or trailing newline.
-/
def Decl.print (level : Nat) : Decl → String
  | .importModule path => "import " ++ path
  | .comment text => "// " ++ text
  | .blankLine => ""
  | .type header members =>
    match members with
    | [] => header.print level ++ "{}"
    | member :: rest =>
      header.print level ++ "{\n" ++ Decl.printLines (level + 1) (member :: rest)
        ++ indentation level ++ "}"
  | .typeAlias modifiers name aliasedType =>
    printModifiers modifiers ++ "typealias " ++ name ++ " = " ++ aliasedType.print
  | .storedProperty property => property.print level
  | .function header body => body.print level (header.print level ++ "{")
  | .enumCase name associatedValues =>
    match associatedValues with
    | [] => "case " ++ name
    | values => "case " ++ name ++ "(" ++ ", ".intercalate (values.map (·.print)) ++ ")"

/--
The printer calls `Decl.printLines` to render a list of declarations as newline-terminated lines at indentation `level`.

For `.blankLine`, the printer emits a bare newline with no leading spaces.
-/
def Decl.printLines (level : Nat) : List Decl → String
  | [] => ""
  | .blankLine :: rest => "\n" ++ Decl.printLines level rest
  | declaration :: rest =>
    indentation level ++ declaration.print level ++ "\n" ++ Decl.printLines level rest

end

/--
You call `SourceFile.print` to render all top-level declarations of `file` into complete Swift source text.
-/
def SourceFile.print (file : SourceFile) : String :=
  Decl.printLines 0 file.declarations

end Swift
