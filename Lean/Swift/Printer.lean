import Coverage
import Swift.Syntax

namespace Swift

def indentation (level : Nat) : String :=
  "".pushn ' ' (2 * level)

def indentedLines (level : Nat) (lines : List String) : String :=
  ",\n".intercalate (lines.map (indentation level ++ ·))

instrumented
mutual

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

def Ty.printAll : List Ty → List String
  | [] => []
  | type :: rest => type.print :: Ty.printAll rest

def Throws.print : Throws → String
  | .never => ""
  | .untyped => " throws"
  | .typed failure => " throws(" ++ failure.print ++ ")"

end

def printAttributes (level : Nat) (attributes : List Attribute) : String :=
  String.join (attributes.map ("@" ++ ·.name ++ "\n" ++ indentation level))

def printModifiers (modifiers : List String) : String :=
  String.join (modifiers.map (· ++ " "))

instrumented
def GenericParameter.print (parameter : GenericParameter) : String :=
  match parameter.constraint with
  | none => parameter.name
  | some constraint => parameter.name ++ ": " ++ constraint.print

instrumented
def printGenericParameters (parameters : List GenericParameter) : String :=
  match parameters with
  | [] => ""
  | _ => "<" ++ ", ".intercalate (parameters.map (·.print)) ++ ">"

instrumented
def Requirement.print : Requirement → String
  | .conformance subject constraint => subject.print ++ ": " ++ constraint.print
  | .sameType subject other => subject.print ++ " == " ++ other.print

def Requirement.printAll (requirements : List Requirement) : String :=
  ", ".intercalate (requirements.map (·.print))

instrumented
def printWhereClause : List Requirement → String
  | [] => " "
  | requirements => " where " ++ Requirement.printAll requirements ++ " "

instrumented
def Literal.print : Literal → String
  | .nil => "nil"
  | .boolean value => if value then "true" else "false"
  | .integer value => toString value
  | .string value => "\"" ++ value ++ "\""

instrumented
mutual

def Pattern.print : Pattern → String
  | .enumCase name payload =>
    match Pattern.printAll payload with
    | [] => "." ++ name
    | printedPayload => "." ++ name ++ "(" ++ ", ".intercalate printedPayload ++ ")"
  | .valueBinding name => "let " ++ name
  | .tuple elements => "(" ++ ", ".intercalate (Pattern.printAll elements) ++ ")"
  | .wildcard => "_"
  | .literal value => value.print

def Pattern.printAll : List Pattern → List String
  | [] => []
  | pattern :: rest => pattern.print :: Pattern.printAll rest

end

instrumented
def BindingKeyword.print : BindingKeyword → String
  | .letKeyword => "let"
  | .varKeyword => "var"

instrumented
mutual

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

def Expr.printAll (level : Nat) : List Expr → List String
  | [] => []
  | expression :: rest => expression.print level :: Expr.printAll level rest

def Argument.printAll (level : Nat) : List Argument → List String
  | [] => []
  | .mk label value :: rest =>
    match label with
    | none => value.print level :: Argument.printAll level rest
    | some label => (label ++ ": " ++ value.print level) :: Argument.printAll level rest

def Closure.print (level : Nat) : Closure → String
  | .mk header body =>
    match header with
    | .none => body.print level "{"
    | .parameters names => body.print level ("{ " ++ ", ".intercalate names ++ " in")

def Block.print (level : Nat) (opening : String) : Block → String
  | .inline statement => opening ++ " " ++ statement.print level ++ " }"
  | .lines [] => opening ++ "}"
  | .lines (statement :: rest) =>
    opening ++ "\n" ++ Stmt.printLines (level + 1) (statement :: rest) ++ indentation level ++ "}"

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

def Stmt.printLines (level : Nat) : List Stmt → String
  | [] => ""
  | .blankLine :: rest => "\n" ++ Stmt.printLines level rest
  | statement :: rest =>
    indentation level ++ statement.print level ++ "\n" ++ Stmt.printLines level rest

def Condition.print (level : Nat) : Condition → String
  | .expression expression => expression.print level
  | .optionalBinding name value => "let " ++ name ++ " = " ++ value.print level
  | .patternMatch pattern value => "case " ++ pattern.print ++ " = " ++ value.print level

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
def Parameter.print (parameter : Parameter) : String :=
  match parameter.label, parameter.defaultValue with
  | none, none => parameter.name ++ ": " ++ parameter.type.print
  | none, some value => parameter.name ++ ": " ++ parameter.type.print ++ " = " ++ value.print 0
  | some label, none => label ++ " " ++ parameter.name ++ ": " ++ parameter.type.print
  | some label, some value =>
    label ++ " " ++ parameter.name ++ ": " ++ parameter.type.print ++ " = " ++ value.print 0

instrumented
def TypeKeyword.print : TypeKeyword → String
  | .structKeyword => "struct"
  | .classKeyword => "class"
  | .enumKeyword => "enum"
  | .extensionKeyword => "extension"

instrumented
def TypeHeader.print (level : Nat) (header : TypeHeader) : String :=
  printAttributes level header.attributes ++ printModifiers header.modifiers
    ++ header.keyword.print ++ " " ++ header.name
    ++ printGenericParameters header.genericParameters
    ++ (match header.inheritance with
      | [] => ""
      | inheritance => ": " ++ ", ".intercalate (inheritance.map (·.print)))
    ++ printWhereClause header.whereClause

instrumented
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

def Decl.printLines (level : Nat) : List Decl → String
  | [] => ""
  | .blankLine :: rest => "\n" ++ Decl.printLines level rest
  | declaration :: rest =>
    indentation level ++ declaration.print level ++ "\n" ++ Decl.printLines level rest

end

def SourceFile.print (file : SourceFile) : String :=
  Decl.printLines 0 file.declarations

end Swift
