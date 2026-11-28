/-!
# Swift Syntax Tree

In this file, we define the abstract syntax tree (AST) for the Swift subset that the project emits and evaluates.
The transpiler and shell generators produce `SourceFile`, `Decl`, `Stmt`, `Expr`, `Pattern`, and `Ty` values.
Both `Swift.Printer` and `Swift.Interpreter` operate directly on this single representation so proved trees and printed Swift files share one source of truth.

Main definitions:
- `Ty`, `Throws`, `GenericParameter`, and `Requirement`: Swift type expressions, error annotations, and generic `where` constraints.
- `Literal`, `Pattern`, `Expr`, `Argument`, `Closure`, `Block`, `Stmt`, `Condition`, and `SwitchCase`: executable Swift terms and statements.
- `Parameter`, `TypeHeader`, `FunctionHeader`, `StoredProperty`, `Decl`, and `SourceFile`: declarations and top-level Swift files.
-/

namespace Swift

mutual

/--
The system uses `Ty` to represent a Swift type expression in signatures, properties, and type references.
-/
inductive Ty where
  /-- A nominal Swift type `name` with zero or more generic type `arguments`. -/
  | named (name : String) (arguments : List Ty)
  /-- A nested member type `base.name`. -/
  | member (base : Ty) (name : String)
  /-- An optional type `wrapped?`. -/
  | optional (wrapped : Ty)
  /-- An array type `[element]`. -/
  | array (element : Ty)
  /-- A tuple type `(elements...)`. -/
  | tuple (elements : List Ty)
  /-- A function type `(parameters...) [async] [throws] -> result`. -/
  | function (parameters : List Ty) (isAsync : Bool) (throwing : Throws) (result : Ty)
  /-- An existential protocol type `any constraint`. -/
  | existential (constraint : Ty)
  /-- An actor-isolated parameter type `isolated wrapped`. -/
  | isolated (wrapped : Ty)

/--
The system uses `Throws` to represent the error-throwing effect on a Swift function or closure type.
-/
inductive Throws where
  /-- The function does not throw errors. -/
  | never
  /-- The function throws any error (`throws`). -/
  | untyped
  /-- The function throws only errors of type `failure` (`throws(failure)`). -/
  | typed (failure : Ty)

end

/--
The system uses `Never` as the default `Inhabited` value for `Ty`.
-/
instance : Inhabited Ty := ⟨.named "Never" []⟩
/--
The system uses `.never` as the default `Inhabited` value for `Throws`.
-/
instance : Inhabited Throws := ⟨.never⟩

/--
You use this coercion to write a bare nominal Swift type name as a `Ty` without type arguments.
-/
instance : Coe String Ty := ⟨fun name => .named name []⟩

/--
The system uses `Attribute` to represent a Swift declaration attribute printed as `@name`.
-/
structure Attribute where
  /-- The attribute name without the `@` prefix. -/
  name : String
  deriving Inhabited

/--
You use this coercion to write an attribute name string directly as an `Attribute`.
-/
instance : Coe String Attribute := ⟨fun name => { name := name }⟩

/--
The system uses `GenericParameter` to represent one type parameter in a Swift `<...>` list.
-/
structure GenericParameter where
  /-- The Swift generic parameter identifier. -/
  name : String
  /-- An optional inline protocol or class conformance constraint (`name: constraint`). -/
  constraint : Option Ty := none
  deriving Inhabited

/--
You use this coercion to write an unconstrained generic parameter name directly as a `GenericParameter`.
-/
instance : Coe String GenericParameter := ⟨fun name => { name := name }⟩

/--
The system uses `Requirement` to represent one constraint inside a Swift `where` clause.
-/
inductive Requirement where
  /-- A conformance requirement `subject: constraint`. -/
  | conformance (subject : Ty) (constraint : Ty)
  /-- A same-type requirement `subject == other`. -/
  | sameType (subject : Ty) (other : Ty)
  deriving Inhabited

/--
The system uses `Literal` to represent a Swift constant literal in expressions and patterns.
-/
inductive Literal where
  /-- The Swift `nil` literal. -/
  | nil
  /-- A Swift Boolean literal (`true` or `false`). -/
  | boolean (value : Bool)
  /-- A non-negative Swift integer literal. -/
  | integer (value : Nat)
  /-- A Swift string literal with raw text `value`. -/
  | string (value : String)
  deriving Inhabited

/--
The system uses `Pattern` to represent a Swift pattern in `switch` cases and `case` conditions.
-/
inductive Pattern where
  /-- An enum case pattern `.name` with optional associated-value subpatterns `payload`. -/
  | enumCase (name : String) (payload : List Pattern)
  /-- A value-binding pattern `let name`. -/
  | valueBinding (name : String)
  /-- A tuple pattern `(elements...)`. -/
  | tuple (elements : List Pattern)
  /-- The wildcard pattern `_` that matches any value without a binding. -/
  | wildcard
  /-- A literal equality pattern. -/
  | literal (literal : Literal)
  deriving Inhabited

/--
The system uses `TryMode` to distinguish propagating `try` from force-unwrapping `try!`.
-/
inductive TryMode where
  /-- Propagates thrown errors (`try`). -/
  | propagate
  /-- Traps if the operand throws an error (`try!`). -/
  | force
  deriving Inhabited

/--
The system uses `BindingKeyword` to distinguish immutable `let` bindings from mutable `var` bindings.
-/
inductive BindingKeyword where
  /-- The Swift `let` keyword. -/
  | letKeyword
  /-- The Swift `var` keyword. -/
  | varKeyword
  deriving Inhabited

/--
The system uses `ClosureHeader` to represent the parameter list at the start of a Swift closure.
-/
inductive ClosureHeader where
  /-- No explicit parameter list (the closure uses no parameters or shorthand `$0`). -/
  | none
  /-- Explicit parameter names printed as `names... in`. -/
  | parameters (names : List String)
  deriving Inhabited

/--
The system uses `ArgumentLayout` to tell the printer whether call arguments appear on one line or on separate lines.
-/
inductive ArgumentLayout where
  /-- The printer places all arguments on one comma-separated line. -/
  | sameLine
  /-- The printer places each argument on its own indented line. -/
  | ownLines
  deriving Inhabited

mutual

/--
The system uses `Expr` to represent a Swift expression.
-/
inductive Expr where
  /-- A variable, parameter, property, or function identifier. -/
  | identifier (name : String)
  /-- A member lookup `base.name`. -/
  | member (base : Expr) (name : String)
  /-- An implicit member expression `.name`, such as an enum case without a type prefix. -/
  | implicitMember (name : String)
  /-- A function, initializer, method, or enum-case call with `arguments`, print `layout`, and optional `trailingClosure`. -/
  | call (callee : Expr) (arguments : List Argument) (layout : ArgumentLayout)
      (trailingClosure : Option Closure)
  /-- A standalone Swift closure expression. -/
  | closure (closure : Closure)
  /-- A constant literal expression. -/
  | literal (literal : Literal)
  /-- An array literal `[elements...]`. -/
  | array (elements : List Expr)
  /-- A tuple expression `(elements...)`. -/
  | tuple (elements : List Expr)
  /-- A unary prefix operator application such as `!operand`. -/
  | prefixOperator (operator : String) (operand : Expr)
  /-- A binary infix operator application `lhs operator rhs`. -/
  | binaryOperator (lhs : Expr) (operator : String) (rhs : Expr)
  /-- A `try` or `try!` error-handling expression. -/
  | tryOperator (mode : TryMode) (operand : Expr)
  /-- An `await` expression for an asynchronous call. -/
  | awaitOperator (operand : Expr)
  /-- Explicit parentheses around `inner`. -/
  | parenthesized (inner : Expr)
  /-- A Swift type name used in expression position for static calls or initializers. -/
  | typeReference (type : Ty)

/--
The system uses `Argument` to represent one call argument with an optional Swift label.
-/
inductive Argument where
  /-- Pairs an optional external argument `label` with the argument expression `value`. -/
  | mk (label : Option String) (value : Expr)

/--
The system uses `Closure` to represent a Swift closure with a `ClosureHeader` and a `Block` body.
-/
inductive Closure where
  /-- Combines a parameter `header` and a statement `body`. -/
  | mk (header : ClosureHeader) (body : Block)

/--
The system uses `Block` to control whether a statement block prints inline on one line or across multiple indented lines.
-/
inductive Block where
  /-- A single statement printed on the same line as the enclosing braces or case label. -/
  | inline (statement : Stmt)
  /-- Zero or more statements printed on separate indented lines. -/
  | lines (statements : List Stmt)

/--
The system uses `Stmt` to represent one Swift statement inside a function, closure, or control-flow body.
-/
inductive Stmt where
  /-- An expression evaluated as a statement. -/
  | expression (expression : Expr)
  /-- A local `let` or `var` declaration with an optional type annotation and an `initializer`. -/
  | binding (keyword : BindingKeyword) (name : String) (type : Option Ty) (initializer : Expr)
  /-- An assignment `target = value`. -/
  | assignment (target : Expr) (value : Expr)
  /-- A `return value` statement. -/
  | returnStatement (value : Expr)
  /-- A `throw error` statement. -/
  | throwStatement (error : Expr)
  /-- A `break` statement that exits the innermost loop or `switch`. -/
  | breakStatement
  /-- A `continue` statement that jumps to the next iteration of the innermost loop. -/
  | continueStatement
  /-- A `guard condition else { elseBody }` early-exit statement. -/
  | guardStatement (condition : Condition) (elseBody : Block)
  /-- A `switch subject { cases... }` pattern-match statement. -/
  | switchStatement (subject : Expr) (cases : List SwitchCase)
  /-- An `if condition { thenBody } [else { elseBody }]` branch statement. -/
  | ifStatement (condition : Condition) (thenBody : List Stmt) (elseBody : List Stmt)
  /-- A `while condition { body }` loop statement. -/
  | whileStatement (condition : Condition) (body : List Stmt)
  /-- A `defer { body }` scope-exit statement. -/
  | deferStatement (body : Block)
  /-- A `do { body } catch { handler }` error-handling statement. -/
  | doCatch (body : List Stmt) (handler : List Stmt)
  /-- A blank formatting line emitted by the printer and ignored by the interpreter. -/
  | blankLine

/--
The system uses `Condition` to represent the test expression in `if`, `guard`, and `while` statements.
-/
inductive Condition where
  /-- A Boolean expression condition. -/
  | expression (expression : Expr)
  /-- An optional-binding condition `let name = value`. -/
  | optionalBinding (name : String) (value : Expr)
  /-- A pattern-match condition `case pattern = value`. -/
  | patternMatch (pattern : Pattern) (value : Expr)

/--
The system uses `SwitchCase` to represent one `case` branch inside a `switchStatement`.
-/
inductive SwitchCase where
  /-- Matches any pattern in `patterns` and runs `body`. -/
  | mk (patterns : List Pattern) (body : Block)

end

/--
The system uses `.literal .nil` as the default `Inhabited` value for `Expr`.
-/
instance : Inhabited Expr := ⟨.literal .nil⟩
/--
The system uses `.blankLine` as the default `Inhabited` value for `Stmt`.
-/
instance : Inhabited Stmt := ⟨.blankLine⟩
/--
The system uses `.lines []` as the default `Inhabited` value for `Block`.
-/
instance : Inhabited Block := ⟨.lines []⟩
/--
You use this coercion to write a Swift identifier string directly as an `Expr`.
-/
instance : Coe String Expr := ⟨.identifier⟩

/--
The system uses `Parameter` to represent one parameter in a Swift function or initializer signature.
-/
structure Parameter where
  /-- An optional external argument label printed before `name`. -/
  label : Option String := none
  /-- The internal parameter name used in the function body. -/
  name : String
  /-- The Swift parameter type. -/
  type : Ty
  /-- An optional default-value expression printed after `=`. -/
  defaultValue : Option Expr := none
  deriving Inhabited

/--
The system uses `TypeKeyword` to select the Swift declaration keyword for a type or extension.
-/
inductive TypeKeyword where
  /-- The Swift `struct` keyword. -/
  | structKeyword
  /-- The Swift `class` keyword. -/
  | classKeyword
  /-- The Swift `enum` keyword. -/
  | enumKeyword
  /-- The Swift `extension` keyword. -/
  | extensionKeyword
  deriving Inhabited

/--
The system uses `TypeHeader` to represent the signature line of a Swift `struct`, `class`, `enum`, or `extension`.
-/
structure TypeHeader where
  /-- Declaration attributes such as `@usableFromInline`. -/
  attributes : List Attribute := []
  /-- Access and declaration modifiers such as `public`, `final`, or `indirect`. -/
  modifiers : List String := []
  /-- The type declaration keyword. -/
  keyword : TypeKeyword
  /-- The declared type name or extended type name. -/
  name : String
  /-- Generic type parameters in `<...>`. -/
  genericParameters : List GenericParameter := []
  /-- Inherited classes or conformed protocols printed after `:`. -/
  inheritance : List Ty := []
  /-- Additional generic constraints printed in a `where` clause. -/
  whereClause : List Requirement := []
  deriving Inhabited

/--
The system uses `FunctionName` to distinguish a named Swift `func` from an `init` declaration.
-/
inductive FunctionName where
  /-- A named function or method printed as `func name`. -/
  | function (name : String)
  /-- A Swift initializer printed as `init`. -/
  | initializer
  deriving Inhabited

/--
The system uses `FunctionHeader` to represent the signature of a Swift function, method, or initializer.
-/
structure FunctionHeader where
  /-- Declaration attributes such as `@inlinable`. -/
  attributes : List Attribute := []
  /-- Modifiers such as `public`, `static`, `mutating`, or `nonisolated`. -/
  modifiers : List String := []
  /-- The function name or initializer marker. -/
  name : FunctionName
  /-- Generic type parameters in `<...>`. -/
  genericParameters : List GenericParameter := []
  /-- Ordered parameter declarations in `(...)`. -/
  parameters : List Parameter := []
  /-- Whether the signature includes the `async` effect keyword. -/
  isAsync : Bool := false
  /-- The error-throwing effect on the signature. -/
  throws : Throws := .never
  /-- An optional return type printed after `->`. -/
  result : Option Ty := none
  /-- Additional generic constraints printed in a `where` clause. -/
  whereClause : List Requirement := []
  deriving Inhabited

/--
The system uses `StoredProperty` to represent a stored `let` or `var` property declaration inside a Swift type.
-/
structure StoredProperty where
  /-- Declaration attributes on the property. -/
  attributes : List Attribute := []
  /-- Access and storage modifiers such as `public` or `private`. -/
  modifiers : List String := []
  /-- Whether the property uses `let` or `var`. -/
  keyword : BindingKeyword
  /-- The Swift property identifier. -/
  name : String
  /-- An optional explicit property type. -/
  type : Option Ty := none
  /-- An optional default initializer expression. -/
  initializer : Option Expr := none
  deriving Inhabited

/--
The system uses `Decl` to represent one top-level or member declaration in a Swift source file.
-/
inductive Decl where
  /-- An `import path` statement. -/
  | importModule (path : String)
  /-- A single-line `// text` comment. -/
  | comment (text : String)
  /-- A blank formatting line between declarations. -/
  | blankLine
  /-- A `struct`, `class`, `enum`, or `extension` declaration with member declarations. -/
  | type (header : TypeHeader) (members : List Decl)
  /-- A `typealias name = type` declaration with optional modifiers. -/
  | typeAlias (modifiers : List String) (name : String) (type : Ty)
  /-- A stored property declaration. -/
  | storedProperty (property : StoredProperty)
  /-- A function, method, or initializer declaration with its body block. -/
  | function (header : FunctionHeader) (body : Block)
  /-- An enum `case name` with zero or more unlabeled associated-value types. -/
  | enumCase (name : String) (associatedValues : List Ty)
  deriving Inhabited

/--
The system uses `SourceFile` to pair a relative output `path` with the declarations for one generated `.swift` file.
-/
structure SourceFile where
  /-- The file path relative to the target Swift output directory. -/
  path : String
  /-- The top-level declarations printed in order. -/
  declarations : List Decl
  deriving Inhabited

end Swift
