/-!
# Transpiler Intermediate Representation

In this file, we define the typed intermediate representation (IR) between Lean kernel terms and `Swift.Syntax`.
The reifier in `Transpiler.Reify` extracts Lean structures, enumerations, and functions into `ComponentTerm`.
The translator in `Transpiler.Translate` then lowers `ComponentTerm` into `Swift.Decl` values with zero Lean compiler dependencies.

Main definitions:
- `TypeTerm`, `PatternTerm`, `BinaryOperator`, and `Callee`: intermediate types, patterns, operators, and call targets.
- `Term` and `Alternative`: intermediate expressions and pattern-match arms.
- `FieldTerm`, `CaseTerm`, `FunctionTerm`, `DeclarationTerm`, and `ComponentTerm`: intermediate component declarations.
-/

namespace Transpiler

/--
The transpiler uses `TypeTerm` to represent one type in the transpilable Lean subset before translation to `Swift.Ty`.
-/
inductive TypeTerm where
  /-- Lean `Bool` (Swift `Bool`). -/
  | boolean
  /-- Lean `Nat` (Swift `Int`). -/
  | natural
  /-- Lean `String` (Swift `String`). -/
  | string
  /-- Lean `Unit` or `PUnit` (Swift `Void`). -/
  | unit
  /-- Lean `Empty` (Swift `Never`). -/
  | empty
  /-- Lean `Option wrapped` (Swift `wrapped?`). -/
  | option (wrapped : TypeTerm)
  /-- Lean `first × second` (Swift `(first, second)`). -/
  | pair (first : TypeTerm) (second : TypeTerm)
  /-- Lean `List element` (Swift `[element]`). -/
  | list (element : TypeTerm)
  /-- Lean `Except failure success` (Swift `Result<success, failure>`). -/
  | except (failure : TypeTerm) (success : TypeTerm)
  /-- One generic type parameter `name` of the enclosing component. -/
  | parameter (name : String)
  /-- A type `name` declared in the current component with type `arguments`. -/
  | component (name : String) (arguments : List TypeTerm)
  /-- A type `name` imported from another derived component `owner` with type `arguments`. -/
  | foreign (owner : String) (name : String) (arguments : List TypeTerm)
  deriving Inhabited, Repr, BEq

/--
The transpiler uses `PatternTerm` to represent one Lean match pattern before translation to Swift `switch` or list-`if` statements.
-/
inductive PatternTerm where
  /-- A pattern variable bound to Swift local `name`. -/
  | binding (name : String)
  /-- A wildcard pattern `_` (also used for `Unit.unit` and unused pattern binders). -/
  | wildcard
  /-- An enumeration constructor pattern `.name(payload...)`. -/
  | enumCase (name : String) (payload : List PatternTerm)
  /-- A pair pattern `(first, second)`. -/
  | pair (first : PatternTerm) (second : PatternTerm)
  /-- A Boolean constant pattern `true` or `false`. -/
  | boolean (value : Bool)
  /-- The empty list pattern `[]`. -/
  | nil
  /-- The non-empty list pattern `head :: tail`. -/
  | cons (head : PatternTerm) (tail : PatternTerm)
  deriving Inhabited, Repr, BEq

/--
The transpiler uses `BinaryOperator` to list the five binary operations supported by the transpilable Lean subset.
-/
inductive BinaryOperator where
  /-- Boolean conjunction (`&&`). -/
  | and
  /-- Boolean disjunction (`||`). -/
  | or
  /-- Value equality (`==`) on `Nat`, `Bool`, or `String`. -/
  | equal
  /-- Natural-number addition (`+`). -/
  | add
  /-- List concatenation (`++`, translated to Swift array `+`). -/
  | append
  deriving Inhabited, Repr, BEq

/--
The transpiler uses `Callee` to distinguish calls to helpers in the same component from static calls to another derived component.
-/
inductive Callee where
  /-- A helper function `name` defined earlier in the same component. -/
  | own (name : String)
  /-- A static function `name` on another derived component `owner` with explicit `arguments`. -/
  | foreign (owner : String) (arguments : List TypeTerm) (name : String)
  deriving Inhabited, Repr, BEq

mutual

/--
The transpiler uses `Term` to represent a reified Lean expression in the transpilable subset.
-/
inductive Term where
  /-- A reference to a function parameter, `let` binding, pattern variable, or `filter` element. -/
  | reference (name : String)
  /-- A Boolean literal. -/
  | boolean (value : Bool)
  /-- A non-negative integer literal. -/
  | natural (value : Nat)
  /-- A string literal. -/
  | string (value : String)
  /-- The `Unit.unit` value. -/
  | unit
  /-- An enumeration case constructor application `.name(payload...)`. -/
  | enumCase (name : String) (payload : List Term)
  /-- A pair constructor `(first, second)`. -/
  | pair (first : Term) (second : Term)
  /-- The empty list `[]`. -/
  | nil
  /-- A list cons `head :: tail`. -/
  | cons (head : Term) (tail : Term)
  /-- A structure literal `type(field: value, ...)`. -/
  | structure (type : TypeTerm) (fields : List (String × Term))
  /-- A structure field projection `base.name`. -/
  | field (base : Term) (name : String)
  /-- The first projection `pair.1` (Swift `.0`). -/
  | first (pair : Term)
  /-- The second projection `pair.2` (Swift `.1`). -/
  | second (pair : Term)
  /-- Boolean negation `!operand`. -/
  | not (operand : Term)
  /-- A supported binary operator application. -/
  | binary (operator : BinaryOperator) (lhs : Term) (rhs : Term)
  /-- A `List.filter` call with closure parameter `name`, Boolean `condition`, and input `list`. -/
  | filter (name : String) (condition : Term) (list : Term)
  /-- A `List.isEmpty` query (Swift `.isEmpty`). -/
  | isEmpty (list : Term)
  /-- A `List.length` query (Swift `.count`). -/
  | length (list : Term)
  /-- A call to an earlier helper in the same component or a foreign derived component. -/
  | call (callee : Callee) (arguments : List Term)
  /-- A pattern match over `discriminants` with ordered `alternatives` (tail position only). -/
  | matchTerm (discriminants : List Term) (alternatives : List Alternative)
  /-- A Boolean `if condition then thenBranch else elseBranch` expression (tail position only). -/
  | ifThenElse (condition : Term) (thenBranch : Term) (elseBranch : Term)
  /-- A local `let name : type := value; body` binding (tail position only). -/
  | letTerm (name : String) (type : TypeTerm) (value : Term) (body : Term)

/--
The transpiler uses `Alternative` to pair one list of `patterns` with the branch `body` inside a `matchTerm`.
-/
inductive Alternative where
  /-- Pairs one pattern per discriminant with the branch result `body`. -/
  | mk (patterns : List PatternTerm) (body : Term)

end

/--
The transpiler uses `.unit` as the default `Inhabited` value for `Term`.
-/
instance : Inhabited Term := ⟨.unit⟩

/--
The transpiler uses `FieldTerm` to describe one stored field of a reified Lean structure.
-/
structure FieldTerm where
  /-- The Swift property name. -/
  name : String
  /-- The reified field type. -/
  type : TypeTerm
  /-- An optional reified default value expression from the Lean structure declaration. -/
  defaultValue : Option Term := none
  deriving Inhabited

/--
The transpiler uses `CaseTerm` to describe one constructor of a reified Lean inductive type.
-/
structure CaseTerm where
  /-- The Swift enum case name. -/
  name : String
  /-- The ordered types of associated values for this case. -/
  payload : List TypeTerm
  deriving Inhabited

/--
The transpiler uses `FunctionTerm` to describe one reified pure Lean function before translation to a Swift `static func`.
-/
structure FunctionTerm where
  /-- The Swift function name. -/
  name : String
  /-- Ordered `(parameterName, parameterType)` pairs after the component's implicit type parameters. -/
  parameters : List (String × TypeTerm)
  /-- The reified return type. -/
  result : TypeTerm
  /-- The reified function body expression. -/
  body : Term
  deriving Inhabited

/--
The transpiler uses `DeclarationTerm` to represent one reified structure, enumeration, or function inside a component.
-/
inductive DeclarationTerm where
  /-- A Lean structure translated to a nested Swift `struct`. -/
  | structure (name : String) (fields : List FieldTerm)
  /-- A Lean non-recursive inductive type translated to a nested Swift `enum`. -/
  | enumeration (name : String) (cases : List CaseTerm)
  /-- A Lean function translated to a `static func`. -/
  | function (function : FunctionTerm)
  deriving Inhabited

/--
The transpiler uses `ComponentTerm` to hold the full intermediate representation of one derived Swift namespace `enum`.
-/
structure ComponentTerm where
  /-- The Swift namespace enum name (for example `"AsyncMutexCore"`). -/
  swiftName : String
  /-- The component's generic type parameter names in declaration order. -/
  parameters : List String
  /-- Ordered types and functions declared inside the component. -/
  declarations : List DeclarationTerm
  deriving Inhabited

end Transpiler
