namespace Swift

mutual

inductive Ty where
  | named (name : String) (arguments : List Ty)
  | member (base : Ty) (name : String)
  | optional (wrapped : Ty)
  | array (element : Ty)
  | tuple (elements : List Ty)
  | function (parameters : List Ty) (isAsync : Bool) (throwing : Throws) (result : Ty)
  | existential (constraint : Ty)
  | isolated (wrapped : Ty)

inductive Throws where
  | never
  | untyped
  | typed (failure : Ty)

end

instance : Inhabited Ty := ⟨.named "Never" []⟩
instance : Inhabited Throws := ⟨.never⟩

instance : Coe String Ty := ⟨fun name => .named name []⟩

structure Attribute where
  name : String
  deriving Inhabited

instance : Coe String Attribute := ⟨fun name => { name := name }⟩

structure GenericParameter where
  name : String
  constraint : Option Ty := none
  deriving Inhabited

instance : Coe String GenericParameter := ⟨fun name => { name := name }⟩

inductive Requirement where
  | conformance (subject : Ty) (constraint : Ty)
  | sameType (subject : Ty) (other : Ty)
  deriving Inhabited

inductive Literal where
  | nil
  | boolean (value : Bool)
  | integer (value : Nat)
  | string (value : String)
  deriving Inhabited

inductive Pattern where
  | enumCase (name : String) (payload : List Pattern)
  | valueBinding (name : String)
  | tuple (elements : List Pattern)
  | wildcard
  | literal (literal : Literal)
  deriving Inhabited

inductive TryMode where
  | propagate
  | force
  deriving Inhabited

inductive BindingKeyword where
  | letKeyword
  | varKeyword
  deriving Inhabited

inductive ClosureHeader where
  | none
  | parameters (names : List String)
  deriving Inhabited

inductive ArgumentLayout where
  | sameLine
  | ownLines
  deriving Inhabited

mutual

inductive Expr where
  | identifier (name : String)
  | member (base : Expr) (name : String)
  | implicitMember (name : String)
  | call (callee : Expr) (arguments : List Argument) (layout : ArgumentLayout)
      (trailingClosure : Option Closure)
  | closure (closure : Closure)
  | literal (literal : Literal)
  | array (elements : List Expr)
  | tuple (elements : List Expr)
  | prefixOperator (operator : String) (operand : Expr)
  | binaryOperator (lhs : Expr) (operator : String) (rhs : Expr)
  | tryOperator (mode : TryMode) (operand : Expr)
  | awaitOperator (operand : Expr)
  | parenthesized (inner : Expr)
  | typeReference (type : Ty)

inductive Argument where
  | mk (label : Option String) (value : Expr)

inductive Closure where
  | mk (header : ClosureHeader) (body : Block)

inductive Block where
  | inline (statement : Stmt)
  | lines (statements : List Stmt)

inductive Stmt where
  | expression (expression : Expr)
  | binding (keyword : BindingKeyword) (name : String) (type : Option Ty) (initializer : Expr)
  | assignment (target : Expr) (value : Expr)
  | returnStatement (value : Expr)
  | throwStatement (error : Expr)
  | breakStatement
  | continueStatement
  | guardStatement (condition : Condition) (elseBody : Block)
  | switchStatement (subject : Expr) (cases : List SwitchCase)
  | ifStatement (condition : Condition) (thenBody : List Stmt) (elseBody : List Stmt)
  | whileStatement (condition : Condition) (body : List Stmt)
  | deferStatement (body : Block)
  | doCatch (body : List Stmt) (handler : List Stmt)
  | blankLine

inductive Condition where
  | expression (expression : Expr)
  | optionalBinding (name : String) (value : Expr)
  | patternMatch (pattern : Pattern) (value : Expr)

inductive SwitchCase where
  | mk (patterns : List Pattern) (body : Block)

end

instance : Inhabited Expr := ⟨.literal .nil⟩
instance : Inhabited Stmt := ⟨.blankLine⟩
instance : Inhabited Block := ⟨.lines []⟩
instance : Coe String Expr := ⟨.identifier⟩

structure Parameter where
  label : Option String := none
  name : String
  type : Ty
  defaultValue : Option Expr := none
  deriving Inhabited

inductive TypeKeyword where
  | structKeyword
  | classKeyword
  | enumKeyword
  | extensionKeyword
  deriving Inhabited

structure TypeHeader where
  attributes : List Attribute := []
  modifiers : List String := []
  keyword : TypeKeyword
  name : String
  genericParameters : List GenericParameter := []
  inheritance : List Ty := []
  whereClause : List Requirement := []
  deriving Inhabited

inductive FunctionName where
  | function (name : String)
  | initializer
  deriving Inhabited

structure FunctionHeader where
  attributes : List Attribute := []
  modifiers : List String := []
  name : FunctionName
  genericParameters : List GenericParameter := []
  parameters : List Parameter := []
  isAsync : Bool := false
  throws : Throws := .never
  result : Option Ty := none
  whereClause : List Requirement := []
  deriving Inhabited

structure StoredProperty where
  attributes : List Attribute := []
  modifiers : List String := []
  keyword : BindingKeyword
  name : String
  type : Option Ty := none
  initializer : Option Expr := none
  deriving Inhabited

inductive Decl where
  | importModule (path : String)
  | comment (text : String)
  | blankLine
  | type (header : TypeHeader) (members : List Decl)
  | typeAlias (modifiers : List String) (name : String) (type : Ty)
  | storedProperty (property : StoredProperty)
  | function (header : FunctionHeader) (body : Block)
  | enumCase (name : String) (associatedValues : List Ty)
  deriving Inhabited

structure SourceFile where
  path : String
  declarations : List Decl
  deriving Inhabited

end Swift
