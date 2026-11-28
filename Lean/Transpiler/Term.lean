namespace Transpiler

inductive TypeTerm where
  | boolean
  | natural
  | string
  | unit
  | empty
  | option (wrapped : TypeTerm)
  | pair (first : TypeTerm) (second : TypeTerm)
  | list (element : TypeTerm)
  | except (failure : TypeTerm) (success : TypeTerm)
  | parameter (name : String)
  | component (name : String) (arguments : List TypeTerm)
  | foreign (owner : String) (name : String) (arguments : List TypeTerm)
  deriving Inhabited, Repr, BEq

inductive PatternTerm where
  | binding (name : String)
  | wildcard
  | enumCase (name : String) (payload : List PatternTerm)
  | pair (first : PatternTerm) (second : PatternTerm)
  | boolean (value : Bool)
  | nil
  | cons (head : PatternTerm) (tail : PatternTerm)
  deriving Inhabited, Repr, BEq

inductive BinaryOperator where
  | and
  | or
  | equal
  | add
  | append
  deriving Inhabited, Repr, BEq

inductive Callee where
  | own (name : String)
  | foreign (owner : String) (arguments : List TypeTerm) (name : String)
  deriving Inhabited, Repr, BEq

mutual

inductive Term where
  | reference (name : String)
  | boolean (value : Bool)
  | natural (value : Nat)
  | string (value : String)
  | unit
  | enumCase (name : String) (payload : List Term)
  | pair (first : Term) (second : Term)
  | nil
  | cons (head : Term) (tail : Term)
  | structure (type : TypeTerm) (fields : List (String × Term))
  | field (base : Term) (name : String)
  | first (pair : Term)
  | second (pair : Term)
  | not (operand : Term)
  | binary (operator : BinaryOperator) (lhs : Term) (rhs : Term)
  | filter (name : String) (condition : Term) (list : Term)
  | isEmpty (list : Term)
  | length (list : Term)
  | call (callee : Callee) (arguments : List Term)
  | matchTerm (discriminants : List Term) (alternatives : List Alternative)
  | ifThenElse (condition : Term) (thenBranch : Term) (elseBranch : Term)
  | letTerm (name : String) (type : TypeTerm) (value : Term) (body : Term)

inductive Alternative where
  | mk (patterns : List PatternTerm) (body : Term)

end

instance : Inhabited Term := ⟨.unit⟩

structure FieldTerm where
  name : String
  type : TypeTerm
  defaultValue : Option Term := none
  deriving Inhabited

structure CaseTerm where
  name : String
  payload : List TypeTerm
  deriving Inhabited

structure FunctionTerm where
  name : String
  parameters : List (String × TypeTerm)
  result : TypeTerm
  body : Term
  deriving Inhabited

inductive DeclarationTerm where
  | structure (name : String) (fields : List FieldTerm)
  | enumeration (name : String) (cases : List CaseTerm)
  | function (function : FunctionTerm)
  deriving Inhabited

structure ComponentTerm where
  swiftName : String
  parameters : List String
  declarations : List DeclarationTerm
  deriving Inhabited

end Transpiler
