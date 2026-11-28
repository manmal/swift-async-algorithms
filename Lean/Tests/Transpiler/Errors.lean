import Transpiler

namespace Tests.Transpiler.Errors.Subtraction
def decrement (count : Nat) : Nat := count - 1
end Tests.Transpiler.Errors.Subtraction

/--
error: unsupported term `count - 1`
-/
#guard_msgs in
derive_swift Tests.Transpiler.Errors.Subtraction as "SubtractionCore" [decrement]

namespace Tests.Transpiler.Errors.Recursion
def size : List Nat → Nat
  | [] => 0
  | _ :: tail => size tail + 1
end Tests.Transpiler.Errors.Recursion

/--
error: unsupported function Tests.Transpiler.Errors.Recursion.size: recursive functions are not supported
-/
#guard_msgs in
derive_swift Tests.Transpiler.Errors.Recursion as "RecursionCore" [size]

namespace Tests.Transpiler.Errors.Position
def increment (value : Option Nat) : Nat := (match value with | some count => count | none => 0) + 1
end Tests.Transpiler.Errors.Position

/--
error: derive_swift: Tests.Transpiler.Errors.Position.increment: a match occurs outside of a tail position; only a function body, a match arm, an if branch, or a let body can contain it
-/
#guard_msgs in
derive_swift Tests.Transpiler.Errors.Position as "PositionCore" [increment]

namespace Tests.Transpiler.Errors.Mapping
def same (values : List Nat) : List Nat := values.map (fun value => value)
end Tests.Transpiler.Errors.Mapping

/--
error: unsupported term `List.map (fun value => value) values`
-/
#guard_msgs in
derive_swift Tests.Transpiler.Errors.Mapping as "MappingCore" [same]

namespace Tests.Transpiler.Errors.Pattern
structure Pair where
  first : Nat
  second : Nat
def sum (pair : Pair) : Nat :=
  match pair with
  | ⟨first, second⟩ => first + second
end Tests.Transpiler.Errors.Pattern

/--
error: unsupported pattern `{ first := first,
  second := second }`: bind a variable and use field access instead of a structure pattern
-/
#guard_msgs in
derive_swift Tests.Transpiler.Errors.Pattern as "PatternCore" [Pair, sum]

namespace Tests.Transpiler.Errors.Failure
def check (flag : Bool) : Except String Bool := if flag then .ok true else .error "no"
end Tests.Transpiler.Errors.Failure

/--
error: derive_swift: Tests.Transpiler.Errors.Failure.check: Except needs a type parameter or Empty as the error type, because Swift Result needs an Error type
-/
#guard_msgs in
derive_swift Tests.Transpiler.Errors.Failure as "FailureCore" [check]

namespace Tests.Transpiler.Errors.Equality
def same (first : Option Nat) (second : Option Nat) : Bool := first == second
end Tests.Transpiler.Errors.Equality

/--
error: unsupported equality `first == second`: == is supported only on Nat, Bool, and String
-/
#guard_msgs in
derive_swift Tests.Transpiler.Errors.Equality as "EqualityCore" [same]

namespace Tests.Transpiler.Errors.Literal
def isZero (count : Nat) : Bool :=
  match count with
  | 0 => true
  | _ => false
end Tests.Transpiler.Errors.Literal

/--
error: unsupported pattern `0`: only constructor patterns, variables, and _ are supported
-/
#guard_msgs in
derive_swift Tests.Transpiler.Errors.Literal as "LiteralCore" [isZero]

namespace Tests.Transpiler.Errors.Tree
inductive Tree where
  | leaf
  | node (left : Tree) (right : Tree)
end Tests.Transpiler.Errors.Tree

/--
error: unsupported inductive type Tests.Transpiler.Errors.Tree.Tree: recursive types are not supported
-/
#guard_msgs in
derive_swift Tests.Transpiler.Errors.Tree as "TreeCore" [Tree]

namespace Tests.Transpiler.Errors.Keyword
structure Settings where
  «default» : Nat
end Tests.Transpiler.Errors.Keyword

/--
error: the field name `default` is not a valid Swift identifier
-/
#guard_msgs in
derive_swift Tests.Transpiler.Errors.Keyword as "KeywordCore" [Settings]

namespace Tests.Transpiler.Errors.Proposition
def isZero (count : Nat) : Bool := if count = 0 then true else false
end Tests.Transpiler.Errors.Proposition

/--
error: unsupported condition in `if count = 0 then true else false`: the condition of if must be a Bool value
-/
#guard_msgs in
derive_swift Tests.Transpiler.Errors.Proposition as "PropositionCore" [isZero]

namespace Tests.Transpiler.Errors.Instance
def first {Element : Type} [Inhabited Element] (elements : List Element) : Element := elements.headD default
end Tests.Transpiler.Errors.Instance

/--
error: unsupported function Tests.Transpiler.Errors.Instance.first: every argument after the type parameters must be explicit
-/
#guard_msgs in
derive_swift Tests.Transpiler.Errors.Instance as "InstanceCore" [first]

namespace Tests.Transpiler.Errors.Unlisted
def identity (count : Nat) : Nat := count
end Tests.Transpiler.Errors.Unlisted

/--
error: the manual function Tests.Transpiler.Errors.Unlisted.other is not in the list of declarations
-/
#guard_msgs in
derive_swift Tests.Transpiler.Errors.Unlisted as "UnlistedCore" [identity] manual [other]

derive_swift Tests.Transpiler.Errors.Unlisted as "UnlistedCore" [identity] manual [identity]

/--
error: the validation theorem Tests.Transpiler.Errors.Unlisted.identity.swift_validation does not exist; prove it before certify_swift
-/
#guard_msgs in
certify_swift Tests.Transpiler.Errors.Unlisted

/--
error: certify_swift: Tests.Transpiler.Errors.Missing is not a derived component
-/
#guard_msgs in
certify_swift Tests.Transpiler.Errors.Missing

namespace Tests.Transpiler.Errors.Text
def size (text : String) : Nat := text.length
end Tests.Transpiler.Errors.Text

/--
error: unsupported term `text.length`
-/
#guard_msgs in
derive_swift Tests.Transpiler.Errors.Text as "TextCore" [size]
