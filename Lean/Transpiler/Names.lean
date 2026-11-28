import Coverage

/-!
# Swift Identifier Validation and Fresh Naming

In this file, we define Swift keyword checks, identifier validation, and collision-free local name generation.
During reification, `Transpiler.Reify` rejects invalid declaration, field, case, and type-parameter names with `isSwiftIdentifier`, and it sanitizes local variables with `freshName`.

Main definitions:
- `swiftKeywords`: reserved Swift keywords that cannot serve as unescaped identifiers.
- `isSwiftIdentifier`: checks whether a string is a valid non-keyword Swift identifier.
- `localBase` and `freshName`: clean a Lean binder name and pick an unused Swift local name.
-/

namespace Transpiler

/--
The transpiler treats every word in `swiftKeywords` as a reserved Swift keyword that cannot serve as a plain identifier.
-/
def swiftKeywords : List String := [
  "Any", "Self", "Type", "as", "associatedtype", "await", "break", "case", "catch", "class", "continue",
  "default", "defer", "deinit", "do", "else", "enum", "extension", "fallthrough", "false", "fileprivate", "for",
  "func", "guard", "if", "import", "in", "init", "inout", "internal", "is", "let", "nil", "open", "operator",
  "private", "precedencegroup", "protocol", "public", "repeat", "rethrows", "return", "self", "static", "struct",
  "subscript", "super", "switch", "throw", "throws", "true", "try", "typealias", "var", "where", "while"
]

/--
The transpiler calls `isIdentifierStart` to check whether a character is a letter or underscore allowed at the start of a Swift identifier.
-/
def isIdentifierStart (character : Char) : Bool :=
  character.isAlpha || character == '_'

/--
The transpiler calls `isIdentifierPart` to check whether a character is alphanumeric or an underscore allowed after the start of a Swift identifier.
-/
def isIdentifierPart (character : Char) : Bool :=
  character.isAlphanum || character == '_'

instrumented
/--
The transpiler calls `isSwiftIdentifier` to verify that `name` is non-empty, starts with a valid character, contains only identifier characters, and is not in `swiftKeywords`.
-/
def isSwiftIdentifier (name : String) : Bool :=
  match name.toList with
  | [] => false
  | first :: rest => isIdentifierStart first && rest.all isIdentifierPart && !swiftKeywords.contains name

instrumented
/--
The transpiler calls `localBase` to sanitize a Lean binder name into a valid Swift local base name.

If the stripped text is a Swift keyword, the transpiler appends `"Value"`.
If the stripped text is empty or starts with a digit, the transpiler falls back to `"value"`.
-/
def localBase (raw : String) : String :=
  let cleaned := String.ofList (raw.toList.filter isIdentifierPart)
  if isSwiftIdentifier cleaned then cleaned
  else if swiftKeywords.contains cleaned then cleaned ++ "Value"
  else "value"

/--
The transpiler calls `freshName` to pick the first unused local name in `base`, `base2`, `base3`, and so on outside `taken`.
-/
def freshName (taken : List String) (raw : String) : String :=
  let base := localBase raw
  let candidates := base :: (List.range (taken.length + 1)).map fun number => base ++ toString (number + 2)
  (candidates.find? (!taken.contains ·)).getD base

end Transpiler
