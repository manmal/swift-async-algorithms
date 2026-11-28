import Coverage

namespace Transpiler

def swiftKeywords : List String := [
  "Any", "Self", "Type", "as", "associatedtype", "await", "break", "case", "catch", "class", "continue",
  "default", "defer", "deinit", "do", "else", "enum", "extension", "fallthrough", "false", "fileprivate", "for",
  "func", "guard", "if", "import", "in", "init", "inout", "internal", "is", "let", "nil", "open", "operator",
  "private", "precedencegroup", "protocol", "public", "repeat", "rethrows", "return", "self", "static", "struct",
  "subscript", "super", "switch", "throw", "throws", "true", "try", "typealias", "var", "where", "while"
]

def isIdentifierStart (character : Char) : Bool :=
  character.isAlpha || character == '_'

def isIdentifierPart (character : Char) : Bool :=
  character.isAlphanum || character == '_'

instrumented
def isSwiftIdentifier (name : String) : Bool :=
  match name.toList with
  | [] => false
  | first :: rest => isIdentifierStart first && rest.all isIdentifierPart && !swiftKeywords.contains name

instrumented
def localBase (raw : String) : String :=
  let cleaned := String.ofList (raw.toList.filter isIdentifierPart)
  if isSwiftIdentifier cleaned then cleaned
  else if swiftKeywords.contains cleaned then cleaned ++ "Value"
  else "value"

def freshName (taken : List String) (raw : String) : String :=
  let base := localBase raw
  let candidates := base :: (List.range (taken.length + 1)).map fun number => base ++ toString (number + 2)
  (candidates.find? (!taken.contains ·)).getD base

end Transpiler
