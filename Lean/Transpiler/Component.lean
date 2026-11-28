import Coverage
import Swift.Printer
import Transpiler.Encode

open Swift

namespace Transpiler

structure CertifiedFunction where
  declaration : Decl
  validation : Decl → Prop
  proof : validation declaration

structure Component where
  name : String
  genericParameters : List GenericParameter
  types : List Decl
  functions : List CertifiedFunction
  conformances : List Decl

instrumented
def separated : List Decl → List Decl
  | [] => []
  | [declaration] => [declaration]
  | declaration :: rest => declaration :: .blankLine :: separated rest

def Component.declaration (component : Component) : Decl :=
  .type { keyword := .enumKeyword, name := component.name, genericParameters := component.genericParameters }
    (separated (component.types ++ component.functions.map (·.declaration)))

def Component.declarations (component : Component) : List Decl :=
  component.declaration :: component.conformances.flatMap fun conformance => [.blankLine, conformance]

def Component.sourceFile (component : Component) (path : String) : SourceFile :=
  { path, declarations := component.declarations }

def Component.print (component : Component) : String :=
  Decl.printLines 0 component.declarations

end Transpiler
