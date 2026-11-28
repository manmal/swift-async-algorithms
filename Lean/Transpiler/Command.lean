import Lean
import Transpiler.Component
import Transpiler.Quote
import Transpiler.Reify
import Transpiler.Tactic
import Transpiler.Translate

/-!
# Transpiler Commands (`derive_swift` and `certify_swift`)

In this file, we define the `derive_swift` and `certify_swift` commands that drive reification, translation, proof generation, and certification.
Together with `Transpiler.Component`, these commands enforce the rule "no proof, no Swift".
For every derived function, `derive_swift` builds a `swiftValidation` proposition and proves `<fn>.swift_validation` with `swift_validation`, unless the caller lists the function under `manual [...]`.
When any function is manual, `derive_swift` omits `swiftComponent` until the author proves `<fn>.swift_validation` and calls `certify_swift`, which checks every proof before it builds `swiftComponent`.

Main definitions:
- `reifyComponent`: reifies an ordered list of Lean structures, inductive types, and functions under one namespace.
- `encodeInstance`, `validationProposition`, and `certify`: generate `Encode` instances, validation statements, and the certified `Transpiler.Component`.
- `deriveSwift` and `certifySwift`: custom command syntax and elaborators.
-/

open Lean Elab Command Meta

namespace Transpiler

/--
The command elaborator uses `DeclarationKind` to classify each requested Lean name as a structure, non-structure inductive, or function definition.
-/
inductive DeclarationKind where
  /-- A Lean `structure` declaration. -/
  | structureType
  /-- A non-structure Lean `inductive` declaration. -/
  | inductiveType
  /-- A Lean `def` function declaration. -/
  | function

/--
The command elaborator calls `declarationKind` to inspect `name` in the environment and reject unknown or unsupported declaration forms.
-/
def declarationKind (name : Name) : MetaM DeclarationKind := do
  match (← getEnv).find? name with
  | some (.inductInfo _) =>
    return if isStructure (← getEnv) name then .structureType else .inductiveType
  | some (.defnInfo _) => return .function
  | some _ => throwError "{name} is not a structure, an inductive type, or a definition"
  | none => throwError "unknown declaration {name}"

/--
The command elaborator calls `typeParameterNames` to read and validate the leading `Type` parameter names of `name`.
-/
def typeParameterNames (name : Name) : MetaM (List String) := do
  let information ← getConstInfo name
  let explicit := !(← declarationKind name) matches .function
  let count ← typeParameterCount information.type explicit
  forallBoundedTelescope information.type (some count) fun freeVariables _ =>
    freeVariables.toList.mapM fun freeVariable => do
      let name := (← freeVariable.fvarId!.getDecl).userName.eraseMacroScopes.toString
      requireIdentifier name "type parameter"
      return name

/--
The command elaborator calls `reifyComponent` to reify all listed declarations in `namespaceName` in order.

The component adopts the generic parameter list of the declaration with the largest leading type-parameter count.
Later declarations in `names` can reference earlier types and functions recorded in `Known`.
-/
def reifyComponent (namespaceName : Name) (swiftName : String) (names : List Name) :
    MetaM (ComponentTerm × Known) := do
  requireIdentifier swiftName "component"
  let mut parameterNames : List String := []
  for name in names do
    let candidate ← typeParameterNames name
    if candidate.length > parameterNames.length then
      parameterNames := candidate
  let mut known : Known := { namespaceName, swiftName, parameterNames }
  let mut declarations := #[]
  for name in names do
    match ← declarationKind name with
    | .structureType =>
      let (declaration, own) ← reifyStructure known name
      known := { known with types := known.types ++ [own] }
      declarations := declarations.push declaration
    | .inductiveType =>
      let (declaration, own) ← reifyInductive known name
      known := { known with types := known.types ++ [own] }
      declarations := declarations.push declaration
    | .function =>
      let (function, own) ← reifyFunction known name
      known := { known with functions := known.functions ++ [own] }
      declarations := declarations.push (.function function)
  return ({ swiftName, parameters := parameterNames, declarations := declarations.toList }, known)

/--
The command elaborator calls `addData` to register and compile a quoted definition with `.abbrev` reducibility hints so `swift_validation` can unfold it directly.
-/
def addData (name : Name) (type : Expr) (value : Expr) : CoreM Unit :=
  addAndCompile (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })

/--
The command elaborator calls `elaborateSource` to parse and elaborate a generated Lean command string in the current environment.
-/
def elaborateSource (source : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command source with
  | .ok syntaxTree => elabCommand syntaxTree
  | .error message => throwError "derive_swift: cannot parse the generated command{indentD source}\n{message}"

/--
The command elaborator calls `quoted` to format a Lean `String` as an escaped Lean string literal for generated command text.
-/
def quoted (text : String) : String :=
  (repr text).pretty

/--
The command elaborator calls `encodeInstance` to generate and register a `Transpiler.Encode` instance for a derived structure or inductive type.

Structures encode to `Swift.Value.record` in field declaration order.
Inductive types encode each constructor to `Swift.Value.enumCase` with encoded payload fields, or eliminate vacuously if the type has zero constructors.
-/
def encodeInstance (known : Known) (own : OwnType) : CommandElabM Unit := do
  let parameters := known.parameterNames.take own.arity
  let binders := String.join (parameters.map fun parameter => s!"\{{parameter} : Type} ") ++
    String.join (parameters.map fun parameter => s!"[Transpiler.Encode {parameter}] ")
  let typeApplication := " ".intercalate (own.leanName.toString :: parameters)
  let header := s!"instance {(own.leanName ++ `instEncode).toString} {binders}: Transpiler.Encode ({typeApplication}) :="
  let environment ← getEnv
  if own.isStructure then
    let fields := (getStructureFields environment own.leanName).toList.map fun field =>
      s!"({quoted (lastComponent field)}, Transpiler.encode ({(own.leanName ++ field).toString} value))"
    let binder := if fields.isEmpty then "_" else "value"
    elaborateSource s!"{header} ⟨fun {binder} => Swift.Value.record [{", ".intercalate fields}]⟩"
  else
    let inductiveType ← getConstInfoInduct own.leanName
    if inductiveType.ctors.isEmpty then
      elaborateSource s!"{header} ⟨fun value => nomatch value⟩"
      return
    let alternatives ← inductiveType.ctors.mapM fun constructorName => do
      let constructor ← getConstInfoCtor constructorName
      let arguments := (List.range constructor.numFields).map fun index => s!"argument{index}"
      let encoded := arguments.map fun argument => s!"Transpiler.encode {argument}"
      return s!"| {" ".intercalate (constructorName.toString :: arguments)} => " ++
        s!"Swift.Value.enumCase {quoted (lastComponent constructorName)} [{", ".intercalate encoded}]"
    elaborateSource s!"{header} ⟨fun value => match value with {" ".intercalate alternatives}⟩"

/--
The command elaborator calls `validationProposition` to construct the `Decl → Prop` validation predicate for `function` against `program`.

For every choice of type parameters, `Encode` instances, and arguments, the proposition asserts that `Swift.denoteFunction program declaration` on encoded arguments equals `.completed (encode (function ...))`.
-/
def validationProposition (function : OwnFunction) (program : Name) : MetaM Expr := do
  let information ← getConstInfo function.leanName
  withLocalDeclD `declaration (mkConst ``Swift.Decl) fun declaration => do
    let proposition ← forallBoundedTelescope information.type (some function.typeArity) fun typeVariables rest => do
      let instanceDeclarations := typeVariables.map fun typeVariable =>
        (`encoding, BinderInfo.instImplicit, fun _ => pure (mkApp (mkConst ``Transpiler.Encode) typeVariable))
      withLocalDecls instanceDeclarations fun instances => do
        forallTelescope rest fun arguments result => do
          let _ := result
          let encodedArguments ← arguments.toList.mapM fun argument => mkAppM ``Transpiler.Encode.encode #[argument]
          let argumentList ← mkListLit (mkConst ``Swift.Value) encodedArguments
          let lhs := mkApp3 (mkConst ``Swift.denoteFunction) (mkConst program) declaration argumentList
          let encodedResult ← mkAppM ``Transpiler.Encode.encode
            #[mkAppN (mkConst function.leanName) (typeVariables ++ arguments)]
          let rhs := mkApp2 (mkConst ``Swift.Outcome.completed) (mkConst ``Swift.Value) encodedResult
          mkForallFVars (typeVariables ++ instances ++ arguments) (← mkEq lhs rhs)
    mkLambdaFVars #[declaration] proposition

/--
The command elaborator calls `foreignCallees` to find every already-derived foreign function constant referenced by `name`.
-/
def foreignCallees (name : Name) : MetaM (List (ComponentEntry × FunctionEntry)) := do
  let environment ← getEnv
  let used := (← getConstInfo name).value!.getUsedConstants
  return used.toList.filterMap (findForeignFunction? environment)

/--
The command elaborator calls `certify` to verify that every function in `entry` has a `<fn>.swift_validation` theorem and then define `<namespace>.swiftComponent`.
-/
def certify (entry : ComponentEntry) : CommandElabM Unit := do
  let namespaceName := entry.namespaceName
  let types := entry.types.map fun type => (type.leanName ++ `swiftDeclaration).toString
  let functions ← entry.functions.mapM fun function => do
    unless (← getEnv).contains (function.leanName ++ `swift_validation) do
      throwError "the validation theorem {function.leanName ++ `swift_validation} does not exist; prove it before certify_swift"
    return s!"\{ declaration := {(function.leanName ++ `swiftDeclaration).toString}, " ++
      s!"validation := {(function.leanName ++ `swiftValidation).toString}, " ++
      s!"proof := {(function.leanName ++ `swift_validation).toString} }"
  elaborateSource (s!"def {(namespaceName ++ `swiftComponent).toString} : Transpiler.Component := " ++
    s!"\{ name := {quoted entry.swiftName}, " ++
    s!"genericParameters := {(namespaceName ++ `swiftGenericParameters).toString}, " ++
    s!"types := [{", ".intercalate types}], functions := [{", ".intercalate functions}], " ++
    s!"conformances := {(namespaceName ++ `swiftConformances).toString} }")

/--
You write `derive_swift Namespace as "SwiftCore" [Type1, ..., fn1, ...] [manual [fn]]` to derive Swift declarations, `Encode` instances, and validation proofs for one component.
-/
syntax (name := deriveSwift) "derive_swift " ident " as " str " [" ident,* "]"
  (" manual " "[" ident,* "]")? : command

/--
You write `certify_swift Namespace` after manual `swift_validation` proofs to assemble the proof-carrying `Namespace.swiftComponent`.
-/
syntax (name := certifySwift) "certify_swift " ident : command

/--
The command elaborator runs `elaborateDeriveSwift` on `derive_swift` to reify, translate, generate `Encode` instances and validation proofs, and register the component.
If no function is manual, the elaborator certifies the component right away.
-/
@[command_elab deriveSwift]
def elaborateDeriveSwift : CommandElab := fun syntaxTree => do
  match syntaxTree with
  | `(command| derive_swift $namespaceIdent as $swiftNameLiteral [$declarationIdents,*]
      $[manual [$manualIdents?,*]]?) =>
    let namespaceName := namespaceIdent.getId
    let swiftName := swiftNameLiteral.getString
    let names := declarationIdents.getElems.toList.map fun ident => namespaceName ++ ident.getId
    let manualNames := match manualIdents? with
      | some idents => idents.getElems.toList.map fun (ident : Ident) => namespaceName ++ ident.getId
      | none => []
    for manualName in manualNames do
      unless names.contains manualName do
        throwError "the manual function {manualName} is not in the list of declarations"
    let (component, known) ← liftTermElabM (reifyComponent namespaceName swiftName names)
    let context := component.context
    let swiftDeclarations ← (component.declarations.zip names).mapM fun (declaration, name) =>
      match declaration.toSwift context with
      | .ok swiftDeclaration => pure swiftDeclaration
      | .error message => throwError "derive_swift: {name}: {message}"
    liftTermElabM do
      addData (namespaceName ++ `swiftComponentTerm) (mkConst ``Transpiler.ComponentTerm) (toExpr component)
      addData (namespaceName ++ `swiftGenericParameters) (mkApp (mkConst ``List [0]) (mkConst ``Swift.GenericParameter))
        (toExpr component.genericParameters)
      addData (namespaceName ++ `swiftConformances) (mkApp (mkConst ``List [0]) (mkConst ``Swift.Decl))
        (toExpr component.sendableExtensions)
    let mut earlierFunctions : Array (String × Name) := #[]
    let mut typeIndex := 0
    let mut functionIndex := 0
    for declaration in component.declarations, swiftDeclaration in swiftDeclarations do
      match declaration with
      | .function _ =>
        let own := known.functions[functionIndex]!
        functionIndex := functionIndex + 1
        let program := own.leanName ++ `swiftProgram
        liftTermElabM do
          addData (own.leanName ++ `swiftDeclaration) (mkConst ``Swift.Decl) (toExpr swiftDeclaration)
        let foreign ← liftTermElabM (foreignCallees own.leanName)
        let entries := earlierFunctions.toList ++ foreign.map fun (component, function) =>
          (component.swiftName ++ "." ++ function.swiftName, function.leanName ++ `swiftDenotation)
        let pairs := entries.map fun (key, denotation) => s!"({quoted key}, {denotation.toString})"
        let declarationName := (own.leanName ++ `swiftDeclaration).toString
        elaborateSource s!"def {program.toString} : Swift.Program := \{ functions := [{", ".intercalate pairs}] }"
        elaborateSource (s!"def {(own.leanName ++ `swiftDenotation).toString} : " ++
          s!"List Swift.Value → Swift.Outcome Swift.Value := Swift.denoteFunction {program.toString} {declarationName}")
        let validationName := own.leanName ++ `swiftValidation
        liftTermElabM do
          let proposition ← validationProposition own program
          let validationType ← mkArrow (mkConst ``Swift.Decl) (mkSort .zero)
          let declaration : DefinitionVal := { name := validationName, levelParams := [], type := validationType, value := proposition, hints := .abbrev, safety := .safe }
          addDecl (.defnDecl declaration)
        unless manualNames.contains own.leanName do
          elaborateSource (s!"theorem {(own.leanName ++ `swift_validation).toString} : " ++
            s!"{validationName.toString} {declarationName} := by swift_validation")
        earlierFunctions := earlierFunctions.push (own.swiftName, own.leanName ++ `swiftDenotation)
      | _ =>
        let own := known.types[typeIndex]!
        typeIndex := typeIndex + 1
        liftTermElabM do
          addData (own.leanName ++ `swiftDeclaration) (mkConst ``Swift.Decl) (toExpr swiftDeclaration)
        encodeInstance known own
    let entry : ComponentEntry := {
      namespaceName, swiftName, arity := component.parameters.length
      types := known.types.map fun own => { leanName := own.leanName, swiftName := own.swiftName, arity := own.arity }
      functions := known.functions.map fun own =>
        { leanName := own.leanName, swiftName := own.swiftName, typeArity := own.typeArity,
          explicitArity := own.explicitArity }
    }
    modifyEnv (componentExtension.addEntry · entry)
    if manualNames.isEmpty then
      certify entry
  | _ => throwUnsupportedSyntax

/--
The command elaborator runs `elaborateCertifySwift` on `certify_swift` to look up the registered component and invoke `certify`.
-/
@[command_elab certifySwift]
def elaborateCertifySwift : CommandElab := fun syntaxTree => do
  match syntaxTree with
  | `(command| certify_swift $namespaceIdent) =>
    match findComponent? (← getEnv) namespaceIdent.getId with
    | some entry => certify entry
    | none => throwError "certify_swift: {namespaceIdent.getId} is not a derived component"
  | _ => throwUnsupportedSyntax

end Transpiler
