import Coverage
import Primitives.AsyncIterator.Model
import Swift.Syntax

open Primitives

namespace Swift

inductive Value where
  | boolean (value : Bool)
  | integer (value : Nat)
  | string (value : String)
  | opaque (identifier : Nat)
  | enumCase (name : String) (payload : List Value)
  | tuple (elements : List Value)
  | record (fields : List (String × Value))
  | array (elements : List Value)
  | reference (address : Nat)
  | iterator (identifier : Nat)
  deriving BEq, Repr, Inhabited

namespace Value

def unit : Value :=
  .tuple []

def none : Value :=
  .enumCase "none" []

def some (wrapped : Value) : Value :=
  .enumCase "some" [wrapped]

end Value

inductive Resumption where
  | returning (continuation : Value) (value : Value)
  | throwing (continuation : Value) (error : Value)
  deriving BEq, Repr

inductive Outcome (Result : Type) where
  | completed (result : Result)
  | thrown (error : Value)
  | trapped (message : String)
  | stuck (reason : String)
  deriving BEq, Repr

inductive Flow where
  | next
  | returned (value : Value)
  | broke
  | continued
  deriving BEq, Repr

structure Machine where
  locals : List (String × Value) := []
  heap : Nat → Value := fun _ => .unit
  nextAddress : Nat := 0
  iterators : Nat → AsyncIterator Value Value := fun _ => { script := fun _ => .finished }
  resumptions : List Resumption := []

abbrev Evaluation (Result : Type) :=
  Outcome Result × Machine

abbrev MethodDenotation :=
  Value → List (Option String × Value) → Machine → Evaluation Value

structure Program where
  classes : List (String × Value) := []
  values : List (String × Value) := []
  functions : List (String × (List Value → Outcome Value)) := []
  methods : List (String × MethodDenotation) := []
  loopLimit : Nat := 0

structure Place where
  root : String
  fields : List String

instrumented
def andThen {First Second : Type} (evaluation : Evaluation First)
    (continuation : First → Machine → Evaluation Second) : Evaluation Second :=
  match evaluation with
  | (.completed result, machine) => continuation result machine
  | (.thrown error, machine) => (.thrown error, machine)
  | (.trapped message, machine) => (.trapped message, machine)
  | (.stuck reason, machine) => (.stuck reason, machine)

instrumented
def Expr.place : Expr → Option Place
  | .identifier name => some { root := name, fields := [] }
  | .member base name => base.place.map fun place => { place with fields := place.fields ++ [name] }
  | _ => none

instrumented
def setFirst : List (String × Value) → String → Value → List (String × Value)
  | [], _, _ => []
  | (key, current) :: rest, name, value =>
    if key == name then (key, value) :: rest else (key, current) :: setFirst rest name value

instrumented
def readFields (heap : Nat → Value) : Value → List String → Option Value
  | value, [] => some value
  | .record fields, name :: rest => (fields.lookup name).bind (readFields heap · rest)
  | .reference address, name :: rest =>
    match heap address with
    | .record fields => (fields.lookup name).bind (readFields heap · rest)
    | _ => none
  | _, _ :: _ => none

instrumented
def writeFields (heap : Nat → Value) : Value → List String → Value → Option (Value × (Nat → Value))
  | _, [], value => some (value, heap)
  | .record fields, name :: rest, value =>
    (fields.lookup name).bind fun child =>
      (writeFields heap child rest value).map fun (child, heap) =>
        (.record (setFirst fields name child), heap)
  | .reference address, name :: rest, value =>
    match heap address with
    | .record fields =>
      (fields.lookup name).bind fun child =>
        (writeFields heap child rest value).map fun (child, heap) =>
          (.reference address, fun other =>
            if other = address then .record (setFirst fields name child) else heap other)
    | _ => none
  | _, _ :: _, _ => none

namespace Machine

instrumented
def resolve (machine : Machine) (place : Place) : Place :=
  match machine.locals.lookup place.root with
  | some _ => place
  | none => { root := "self", fields := place.root :: place.fields }

def read (machine : Machine) (place : Place) : Option Value :=
  (machine.locals.lookup (machine.resolve place).root).bind
    (readFields machine.heap · (machine.resolve place).fields)

def write (machine : Machine) (place : Place) (value : Value) : Option Machine :=
  (machine.locals.lookup (machine.resolve place).root).bind fun root =>
    (writeFields machine.heap root (machine.resolve place).fields value).map fun (root, heap) =>
      { machine with locals := setFirst machine.locals (machine.resolve place).root root, heap := heap }

def bind (machine : Machine) (name : String) (value : Value) : Machine :=
  { machine with locals := (name, value) :: machine.locals }

def bindAll (machine : Machine) (bindings : List (String × Value)) : Machine :=
  { machine with locals := bindings ++ machine.locals }

def leaveScope (outer : Machine) (machine : Machine) : Machine :=
  { machine with locals := machine.locals.drop (machine.locals.length - outer.locals.length) }

def resume (machine : Machine) (resumption : Resumption) : Machine :=
  { machine with resumptions := machine.resumptions ++ [resumption] }

end Machine

def withScope {Result : Type} (outer : Machine) (evaluation : Evaluation Result) : Evaluation Result :=
  (evaluation.1, outer.leaveScope evaluation.2)

instrumented
def readPlace (expression : Expr) (machine : Machine) : Evaluation Value :=
  match expression.place.bind machine.read with
  | some value => (.completed value, machine)
  | none => (.stuck "cannot read the place", machine)

instrumented
def store (place : Place) (value : Value) (result : Value) (machine : Machine) : Evaluation Value :=
  match machine.write place value with
  | some machine => (.completed result, machine)
  | none => (.stuck "cannot write the place", machine)

instrumented
def assign (target : Expr) (value : Value) (machine : Machine) : Evaluation Flow :=
  match target, target.place with
  | .identifier "_", _ => (.completed .next, machine)
  | _, some place => andThen (store place value .unit machine) fun _ machine => (.completed .next, machine)
  | _, none => (.stuck "the assignment target is not a place", machine)

instrumented
def Literal.value : Literal → Value
  | .nil => .none
  | .boolean value => .boolean value
  | .integer value => .integer value
  | .string value => .string value

instrumented
def project (heap : Nat → Value) : Value → String → Option Value
  | .record fields, name => fields.lookup name
  | .reference address, name =>
    match heap address with
    | .record fields => fields.lookup name
    | _ => none
  | .tuple elements, "0" => elements[0]?
  | .tuple elements, "1" => elements[1]?
  | .array elements, "isEmpty" => some (.boolean elements.isEmpty)
  | .array elements, "count" => some (.integer elements.length)
  | .array elements, "first" =>
    match elements with
    | [] => some .none
    | first :: _ => some (.some first)
  | _, _ => none

instrumented
def projectMember (value : Value) (name : String) (machine : Machine) : Evaluation Value :=
  match project machine.heap value name with
  | some member => (.completed member, machine)
  | none => (.stuck "the value has no such member", machine)

instrumented
def applyPrefixOperator (operator : String) (operand : Value) : Outcome Value :=
  match operator, operand with
  | "!", .boolean value => .completed (.boolean !value)
  | _, _ => .stuck "unsupported prefix operator"

instrumented
def applyBinaryOperator (operator : String) (lhs rhs : Value) : Outcome Value :=
  match operator, lhs, rhs with
  | "===", .reference lhs, .reference rhs => .completed (.boolean (lhs == rhs))
  | "&&", .boolean lhs, .boolean rhs => .completed (.boolean (lhs && rhs))
  | "||", .boolean lhs, .boolean rhs => .completed (.boolean (lhs || rhs))
  | "==", .boolean lhs, .boolean rhs => .completed (.boolean (lhs == rhs))
  | "==", .integer lhs, .integer rhs => .completed (.boolean (lhs == rhs))
  | "==", .string lhs, .string rhs => .completed (.boolean (lhs == rhs))
  | "+", .integer lhs, .integer rhs => .completed (.integer (lhs + rhs))
  | "+", .array lhs, .array rhs => .completed (.array (lhs ++ rhs))
  | _, _, _ => .stuck "unsupported binary operator"

def allocate (object : Value) (machine : Machine) : Evaluation Value :=
  (.completed (.reference machine.nextAddress),
    { machine with
      heap := fun address => if address = machine.nextAddress then object else machine.heap address
      nextAddress := machine.nextAddress + 1 })

instrumented
def construct (program : Program) (name : String) (machine : Machine) : Evaluation Value :=
  match program.classes.lookup name, program.values.lookup name with
  | some object, _ => allocate object machine
  | none, some value => (.completed value, machine)
  | none, none => (.stuck "unknown function", machine)

instrumented
def callFunction (program : Program) (name : String) (arguments : List Value) (machine : Machine) :
    Evaluation Value :=
  match program.functions.lookup name, name, arguments with
  | some function, _, _ => (function arguments, machine)
  | none, "precondition", [.boolean true, .string _] => (.completed .unit, machine)
  | none, "precondition", [.boolean false, .string message] => (.trapped message, machine)
  | none, "preconditionFailure", [.string message] => (.trapped message, machine)
  | none, "Array", [.array elements] => (.completed (.array elements), machine)
  | none, _, [] => construct program name machine
  | none, _, _ => (.stuck "unsupported function call", machine)

instrumented
def callStatic (program : Program) (type : Ty) (name : String) (arguments : List Value)
    (machine : Machine) : Evaluation Value :=
  match type with
  | .named typeName _ =>
    match program.functions.lookup (typeName ++ "." ++ name) with
    | some function => (function arguments, machine)
    | none => (.stuck "unknown static function", machine)
  | _ => (.stuck "unsupported static function call", machine)

instrumented
def buildRecord : List (Option String × Value) → Option (List (String × Value))
  | [] => some []
  | (some label, value) :: rest => (buildRecord rest).map ((label, value) :: ·)
  | (none, _) :: _ => none

instrumented
def buildInstance (arguments : List (Option String × Value)) (machine : Machine) : Evaluation Value :=
  match buildRecord arguments with
  | some fields => (.completed (.record fields), machine)
  | none => (.stuck "an initializer argument has no label", machine)

instrumented
def instantiate (program : Program) (type : Ty) (arguments : List (Option String × Value)) (machine : Machine) :
    Evaluation Value :=
  match type, arguments with
  | .named name _, [] =>
    match program.classes.lookup name with
    | some object => allocate object machine
    | none => buildInstance [] machine
  | _, _ => buildInstance arguments machine

instrumented
def callNamed (program : Program) (name : String) (arguments : List (Option String × Value)) (machine : Machine) :
    Evaluation Value :=
  match program.methods.lookup name, machine.locals.lookup "self" with
  | some method, some receiver => method receiver arguments machine
  | _, _ => callFunction program name (arguments.map (·.2)) machine

instrumented
def filterValues (test : Value → Outcome Value) : List Value → Outcome (List Value)
  | [] => .completed []
  | element :: rest =>
    match test element with
    | .completed (.boolean selected) =>
      match filterValues test rest with
      | .completed kept => .completed (if selected then element :: kept else kept)
      | .thrown error => .thrown error
      | .trapped message => .trapped message
      | .stuck reason => .stuck reason
    | .completed _ => .stuck "the filter closure did not give a Boolean value"
    | .thrown error => .thrown error
    | .trapped message => .trapped message
    | .stuck reason => .stuck reason

instrumented
def filterArray (test : Value → Outcome Value) (receiver : Value) (machine : Machine) : Evaluation Value :=
  match receiver with
  | .array elements =>
    match filterValues test elements with
    | .completed kept => (.completed (.array kept), machine)
    | .thrown error => (.thrown error, machine)
    | .trapped message => (.trapped message, machine)
    | .stuck reason => (.stuck reason, machine)
  | _ => (.stuck "the filter receiver is not an array", machine)

instrumented
def storeAt (place : Option Place) (value : Value) (result : Value) (machine : Machine) : Evaluation Value :=
  match place with
  | some place => store place value result machine
  | none => (.stuck "the receiver is not a place", machine)

instrumented
instrumented
def advanceIterator (identifier : Nat) (machine : Machine) : Evaluation Value :=
  match (machine.iterators identifier).next with
  | (.element value, advanced) =>
    (.completed (.some value),
      { machine with
        iterators := fun other => if other = identifier then advanced else machine.iterators other })
  | (.finished, advanced) =>
    (.completed .none,
      { machine with
        iterators := fun other => if other = identifier then advanced else machine.iterators other })
  | (.failure error, advanced) =>
    (.thrown error,
      { machine with
        iterators := fun other => if other = identifier then advanced else machine.iterators other })

instrumented
def callMethod (place : Option Place) (receiver : Value) (method : String)
    (arguments : List (Option String × Value)) (machine : Machine) : Evaluation Value :=
  match method, receiver, arguments with
  | "next", .iterator identifier, [] => advanceIterator identifier machine
  | "next", .iterator identifier, [(some "isolation", _)] => advanceIterator identifier machine
  | "insert", .array elements, [(none, value), (some "at", .integer index)] =>
    storeAt place (.array (elements.insertIdx index value)) .unit machine
  | "popLast", .array elements, [] =>
    match elements.getLast? with
    | some last => storeAt place (.array elements.dropLast) (.some last) machine
    | none => (.completed .none, machine)
  | "resume", continuation, [] => (.completed .unit, machine.resume (.returning continuation .unit))
  | "resume", continuation, [(some "returning", value)] =>
    (.completed .unit, machine.resume (.returning continuation value))
  | "resume", continuation, [(some "throwing", error)] =>
    (.completed .unit, machine.resume (.throwing continuation error))
  | "dropFirst", .array elements, [] => (.completed (.array elements.tail), machine)
  | _, _, _ => (.stuck "unsupported method call", machine)

instrumented
def invokeMethod (program : Program) (place : Option Place) (receiver : Value) (method : String)
    (arguments : List (Option String × Value)) (machine : Machine) : Evaluation Value :=
  match receiver, program.methods.lookup method with
  | .reference _, some denotation => denotation receiver arguments machine
  | _, _ => callMethod place receiver method arguments machine

def releaseLock (place : Option Place) (name : String) (result : Value) (outer : Machine) (machine : Machine) :
    Evaluation Value :=
  storeAt place ((machine.locals.lookup name).getD .unit) result (outer.leaveScope machine)

instrumented
def leaveLock (place : Option Place) (name : String) (outer : Machine) (evaluation : Evaluation Flow) :
    Evaluation Value :=
  match evaluation with
  | (.completed (.returned result), machine) => releaseLock place name result outer machine
  | (.completed .next, machine) => releaseLock place name .unit outer machine
  | (.completed _, machine) => (.stuck "break or continue is outside of a loop", outer.leaveScope machine)
  | (.thrown error, machine) =>
    andThen (releaseLock place name .unit outer machine) fun _ machine => (.thrown error, machine)
  | (.trapped message, machine) => (.trapped message, outer.leaveScope machine)
  | (.stuck reason, machine) => (.stuck reason, outer.leaveScope machine)

instrumented
def isReference (address : Nat) : Value → Bool
  | .reference other => other == address
  | _ => false

instrumented
def removeIdentical (place : Option Place) (receiver : Value) (method : String) (other : Value)
    (machine : Machine) : Evaluation Value :=
  match method, receiver, other with
  | "removeAll", .array elements, .reference address =>
    storeAt place (.array (elements.filter (!isReference address ·))) .unit machine
  | _, _, _ => (.stuck "unsupported method call with a trailing closure", machine)

instrumented
mutual

def Pattern.bindings : Pattern → Value → Option (List (String × Value))
  | .valueBinding name, value => some [(name, value)]
  | .enumCase name [], .enumCase valueName _ => if name == valueName then some [] else none
  | .enumCase name (pattern :: rest), .enumCase valueName payload =>
    if name == valueName then Pattern.bindingsAll (pattern :: rest) payload else none
  | .enumCase _ _, _ => none
  | .tuple patterns, .tuple values => Pattern.bindingsAll patterns values
  | .tuple _, _ => none
  | .wildcard, _ => some []
  | .literal (.boolean expected), .boolean actual => if expected == actual then some [] else none
  | .literal _, _ => none

def Pattern.bindingsAll : List Pattern → List Value → Option (List (String × Value))
  | [], [] => some []
  | pattern :: rest, value :: values =>
    (pattern.bindings value).bind fun first => (Pattern.bindingsAll rest values).map (first ++ ·)
  | _, _ => none

end

instrumented
def Pattern.bindingsAny : List Pattern → Value → Option (List (String × Value))
  | [], _ => none
  | pattern :: rest, value =>
    match pattern.bindings value with
    | some bindings => some bindings
    | none => Pattern.bindingsAny rest value

instrumented
def iterate (limit : Nat) (step : Machine → Evaluation Flow) (machine : Machine) : Evaluation Flow :=
  match limit with
  | 0 => (.stuck "the loop limit is too small", machine)
  | limit + 1 =>
    match step machine with
    | (.completed .next, machine) => iterate limit step machine
    | (.completed .continued, machine) => iterate limit step machine
    | (.completed .broke, machine) => (.completed .next, machine)
    | other => other

instrumented
def leaveSwitch (evaluation : Evaluation Flow) : Evaluation Flow :=
  match evaluation with
  | (.completed .broke, machine) => (.completed .next, machine)
  | other => other

instrumented
def leaveGuard (evaluation : Evaluation Flow) : Evaluation Flow :=
  match evaluation with
  | (.completed .next, machine) => (.stuck "the guard body did not exit", machine)
  | other => other

instrumented
mutual

def evalExpr (program : Program) : Expr → Machine → Evaluation Value
  | .identifier name, machine => readPlace (.identifier name) machine
  | .member (.typeReference _) name, machine => (.completed (.enumCase name []), machine)
  | .member base name, machine =>
    andThen (evalExpr program base machine) fun value machine => projectMember value name machine
  | .implicitMember name, machine => (.completed (.enumCase name []), machine)
  | .call callee arguments _ trailingClosure, machine =>
    match callee, trailingClosure with
    | .implicitMember name, none =>
      andThen (evalArguments program arguments machine) fun values machine =>
        (.completed (.enumCase name (values.map (·.2))), machine)
    | .identifier name, none =>
      andThen (evalArguments program arguments machine) fun values machine =>
        callNamed program name values machine
    | .typeReference type, none =>
      andThen (evalArguments program arguments machine) fun values machine =>
        instantiate program type values machine
    | .member (.typeReference type) name, none =>
      andThen (evalArguments program arguments machine) fun values machine =>
        callStatic program type name (values.map (·.2)) machine
    | .member receiver method, none =>
      andThen (evalArguments program arguments machine) fun values machine =>
        andThen (evalExpr program receiver machine) fun value machine =>
          invokeMethod program receiver.place value method values machine
    | .member receiver "withLock", some (.mk (.parameters [name]) (.lines statements)) =>
      match arguments with
      | [] =>
        andThen (evalExpr program receiver machine) fun value inner =>
          leaveLock receiver.place name inner (execLines program statements (inner.bind name value))
      | _ :: _ => (.stuck "withLock takes no arguments", machine)
    | .member receiver "filter",
        some (.mk (.parameters [name]) (.inline (.expression condition))) =>
      andThen (evalExpr program receiver machine) fun value machine =>
        filterArray (fun element => (evalExpr program condition (machine.bind name element)).1) value machine
    | .member receiver method,
        some (.mk .none (.inline (.expression (.binaryOperator (.identifier "$0") "===" other)))) =>
      andThen (evalExpr program other machine) fun other machine =>
        andThen (evalExpr program receiver machine) fun value machine =>
          removeIdentical receiver.place value method other machine
    | _, _ => (.stuck "unsupported call", machine)
  | .closure _, machine => (.stuck "a closure is not a value", machine)
  | .literal literal, machine => (.completed literal.value, machine)
  | .array elements, machine =>
    andThen (evalAll program elements machine) fun values machine => (.completed (.array values), machine)
  | .tuple elements, machine =>
    andThen (evalAll program elements machine) fun values machine => (.completed (.tuple values), machine)
  | .prefixOperator operator operand, machine =>
    andThen (evalExpr program operand machine) fun value machine =>
      (applyPrefixOperator operator value, machine)
  | .binaryOperator lhs operator rhs, machine =>
    andThen (evalExpr program lhs machine) fun lhs machine =>
      andThen (evalExpr program rhs machine) fun rhs machine =>
        (applyBinaryOperator operator lhs rhs, machine)
  | .tryOperator mode operand, machine =>
    match mode, evalExpr program operand machine with
    | .force, (.thrown _, machine) => (.trapped "try! found an error", machine)
    | _, evaluation => evaluation
  | .awaitOperator operand, machine => evalExpr program operand machine
  | .parenthesized inner, machine => evalExpr program inner machine
  | .typeReference _, machine => (.stuck "a type is not a value", machine)

def evalAll (program : Program) : List Expr → Machine → Evaluation (List Value)
  | [], machine => (.completed [], machine)
  | expression :: rest, machine =>
    andThen (evalExpr program expression machine) fun value machine =>
      andThen (evalAll program rest machine) fun values machine => (.completed (value :: values), machine)

def evalArguments (program : Program) :
    List Argument → Machine → Evaluation (List (Option String × Value))
  | [], machine => (.completed [], machine)
  | .mk label value :: rest, machine =>
    andThen (evalExpr program value machine) fun value machine =>
      andThen (evalArguments program rest machine) fun values machine =>
        (.completed ((label, value) :: values), machine)

def evalCondition (program : Program) : Condition → Machine → Evaluation Bool
  | .expression expression, machine =>
    andThen (evalExpr program expression machine) fun value machine =>
      match value with
      | .boolean holds => (.completed holds, machine)
      | _ => (.stuck "the condition is not a Boolean value", machine)
  | .optionalBinding name value, machine =>
    andThen (evalExpr program value machine) fun value machine =>
      match value with
      | .enumCase "some" [wrapped] => (.completed true, machine.bind name wrapped)
      | .enumCase "none" [] => (.completed false, machine)
      | _ => (.stuck "the bound value is not an Optional value", machine)
  | .patternMatch pattern value, machine =>
    andThen (evalExpr program value machine) fun value machine =>
      match pattern.bindings value with
      | some bindings => (.completed true, machine.bindAll bindings)
      | none => (.completed false, machine)

def execStmt (program : Program) : Stmt → Machine → Evaluation Flow
  | .expression expression, machine =>
    andThen (evalExpr program expression machine) fun _ machine => (.completed .next, machine)
  | .binding _ name _ initializer, machine =>
    andThen (evalExpr program initializer machine) fun value machine =>
      (.completed .next, machine.bind name value)
  | .assignment target value, machine =>
    andThen (evalExpr program value machine) fun value machine => assign target value machine
  | .returnStatement value, machine =>
    andThen (evalExpr program value machine) fun value machine => (.completed (.returned value), machine)
  | .throwStatement error, machine =>
    andThen (evalExpr program error machine) fun error machine => (.thrown error, machine)
  | .breakStatement, machine => (.completed .broke, machine)
  | .continueStatement, machine => (.completed .continued, machine)
  | .guardStatement condition elseBody, machine =>
    andThen (evalCondition program condition machine) fun holds inner =>
      if holds then (.completed .next, inner)
      else withScope machine (leaveGuard (execBlock program elseBody inner))
  | .switchStatement subject cases, machine =>
    andThen (evalExpr program subject machine) fun value inner =>
      withScope machine (leaveSwitch (execCases program value cases inner))
  | .ifStatement condition thenBody elseBody, machine =>
    andThen (evalCondition program condition machine) fun holds inner =>
      if holds then withScope machine (execLines program thenBody inner)
      else withScope machine (execLines program elseBody inner)
  | .whileStatement condition body, machine =>
    iterate program.loopLimit (fun machine =>
      andThen (evalCondition program condition machine) fun holds inner =>
        if holds then withScope machine (execLines program body inner) else (.completed .broke, inner))
      machine
  | .deferStatement _, machine => (.stuck "unsupported defer statement", machine)
  | .doCatch _ _, machine => (.stuck "unsupported do statement", machine)
  | .blankLine, machine => (.completed .next, machine)

def execLines (program : Program) : List Stmt → Machine → Evaluation Flow
  | [], machine => (.completed .next, machine)
  | statement :: rest, machine =>
    match execStmt program statement machine with
    | (.completed .next, machine) => execLines program rest machine
    | other => other

def execBlock (program : Program) : Block → Machine → Evaluation Flow
  | .inline statement, machine => execStmt program statement machine
  | .lines statements, machine => execLines program statements machine

def execCases (program : Program) (value : Value) : List SwitchCase → Machine → Evaluation Flow
  | [], machine => (.stuck "no case matches the value", machine)
  | .mk patterns body :: rest, machine =>
    match Pattern.bindingsAny patterns value with
    | some bindings => execBlock program body (machine.bindAll bindings)
    | none => execCases program value rest machine

end

instrumented
def finishBody (evaluation : Evaluation Flow) : Evaluation Value :=
  match evaluation with
  | (.completed (.returned value), machine) => (.completed value, machine)
  | (.completed .next, machine) => (.completed .unit, machine)
  | (.completed .broke, machine) => (.stuck "break is outside of a loop or a switch", machine)
  | (.completed .continued, machine) => (.stuck "continue is outside of a loop", machine)
  | (.thrown error, machine) => (.thrown error, machine)
  | (.trapped message, machine) => (.trapped message, machine)
  | (.stuck reason, machine) => (.stuck reason, machine)

instrumented
def runBody (program : Program) (body : Block) (machine : Machine) : Evaluation Value :=
  match body with
  | .lines [.expression expression] => evalExpr program expression machine
  | body => finishBody (execBlock program body machine)

def restoreLocals (caller : Machine) (evaluation : Evaluation Value) : Evaluation Value :=
  (evaluation.1, { evaluation.2 with locals := caller.locals })

instrumented
def denoteMethod (program : Program) (declaration : Decl) : MethodDenotation := fun receiver arguments machine =>
  match declaration with
  | .function header body =>
    if header.parameters.length == arguments.length then
      restoreLocals machine (runBody program body
        { machine with locals := (header.parameters.map (·.name)).zip (arguments.map (·.2)) ++ [("self", receiver)] })
    else (.stuck "the number of arguments does not match the parameters", machine)
  | _ => (.stuck "the declaration is not a function", machine)

instrumented
def denoteFunction (program : Program) (declaration : Decl) (arguments : List Value) : Outcome Value :=
  match declaration with
  | .function header body =>
    if header.parameters.length == arguments.length then
      (runBody program body { locals := (header.parameters.map (·.name)).zip arguments }).1
    else .stuck "the number of arguments does not match the parameters"
  | _ => .stuck "the declaration is not a function"

end Swift
