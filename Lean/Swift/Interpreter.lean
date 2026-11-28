import Coverage
import Primitives.AsyncIterator.Model
import Swift.Syntax

/-!
# Swift Operational Interpreter

In this file, we define the small-language operational interpreter for `Swift.Syntax`.
Every validation theorem in `Derived` and every refinement theorem in `Refinement` evaluates derived Swift functions and generated Swift shells with this interpreter.

## Modeled and Unmodeled Swift Behavior

The interpreter models sequential execution of the Swift subset that the transpiler and shell generators emit:
- Execution is strictly sequential with no thread interleaving. Because of that, `await` evaluates its operand directly with no suspension, and `withLock` executes its closure body atomically with no lock contention.
- The interpreter uses no implicit `Optional` promotion. You represent `Optional` explicitly with `Value.none` (`.enumCase "none" []`) and `Value.some` (`.enumCase "some" [v]`), and `nil` evaluates to `Value.none`.
- The interpreter bounds every `while` loop with `Program.loopLimit`. If a loop exceeds `Program.loopLimit`, the interpreter returns `.stuck`.
- An `.stuck` outcome means that the interpreter does not support the syntax form or runtime value shape.
- The interpreter ignores `let` versus `var` mutability rules and type annotations on bindings, and it does not enforce static Swift types.
- Binary `&&` and `||` do not short-circuit because the interpreter evaluates both operands before operator dispatch.
- Standalone closures, standalone type references, `defer`, `do ... catch`, and non-Boolean literal patterns are not modeled and produce `.stuck` or non-match.

Main definitions:
- `Value`, `Resumption`, `Outcome`, `Flow`, `Machine`, and `Program`: runtime values, side-effect logs, control-flow results, mutable state, and host bindings.
- `evalExpr`, `evalCondition`, `execStmt`, `execLines`, `execBlock`, and `execCases`: mutual evaluators for Swift syntax.
- `runBody`, `denoteMethod`, and `denoteFunction`: entry points that run a Swift declaration body as a method or pure function.
-/

open Primitives

namespace Swift

/--
The interpreter uses `Value` to represent every runtime Swift value in locals, records, arrays, and the heap.
-/
inductive Value where
  /-- A Swift `Bool` value. -/
  | boolean (value : Bool)
  /-- A Swift non-negative integer value modeled as `Nat` (no fixed-width overflow). -/
  | integer (value : Nat)
  /-- A Swift `String` value. -/
  | string (value : String)
  /-- An opaque host token identified by `identifier` (for example a continuation or generic element). -/
  | opaque (identifier : Nat)
  /-- A Swift enum case with its case `name` and positional associated-value `payload`. -/
  | enumCase (name : String) (payload : List Value)
  /-- A Swift tuple value with positional `elements`. -/
  | tuple (elements : List Value)
  /-- A Swift value-type struct modeled as an association list of field names and values. -/
  | record (fields : List (String × Value))
  /-- A Swift `Array` value modeled as a `List Value`. -/
  | array (elements : List Value)
  /-- A reference-type class instance pointer into `Machine.heap`. -/
  | reference (address : Nat)
  /-- A handle to an upstream iterator stored in `Machine.iterators`. -/
  | iterator (identifier : Nat)
  deriving BEq, Repr, Inhabited

namespace Value

/--
The interpreter uses `unit` (the empty tuple `()`) to represent Swift `Void`.
-/
def unit : Value :=
  .tuple []

/--
The interpreter uses `none` (`.enumCase "none" []`) to represent Swift `Optional.none` and `nil`.
-/
def none : Value :=
  .enumCase "none" []

/--
The interpreter uses `some` (`.enumCase "some" [wrapped]`) to represent Swift `Optional.some(wrapped)`.
-/
def some (wrapped : Value) : Value :=
  .enumCase "some" [wrapped]

end Value

/--
The interpreter records one `Resumption` in `Machine.resumptions` each time evaluated Swift code calls `resume` on a raw continuation.
-/
inductive Resumption where
  /-- The evaluated code called `resume()` or `resume(returning: value)` on `continuation`. -/
  | returning (continuation : Value) (value : Value)
  /-- The evaluated code called `resume(throwing: error)` on `continuation`. -/
  | throwing (continuation : Value) (error : Value)
  deriving BEq, Repr

/--
The interpreter uses `Outcome` to report whether evaluation completed normally, threw a Swift error, trapped, or hit an unsupported term.
-/
inductive Outcome (Result : Type) where
  /-- Evaluation finished normally and produced `result`. -/
  | completed (result : Result)
  /-- Evaluation threw the Swift error `error` via `throw` or an upstream iterator failure. -/
  | thrown (error : Value)
  /-- Evaluation hit `precondition(_, _)` with `false`, `preconditionFailure(_)`, or `try!` on a thrown error. -/
  | trapped (message : String)
  /-- The interpreter does not support the evaluated term, runtime shape, or exceeded `Program.loopLimit`. -/
  | stuck (reason : String)
  deriving BEq, Repr

/--
The interpreter uses `Flow` to propagate statement control flow across blocks, switches, and loops.
-/
inductive Flow where
  /-- Execution continues normally to the next statement. -/
  | next
  /-- Execution exits the enclosing function or `withLock` closure with `value`. -/
  | returned (value : Value)
  /-- Execution exits the innermost `while` loop or `switch` statement. -/
  | broke
  /-- Execution jumps to the next iteration of the innermost `while` loop. -/
  | continued
  deriving BEq, Repr

/--
The interpreter stores all sequential mutable runtime state in `Machine`.
-/
structure Machine where
  /-- The lexical stack of local bindings, with the newest binding at the head. -/
  locals : List (String × Value) := []
  /-- The mutable reference heap that maps each allocated `address` to its stored `Value`. -/
  heap : Nat → Value := fun _ => .unit
  /-- The next unused heap address that `allocate` assigns to a new class instance. -/
  nextAddress : Nat := 0
  /-- The bank of upstream iterators indexed by `Value.iterator` identifier. -/
  iterators : Nat → AsyncIterator Value Value := fun _ => { script := fun _ => .finished }
  /-- The FIFO log of raw continuation resumptions performed during evaluation. -/
  resumptions : List Resumption := []

/--
The interpreter uses `Evaluation` as the state-transition result type that pairs an `Outcome` with the updated `Machine`.
-/
abbrev Evaluation (Result : Type) :=
  Outcome Result × Machine

/--
You supply a `MethodDenotation` in `Program.methods` to define the semantics of a Swift method on a receiver value.
-/
abbrev MethodDenotation :=
  Value → List (Option String × Value) → Machine → Evaluation Value

/--
You pass a `Program` to the interpreter to supply host class prototypes, constants, pure functions, reference methods, and the loop bound.
-/
structure Program where
  /-- Class names mapped to the initial heap `Value` allocated when zero-argument construction runs. -/
  classes : List (String × Value) := []
  /-- Zero-argument value-type constructor names mapped to their initial `Value`. -/
  values : List (String × Value) := []
  /-- Free and static functions (keyed as `"name"` or `"Type.name"`) modeled as pure `List Value → Outcome Value` maps. -/
  functions : List (String × (List Value → Outcome Value)) := []
  /-- Method denotations keyed by method name, dispatched on `.reference` receivers and on implicit `self`. -/
  methods : List (String × MethodDenotation) := []
  /-- Maximum number of `while` loop iterations before the interpreter returns `.stuck`. -/
  loopLimit : Nat := 0

/--
The interpreter uses `Place` to represent an assignable path (`root.field1.field2...`) in locals or heap records.
-/
structure Place where
  /-- The starting local variable or implicit `self` property name. -/
  root : String
  /-- Ordered field projections applied after `root`. -/
  fields : List String

instrumented
/--
The interpreter calls `andThen` to sequence two evaluations and short-circuit on `.thrown`, `.trapped`, or `.stuck`.
-/
def andThen {First Second : Type} (evaluation : Evaluation First)
    (continuation : First → Machine → Evaluation Second) : Evaluation Second :=
  match evaluation with
  | (.completed result, machine) => continuation result machine
  | (.thrown error, machine) => (.thrown error, machine)
  | (.trapped message, machine) => (.trapped message, machine)
  | (.stuck reason, machine) => (.stuck reason, machine)

instrumented
/--
The interpreter calls `Expr.place` to convert an identifier or nested member chain into a readable and writable `Place`.

Any other expression form returns `none` because it does not name a storage location.
-/
def Expr.place : Expr → Option Place
  | .identifier name => some { root := name, fields := [] }
  | .member base name => base.place.map fun place => { place with fields := place.fields ++ [name] }
  | _ => none

instrumented
/--
The interpreter calls `setFirst` to replace the first binding with key `name` in an association list and leave shadowed entries unchanged.
-/
def setFirst : List (String × Value) → String → Value → List (String × Value)
  | [], _, _ => []
  | (key, current) :: rest, name, value =>
    if key == name then (key, value) :: rest else (key, current) :: setFirst rest name value

instrumented
/--
The interpreter calls `readFields` to follow a chain of field names through `.record` values and `.reference` heap objects.

If any intermediate value is not a record or a reference to a record, or lacks the requested field, the interpreter returns `none`.
-/
def readFields (heap : Nat → Value) : Value → List String → Option Value
  | value, [] => some value
  | .record fields, name :: rest => (fields.lookup name).bind (readFields heap · rest)
  | .reference address, name :: rest =>
    match heap address with
    | .record fields => (fields.lookup name).bind (readFields heap · rest)
    | _ => none
  | _, _ :: _ => none

instrumented
/--
The interpreter calls `writeFields` to update a nested field path through value-type records and reference-type heap objects.

When the interpreter writes through a `.record`, it returns an updated copy of the record to model Swift value semantics.
When the interpreter writes through a `.reference`, it updates `heap` at that address in place and returns the same `.reference`.
That in-place update models Swift class reference semantics.
-/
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
/--
The interpreter calls `Machine.resolve` to map an unbound root identifier onto an implicit `self` member access.

If `place.root` exists in `machine.locals`, the interpreter keeps `place` unchanged.
Otherwise, the interpreter rewrites `place` to start at `"self"` with `place.root` as its first field.
-/
def resolve (machine : Machine) (place : Place) : Place :=
  match machine.locals.lookup place.root with
  | some _ => place
  | none => { root := "self", fields := place.root :: place.fields }

/--
The interpreter calls `Machine.read` to resolve `place` and read its current `Value` from locals and the heap.
-/
def read (machine : Machine) (place : Place) : Option Value :=
  (machine.locals.lookup (machine.resolve place).root).bind
    (readFields machine.heap · (machine.resolve place).fields)

/--
The interpreter calls `Machine.write` to resolve `place` and write `value` back to the root local or referenced heap object.
-/
def write (machine : Machine) (place : Place) (value : Value) : Option Machine :=
  (machine.locals.lookup (machine.resolve place).root).bind fun root =>
    (writeFields machine.heap root (machine.resolve place).fields value).map fun (root, heap) =>
      { machine with locals := setFirst machine.locals (machine.resolve place).root root, heap := heap }

/--
The interpreter calls `Machine.bind` to push one local variable binding onto the front of `machine.locals`.
-/
def bind (machine : Machine) (name : String) (value : Value) : Machine :=
  { machine with locals := (name, value) :: machine.locals }

/--
The interpreter calls `Machine.bindAll` to prepend a list of pattern bindings onto `machine.locals`.
-/
def bindAll (machine : Machine) (bindings : List (String × Value)) : Machine :=
  { machine with locals := bindings ++ machine.locals }

/--
The interpreter calls `Machine.leaveScope` to drop inner local bindings added after `outer` and preserve mutations to outer locals, the heap, iterators, and resumptions.
-/
def leaveScope (outer : Machine) (machine : Machine) : Machine :=
  { machine with locals := machine.locals.drop (machine.locals.length - outer.locals.length) }

/--
The interpreter calls `Machine.resume` to append one raw continuation `Resumption` to `machine.resumptions`.
-/
def resume (machine : Machine) (resumption : Resumption) : Machine :=
  { machine with resumptions := machine.resumptions ++ [resumption] }

end Machine

/--
The interpreter calls `withScope` to run `leaveScope` against `outer` on the machine state of an `Evaluation`.
-/
def withScope {Result : Type} (outer : Machine) (evaluation : Evaluation Result) : Evaluation Result :=
  (evaluation.1, outer.leaveScope evaluation.2)

instrumented
/--
The interpreter calls `readPlace` to evaluate an expression as a storage `Place` and return `.stuck` if the place cannot be read.
-/
def readPlace (expression : Expr) (machine : Machine) : Evaluation Value :=
  match expression.place.bind machine.read with
  | some value => (.completed value, machine)
  | none => (.stuck "cannot read the place", machine)

instrumented
/--
The interpreter calls `store` to write `value` into `place` and return `result`, or return `.stuck` if the write fails.
-/
def store (place : Place) (value : Value) (result : Value) (machine : Machine) : Evaluation Value :=
  match machine.write place value with
  | some machine => (.completed result, machine)
  | none => (.stuck "cannot write the place", machine)

instrumented
/--
The interpreter calls `assign` to execute a Swift assignment statement `target = value`.

The wildcard target `_` discards `value` with no mutation.
Any other target must form a writable `Place` or the interpreter returns `.stuck`.
-/
def assign (target : Expr) (value : Value) (machine : Machine) : Evaluation Flow :=
  match target, target.place with
  | .identifier "_", _ => (.completed .next, machine)
  | _, some place => andThen (store place value .unit machine) fun _ machine => (.completed .next, machine)
  | _, none => (.stuck "the assignment target is not a place", machine)

instrumented
/--
The interpreter calls `Literal.value` to convert a syntax `Literal` into its runtime `Value`, and it maps `.nil` to `Value.none`.
-/
def Literal.value : Literal → Value
  | .nil => .none
  | .boolean value => .boolean value
  | .integer value => .integer value
  | .string value => .string value

instrumented
/--
The interpreter calls `project` to read one named property from a record, heap reference, two-element tuple (`.0`, `.1`), or array (`.isEmpty`, `.count`, `.first`).

Tuple indices above `1` and all other Swift properties are not modeled and return `none`.
-/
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
/--
The interpreter calls `projectMember` to project field `name` from `value` and return `.stuck` if `project` yields `none`.
-/
def projectMember (value : Value) (name : String) (machine : Machine) : Evaluation Value :=
  match project machine.heap value name with
  | some member => (.completed member, machine)
  | none => (.stuck "the value has no such member", machine)

instrumented
/--
The interpreter calls `applyPrefixOperator` to evaluate unary operators.

The interpreter models only Boolean negation `!` and returns `.stuck` for all other prefix operators or operand types.
-/
def applyPrefixOperator (operator : String) (operand : Value) : Outcome Value :=
  match operator, operand with
  | "!", .boolean value => .completed (.boolean !value)
  | _, _ => .stuck "unsupported prefix operator"

instrumented
/--
The interpreter calls `applyBinaryOperator` to evaluate infix operators on already-evaluated operands.

The interpreter models reference identity `===`, Boolean `&&` and `||`, equality `==` on Booleans, integers, and strings, and `+` on integers and arrays.
Because `evalExpr` evaluates both operands first, `&&` and `||` do not short-circuit.
All other operators and operand types return `.stuck`.
-/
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

/--
The interpreter calls `allocate` to store `object` at `machine.nextAddress`, increment `nextAddress`, and return `.reference address`.
-/
def allocate (object : Value) (machine : Machine) : Evaluation Value :=
  (.completed (.reference machine.nextAddress),
    { machine with
      heap := fun address => if address = machine.nextAddress then object else machine.heap address
      nextAddress := machine.nextAddress + 1 })

instrumented
/--
The interpreter calls `construct` for zero-argument type calls to allocate from `program.classes` first or return a constant from `program.values`.
-/
def construct (program : Program) (name : String) (machine : Machine) : Evaluation Value :=
  match program.classes.lookup name, program.values.lookup name with
  | some object, _ => allocate object machine
  | none, some value => (.completed value, machine)
  | none, none => (.stuck "unknown function", machine)

instrumented
/--
The interpreter calls `callFunction` to dispatch free function calls, built-in traps, `Array(_:)`, and zero-argument constructors.

Lookup checks `program.functions` first, then built-in `precondition`, `preconditionFailure`, and `Array`, and finally `construct` for empty argument lists.
Other free calls return `.stuck`.
-/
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
/--
The interpreter calls `callStatic` to dispatch `Type.method(...)` calls and look up `"Type.method"` in `program.functions`.

The interpreter supports only `.named` base types and ignores generic type arguments during lookup.
-/
def callStatic (program : Program) (type : Ty) (name : String) (arguments : List Value)
    (machine : Machine) : Evaluation Value :=
  match type with
  | .named typeName _ =>
    match program.functions.lookup (typeName ++ "." ++ name) with
    | some function => (function arguments, machine)
    | none => (.stuck "unknown static function", machine)
  | _ => (.stuck "unsupported static function call", machine)

instrumented
/--
The interpreter calls `buildRecord` to convert labeled call arguments into record fields, and it returns `none` if any argument lacks a label.
-/
def buildRecord : List (Option String × Value) → Option (List (String × Value))
  | [] => some []
  | (some label, value) :: rest => (buildRecord rest).map ((label, value) :: ·)
  | (none, _) :: _ => none

instrumented
/--
The interpreter calls `buildInstance` to construct a `.record` value from labeled initializer arguments or return `.stuck` if an argument is unlabeled.
-/
def buildInstance (arguments : List (Option String × Value)) (machine : Machine) : Evaluation Value :=
  match buildRecord arguments with
  | some fields => (.completed (.record fields), machine)
  | none => (.stuck "an initializer argument has no label", machine)

instrumented
/--
The interpreter calls `instantiate` for `Type(...)` calls to allocate a class from `program.classes` on zero arguments or build a `.record` otherwise.
-/
def instantiate (program : Program) (type : Ty) (arguments : List (Option String × Value)) (machine : Machine) :
    Evaluation Value :=
  match type, arguments with
  | .named name _, [] =>
    match program.classes.lookup name with
    | some object => allocate object machine
    | none => buildInstance [] machine
  | _, _ => buildInstance arguments machine

instrumented
/--
The interpreter calls `callNamed` for unqualified `name(...)` calls to dispatch to `program.methods` on `"self"` when present or fall back to `callFunction`.
-/
def callNamed (program : Program) (name : String) (arguments : List (Option String × Value)) (machine : Machine) :
    Evaluation Value :=
  match program.methods.lookup name, machine.locals.lookup "self" with
  | some method, some receiver => method receiver arguments machine
  | _, _ => callFunction program name (arguments.map (·.2)) machine

instrumented
/--
The interpreter calls `filterValues` to evaluate a pure Boolean predicate `test` over each array element in order.

If `test` returns a non-Boolean value, the interpreter returns `.stuck`.
Any `.thrown`, `.trapped`, or `.stuck` outcome propagates immediately.
-/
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
/--
The interpreter calls `filterArray` to apply `filterValues` to an `.array` receiver with no mutation to `machine`.
-/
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
/--
The interpreter calls `storeAt` to mutate an optional receiver `place` for mutating array methods or return `.stuck` when the receiver is not a place.
-/
def storeAt (place : Option Place) (value : Value) (result : Value) (machine : Machine) : Evaluation Value :=
  match place with
  | some place => store place value result machine
  | none => (.stuck "the receiver is not a place", machine)

instrumented
/--
The interpreter calls `advanceIterator` to pull one step from `machine.iterators identifier` and update the iterator entry in `machine`.

An `.element value` becomes `.completed (.some value)`, `.finished` becomes `.completed .none`, and `.failure error` becomes `.thrown error`.
-/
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
/--
The interpreter calls `callMethod` to execute built-in methods on iterators, arrays, and raw continuations.

The interpreter models `next()` and `next(isolation:)` on iterators, `insert(_:at:)`, `popLast()`, and `dropFirst()` on arrays, and `resume()`, `resume(returning:)`, and `resume(throwing:)` on any continuation value.
Unlike Swift `Array`, `insert(_:at:)` uses `List.insertIdx` and `dropFirst()` uses `List.tail`, so neither traps on out-of-bounds indices or empty arrays.
Unlike real Swift continuations, `resume` appends a `Resumption` record to `machine.resumptions` and does not wake another task.
-/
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
/--
The interpreter calls `invokeMethod` to dispatch method calls on `.reference` receivers through `program.methods` first, and otherwise through `callMethod`.
-/
def invokeMethod (program : Program) (place : Option Place) (receiver : Value) (method : String)
    (arguments : List (Option String × Value)) (machine : Machine) : Evaluation Value :=
  match receiver, program.methods.lookup method with
  | .reference _, some denotation => denotation receiver arguments machine
  | _, _ => callMethod place receiver method arguments machine

/--
The interpreter calls `releaseLock` to drop the closure scope and write the updated `withLock` parameter `name` back to `place`.
-/
def releaseLock (place : Option Place) (name : String) (result : Value) (outer : Machine) (machine : Machine) :
    Evaluation Value :=
  storeAt place ((machine.locals.lookup name).getD .unit) result (outer.leaveScope machine)

instrumented
/--
The interpreter calls `leaveLock` to finish a `withLock` closure body and commit the updated lock state back to `place`.

Normal return, fall-through, and thrown errors all write the updated state back to `place` before the interpreter leaves the scope.
Traps, `.stuck`, and bare `break` or `continue` exit the scope with no write back.
-/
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
/--
The interpreter calls `isReference` to check whether a `Value` is a `.reference` with heap `address`.
-/
def isReference (address : Nat) : Value → Bool
  | .reference other => other == address
  | _ => false

instrumented
/--
The interpreter calls `removeIdentical` to execute `array.removeAll { $0 === other }`, filter out heap references equal to `other`, and write the result back to `place`.
-/
def removeIdentical (place : Option Place) (receiver : Value) (method : String) (other : Value)
    (machine : Machine) : Evaluation Value :=
  match method, receiver, other with
  | "removeAll", .array elements, .reference address =>
    storeAt place (.array (elements.filter (!isReference address ·))) .unit machine
  | _, _, _ => (.stuck "unsupported method call with a trailing closure", machine)

instrumented
mutual

/--
The interpreter calls `Pattern.bindings` to match one `Pattern` against a runtime `Value` and collect bound variables.

An `.enumCase name []` matches any `.enumCase valueName _` with the same case name, even if the runtime value carries associated values.
For `.literal`, the interpreter models only `.boolean` literals.
Integer, string, and `nil` literal patterns always return `none`.
-/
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

/--
The interpreter calls `Pattern.bindingsAll` to match equal-length pattern and value lists element by element and concatenate their bindings.
-/
def Pattern.bindingsAll : List Pattern → List Value → Option (List (String × Value))
  | [], [] => some []
  | pattern :: rest, value :: values =>
    (pattern.bindings value).bind fun first => (Pattern.bindingsAll rest values).map (first ++ ·)
  | _, _ => none

end

instrumented
/--
The interpreter calls `Pattern.bindingsAny` to try each pattern in a multi-pattern `switch` case from left to right and return the first match.
-/
def Pattern.bindingsAny : List Pattern → Value → Option (List (String × Value))
  | [], _ => none
  | pattern :: rest, value =>
    match pattern.bindings value with
    | some bindings => some bindings
    | none => Pattern.bindingsAny rest value

instrumented
/--
The interpreter calls `iterate` to run a loop body `step` at most `limit` times.

Normal `.next` and `.continued` advance to the next iteration, `.broke` exits the loop as `.next`, and `limit = 0` returns `.stuck`.
-/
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
/--
The interpreter calls `leaveSwitch` to turn a `break` inside a `switch` body into normal `.next` flow after the `switch`.
-/
def leaveSwitch (evaluation : Evaluation Flow) : Evaluation Flow :=
  match evaluation with
  | (.completed .broke, machine) => (.completed .next, machine)
  | other => other

instrumented
/--
The interpreter calls `leaveGuard` to enforce that a failed `guard ... else` body exits early, and it returns `.stuck` if the body falls through with `.next`.
-/
def leaveGuard (evaluation : Evaluation Flow) : Evaluation Flow :=
  match evaluation with
  | (.completed .next, machine) => (.stuck "the guard body did not exit", machine)
  | other => other

instrumented
mutual

/--
The interpreter calls `evalExpr` to evaluate one Swift expression against `program` and `machine`.

Modeled call forms include enum case constructors, free and implicit-`self` calls, type initializers, static calls, method calls, atomic `withLock { name in ... }`, pure `filter { name in ... }`, and `removeAll { $0 === other }`.
In method calls and `removeAll`, the interpreter evaluates arguments (or `other`) before the receiver, which differs from Swift left-to-right evaluation if both mutate state.
The interpreter models `await` as a no-op, `try` as transparent propagation, and `try!` as a trap on `.thrown`.
Standalone closures, standalone type references, and unsupported call shapes return `.stuck`.
-/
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

/--
The interpreter calls `evalAll` to evaluate a list of expressions from left to right and thread `machine` through each step.
-/
def evalAll (program : Program) : List Expr → Machine → Evaluation (List Value)
  | [], machine => (.completed [], machine)
  | expression :: rest, machine =>
    andThen (evalExpr program expression machine) fun value machine =>
      andThen (evalAll program rest machine) fun values machine => (.completed (value :: values), machine)

/--
The interpreter calls `evalArguments` to evaluate call arguments from left to right and keep each argument label.
-/
def evalArguments (program : Program) :
    List Argument → Machine → Evaluation (List (Option String × Value))
  | [], machine => (.completed [], machine)
  | .mk label value :: rest, machine =>
    andThen (evalExpr program value machine) fun value machine =>
      andThen (evalArguments program rest machine) fun values machine =>
        (.completed ((label, value) :: values), machine)

/--
The interpreter calls `evalCondition` to test a Boolean expression, optional binding (`let x = e`), or pattern match (`case p = e`).

When an optional binding or pattern match succeeds, the interpreter pushes the new bindings onto `machine.locals` for the body scope.
Because there is no implicit `Optional` promotion, `optionalBinding` returns `.stuck` on any value other than `Value.some` or `Value.none`.
-/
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

/--
The interpreter calls `execStmt` to execute one Swift statement and return its `Flow` and updated `Machine`.

For `.binding`, the interpreter ignores the `let`/`var` keyword and optional type annotation.
For `.guardStatement`, condition bindings stay live in the enclosing scope when the condition holds.
For `.whileStatement`, iterations stop with `.stuck` if `program.loopLimit` runs out.
Both `.deferStatement` and `.doCatch` are not modeled and always return `.stuck`.
-/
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

/--
The interpreter calls `execLines` to execute a statement list sequentially until the list ends or a statement leaves `.next`.
-/
def execLines (program : Program) : List Stmt → Machine → Evaluation Flow
  | [], machine => (.completed .next, machine)
  | statement :: rest, machine =>
    match execStmt program statement machine with
    | (.completed .next, machine) => execLines program rest machine
    | other => other

/--
The interpreter calls `execBlock` to execute either an `.inline` statement or a `.lines` statement sequence.
-/
def execBlock (program : Program) : Block → Machine → Evaluation Flow
  | .inline statement, machine => execStmt program statement machine
  | .lines statements, machine => execLines program statements machine

/--
The interpreter calls `execCases` to find the first matching `SwitchCase` for `value`, bind its pattern variables, and execute its body.

If no case matches `value`, the interpreter returns `.stuck`.
-/
def execCases (program : Program) (value : Value) : List SwitchCase → Machine → Evaluation Flow
  | [], machine => (.stuck "no case matches the value", machine)
  | .mk patterns body :: rest, machine =>
    match Pattern.bindingsAny patterns value with
    | some bindings => execBlock program body (machine.bindAll bindings)
    | none => execCases program value rest machine

end

instrumented
/--
The interpreter calls `finishBody` to convert the final `Flow` of a function body into a return `Value`.

Normal `.next` fall-through returns `Value.unit`, while an uncaught `.broke` or `.continued` returns `.stuck`.
-/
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
/--
The interpreter calls `runBody` to evaluate a Swift function or method body block.

When `body` contains a single expression statement, the interpreter evaluates and returns that expression directly (implicit Swift return).
All other blocks run through `execBlock` and `finishBody`.
-/
def runBody (program : Program) (body : Block) (machine : Machine) : Evaluation Value :=
  match body with
  | .lines [.expression expression] => evalExpr program expression machine
  | body => finishBody (execBlock program body machine)

/--
The interpreter calls `restoreLocals` to restore the caller's `locals` after a method call and keep heap, iterator, and resumption updates.
-/
def restoreLocals (caller : Machine) (evaluation : Evaluation Value) : Evaluation Value :=
  (evaluation.1, { evaluation.2 with locals := caller.locals })

instrumented
/--
You call `denoteMethod` to turn a Swift `.function` declaration into a `MethodDenotation` that runs against a receiver `self` and `Machine`.

The interpreter checks only the argument count and binds arguments positionally without a check of Swift argument labels.
If `declaration` is not a `.function` or the argument count differs, the interpreter returns `.stuck`.
-/
def denoteMethod (program : Program) (declaration : Decl) : MethodDenotation := fun receiver arguments machine =>
  match declaration with
  | .function header body =>
    if header.parameters.length == arguments.length then
      restoreLocals machine (runBody program body
        { machine with locals := (header.parameters.map (·.name)).zip (arguments.map (·.2)) ++ [("self", receiver)] })
    else (.stuck "the number of arguments does not match the parameters", machine)
  | _ => (.stuck "the declaration is not a function", machine)

instrumented
/--
You call `denoteFunction` to evaluate a pure Swift `.function` declaration on positional `arguments` in a fresh `Machine`.

Because each call starts with an empty heap, iterator bank, and resumption log, `denoteFunction` returns only the `Outcome Value`.
Every transpiler validation theorem uses `denoteFunction` as the reference semantics of derived Swift functions.
-/
def denoteFunction (program : Program) (declaration : Decl) (arguments : List Value) : Outcome Value :=
  match declaration with
  | .function header body =>
    if header.parameters.length == arguments.length then
      (runBody program body { locals := (header.parameters.map (·.name)).zip arguments }).1
    else .stuck "the number of arguments does not match the parameters"
  | _ => .stuck "the declaration is not a function"

end Swift
