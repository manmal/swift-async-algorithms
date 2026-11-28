import Tests.Framework
import Swift.Shorthand

/-!
# Swift Interpreter Unit Tests

In this file, we define unit tests that exercise every branch of `Swift.Interpreter`.
The tests cover places, heap allocation, implicit `self` lookup, `withLock`, array and iterator methods, raw resumptions, `filter`, and `removeAll`.
They also cover pattern matching, loops, `guard`, `switch`, `try`/`try!`, traps, throws, and `.stuck` error paths.

Main definitions:
- Fixture helpers (`outcomeOf`, `boxProgram`, `iteratorMachine`, `counterLock`, `methodProgram`, and related builders): construct concise interpreter test states.
- `Tests.Interpreter.tests`: full list of interpreter tests included in `Tests.all`.
-/

open Primitives Swift

namespace Tests.Interpreter

/--
The test suite uses `integer` as shorthand for a Swift integer literal expression.
-/
def integer (value : Nat) : Expr :=
  .literal (.integer value)

/--
The test suite uses `text` as shorthand for a Swift string literal expression.
-/
def text (value : String) : Expr :=
  .literal (.string value)

/--
The test suite uses `boolean` as shorthand for a Swift Boolean literal expression.
-/
def boolean (value : Bool) : Expr :=
  .literal (.boolean value)

/--
The test suite calls `outcomeOf` to run a list of statements with `runBody` and return only the `Outcome Value`.
-/
def outcomeOf (statements : List Stmt) (program : Program := {}) (machine : Machine := {}) : Outcome Value :=
  (runBody program (.lines statements) machine).1

/--
The test suite uses `boxProgram` as a fixture defining one heap-allocated class `"Box"` with field `value = 1`.
-/
def boxProgram : Program :=
  { classes := [("Box", .record [("value", .integer 1)])] }

/--
The test suite calls `withLocals` to construct a fresh `Machine` initialized with `locals`.
-/
def withLocals (locals : List (String × Value)) : Machine :=
  { locals := locals }

/--
The test suite uses `failingIterators` as a fixture whose `"base"` iterator always throws `.string "boom"`.
-/
def failingIterators : Machine :=
  { locals := [("base", .iterator 0)], iterators := fun _ => { script := fun _ => .failure (.string "boom") } }

/--
The test suite calls `identicalClosure` to construct `waiters.<method> { $0 === target }`.
-/
def identicalClosure (method : String) : Expr :=
  callWithTrailingClosure (.member "waiters" method) []
    (.mk .none (.inline (.expression (.binaryOperator "$0" "===" "target"))))

/--
The test suite uses `waiters` as a fixture containing two heap references, an integer, and `"target"` set to `.reference 1`.
-/
def waiters : Machine :=
  withLocals [("waiters", .array [.reference 1, .reference 2, .integer 3]), ("target", .reference 1)]

/--
The test suite evaluates `resumptions` to check that `resume()`, `resume(returning:)`, and `resume(throwing:)` append in FIFO order.
-/
def resumptions : List Resumption :=
  (runBody {} (.lines [
    .expression (call (.member "continuation" "resume")),
    .expression (call (.member "continuation" "resume") [labeled "returning" (integer 2)]),
    .expression (call (.member "continuation" "resume") [labeled "throwing" (integer 3)])
  ]) (withLocals [("continuation", .opaque 1)])).2.resumptions

/--
The test suite calls `loopProgram` to build a `Program` whose `loopLimit` equals `limit`.
-/
def loopProgram (limit : Nat) : Program :=
  { loopLimit := limit }

/--
The test suite calls `drainLoop` to build a `while let item = items.popLast() { body }` loop followed by `return items`.
-/
def drainLoop (body : List Stmt) : List Stmt := [
  .whileStatement (.optionalBinding "item" (call (.member "items" "popLast"))) body,
  .returnStatement "items"
]

/--
The test suite uses `threeItems` as a fixture with local `"items"` holding `[1, 2, 3]`.
-/
def threeItems : Machine :=
  withLocals [("items", .array [.integer 1, .integer 2, .integer 3])]

/--
The test suite calls `matchSome` to test `guard case .some(let wrapped) = optional` on both `.some` and `.none`.
-/
def matchSome (optional : Value) : Outcome Value :=
  outcomeOf [
    .guardStatement (.patternMatch (.enumCase "some" [.valueBinding "wrapped"]) "optional")
      (.inline (.returnStatement (integer 0))),
    .returnStatement "wrapped"
  ] {} (withLocals [("optional", optional)])

/--
The test suite uses `iteratorMachine` as a two-iterator fixture (`"base"` yields `1` then finishes, `"other"` fails with `"boom"`).
-/
def iteratorMachine : Machine :=
  { locals := [("base", .iterator 0), ("other", .iterator 1)],
    iterators := fun identifier =>
      if identifier = 0 then AsyncIterator.ofList [.integer 1] .finished
      else AsyncIterator.ofList [] (.failure (.string "boom")) }

/--
The test suite evaluates `iteratorSteps` across five sequential `next()` calls to verify independent advancement of `"base"` and `"other"`.
-/
def iteratorSteps : List (Outcome Value) :=
  let first := runBody {} (.lines [.returnStatement (call (.member "base" "next"))]) iteratorMachine
  let second := runBody {} (.lines [.returnStatement (call (.member "base" "next"))]) first.2
  let third := runBody {} (.lines [.returnStatement (call (.member "other" "next"))]) second.2
  let fourth := runBody {} (.lines [.returnStatement (call (.member "base" "next"))]) third.2
  let fifth := runBody {} (.lines [.returnStatement (call (.member "other" "next"))]) fourth.2
  [first.1, second.1, third.1, fourth.1, fifth.1]

/--
The test suite calls `filterOver` to evaluate `elements.filter { element in condition }` on `elements` and `machine`.
-/
def filterOver (elements : List Value) (condition : Expr) (machine : Machine := {}) : Outcome Value :=
  (runBody {} (.lines [.returnStatement (callWithTrailingClosure (.member "elements" "filter") []
    (.mk (.parameters ["element"]) (.inline (.expression condition))))])
    { machine with locals := ("elements", .array elements) :: machine.locals }).1

/--
The test suite calls `trueAfter` to evaluate `expression` for side effects or failures and return `true` if it succeeds.
-/
def trueAfter (expression : Expr) : Expr :=
  .member (.tuple [boolean true, expression]) "0"

/--
The test suite calls `counterLock` to build a `counter.withLock { value in statements }` call with optional extra `arguments`.
-/
def counterLock (statements : List Stmt) (arguments : List Argument := []) : Expr :=
  .call (.member "counter" "withLock") arguments .sameLine (some (.mk (.parameters ["value"]) (.lines statements)))

/--
The test suite uses `counterMachine` as a fixture with local `"counter"` initialized to `1`.
-/
def counterMachine : Machine :=
  withLocals [("counter", .integer 1)]

/--
The test suite calls `lockEvaluation` to run `counterLock` against `counterMachine` and return both outcome and updated `Machine`.
-/
def lockEvaluation (statements : List Stmt) (arguments : List Argument := []) : Evaluation Value :=
  runBody {} (.lines [.returnStatement (counterLock statements arguments)]) counterMachine

/--
The test suite uses `valueMethod` as a zero-argument Swift method returning implicit `self.value`.
-/
def valueMethod : Decl :=
  .function { name := .function "value" } (.lines [.returnStatement "value"])

/--
The test suite uses `addMethod` as a one-argument Swift method returning `self.value + amount`.
-/
def addMethod : Decl :=
  .function { name := .function "add", parameters := [{ name := "amount", type := "Int" }] }
    (.lines [.returnStatement (.binaryOperator "value" "+" "amount")])

/--
The test suite uses `methodProgram` to bind `"value"`, `"add"`, and an invalid non-function `"broken"` method denotation.
-/
def methodProgram : Program :=
  { methods := [("value", denoteMethod {} valueMethod), ("add", denoteMethod {} addMethod),
      ("broken", denoteMethod {} .blankLine)] }

/--
The test suite uses `objectMachine` as a fixture with `"box"` and `"self"` referencing heap object `{ value: 4 }`.
-/
def objectMachine : Machine :=
  { locals := [("box", .reference 0), ("self", .reference 0)], heap := fun _ => .record [("value", .integer 4)],
    nextAddress := 1 }

/--
The test suite runs `Tests.Interpreter.tests` to verify `Swift.Interpreter` semantics and maintain 100% branch coverage.
-/
def tests : List Test := [
  expect "Interpreter: a member of a type is a payload-free enum case"
    (fun _ => outcomeOf [.returnStatement (.member (.typeReference "Event") "next")])
    (.completed (.enumCase "next" [])),
  expect "Interpreter: next with an isolation argument advances the iterator"
    (fun _ => outcomeOf [.returnStatement (call (.member "base" "next") [labeled "isolation" nilLiteral])] {}
      iteratorMachine)
    (.completed (.some (.integer 1))),
  expect "Interpreter: an initializer of a class allocates an object, other initializers build values"
    (fun _ => [outcomeOf [.binding .letKeyword "box" none (call (.typeReference "Box")),
        .returnStatement (.tuple ["box", .member "box" "value"])] boxProgram,
      outcomeOf [.returnStatement (call (.typeReference "State"))],
      outcomeOf [.returnStatement (call (.typeReference (.array "Int")))]])
    [.completed (.tuple [.reference 0, .integer 1]), .completed (.record []), .completed (.record [])],
  expect "Interpreter: a bare call of a method runs it on self"
    (fun _ => outcomeOf [.returnStatement (.tuple [call "value", call "add" [integer 3]])] methodProgram
      objectMachine)
    (.completed (.tuple [.integer 4, .integer 7])),
  expect "Interpreter: a method call on an object runs the method of the program"
    (fun _ => outcomeOf [.returnStatement (call (.member "box" "value"))] methodProgram objectMachine)
    (.completed (.integer 4)),
  expect "Interpreter: a method with the wrong number of arguments or without a function is stuck"
    (fun _ => [outcomeOf [.returnStatement (call "add")] methodProgram objectMachine,
      outcomeOf [.returnStatement (call "broken")] methodProgram objectMachine])
    [.stuck "the number of arguments does not match the parameters", .stuck "the declaration is not a function"],
  expect "Interpreter: withLock writes the closure parameter back and returns the closure result"
    (fun _ => outcomeOf [
      .binding .letKeyword "result" none (counterLock [.assignment "value" (integer 2), .returnStatement (integer 5)]),
      .expression (counterLock [.assignment "value" (.binaryOperator "value" "+" (integer 1))]),
      .returnStatement (.tuple ["result", "counter"])
    ] {} counterMachine)
    (.completed (.tuple [.integer 5, .integer 3])),
  expect "Interpreter: withLock writes the closure parameter back when the closure throws"
    (fun _ => let evaluation := lockEvaluation [.assignment "value" (integer 9), .throwStatement (text "failure")]
      (evaluation.1, evaluation.2.locals.lookup "counter"))
    (.thrown (.string "failure"), some (.integer 9)),
  expect "Interpreter: withLock passes traps and stuck evaluations and rejects break, continue, and arguments"
    (fun _ => [(lockEvaluation [.expression (call "preconditionFailure" [text "stop"])]).1,
      (lockEvaluation [.returnStatement "missing"]).1, (lockEvaluation [.breakStatement]).1,
      (lockEvaluation [.continueStatement]).1, (lockEvaluation [] [integer 1]).1])
    [.trapped "stop", .stuck "cannot read the place", .stuck "break or continue is outside of a loop",
      .stuck "break or continue is outside of a loop", .stuck "withLock takes no arguments"],
  expect "Interpreter: an assignment to _ discards the value"
    (fun _ => outcomeOf [.assignment "_" (integer 1), .returnStatement (integer 2)])
    (.completed (.integer 2)),
  expect "Interpreter: an identifier that is not local reads a field of a self record"
    (fun _ => outcomeOf [.returnStatement "value"] {} (withLocals [("self", .record [("value", .integer 3)])]))
    (.completed (.integer 3)),
  expect "Interpreter: an identifier that is not local reads a field of a self reference"
    (fun _ => outcomeOf [.returnStatement "value"] {}
      { locals := [("self", .reference 0)], heap := fun _ => .record [("value", .integer 4)] })
    (.completed (.integer 4)),
  expect "Interpreter: a self reference to a value that is not a record cannot be read"
    (fun _ => outcomeOf [.returnStatement "value"] {} (withLocals [("self", .reference 0)]))
    (.stuck "cannot read the place"),
  expect "Interpreter: a self value that is not a record cannot be read"
    (fun _ => outcomeOf [.returnStatement "value"] {} (withLocals [("self", .integer 1)]))
    (.stuck "cannot read the place"),
  expect "Interpreter: an assignment changes a field of a local record"
    (fun _ => outcomeOf [.assignment (.member "box" "value") (integer 2), .returnStatement (.member "box" "value")] {}
      (withLocals [("box", .record [("value", .integer 1)])]))
    (.completed (.integer 2)),
  expect "Interpreter: tuple members, || and == on Boolean values"
    (fun _ => outcomeOf [.returnStatement (.tuple [.member "pair" "0", .member "pair" "1",
      .binaryOperator (boolean false) "||" (boolean true), .binaryOperator (boolean false) "==" (boolean true)])] {}
      (withLocals [("pair", .tuple [.integer 1, .integer 2])]))
    (.completed (.tuple [.integer 1, .integer 2, .boolean true, .boolean false])),
  expect "Interpreter: static calls of unknown functions or of unsupported types are stuck"
    (fun _ => [outcomeOf [.returnStatement (call (.member (.typeReference (.named "Missing" [])) "function"))],
      outcomeOf [.returnStatement (call (.member (.typeReference (.array "Int")) "function"))]])
    [.stuck "unknown static function", .stuck "unsupported static function call"],
  expect "Interpreter: an initializer argument without a label is stuck"
    (fun _ => outcomeOf [.returnStatement (call (.typeReference "State") [integer 1])])
    (.stuck "an initializer argument has no label"),
  expect "Interpreter: filter passes each kind of failure"
    (fun _ => [filterOver [.integer 1] (integer 1), filterOver [.integer 1] (.typeReference "State"),
      filterOver [.integer 1] (call "preconditionFailure" [text "stop"]),
      filterOver [.integer 1] (.tryOperator .propagate (call (.member "other" "next"))) iteratorMachine,
      filterOver [.integer 1, .integer 2] (.binaryOperator "element" "==" (integer 1)),
      filterOver [.tuple [.integer 1], .integer 2] (trueAfter (.member "element" "0")),
      filterOver [.integer 1, .integer 2]
        (trueAfter (call "precondition" [Expr.binaryOperator "element" "==" (integer 1), text "stop"])),
      filterOver [.iterator 0, .iterator 1] (trueAfter (.tryOperator .propagate (call (.member "element" "next"))))
        iteratorMachine])
    [.stuck "the filter closure did not give a Boolean value", .stuck "a type is not a value", .trapped "stop",
      .thrown (.string "boom"), .completed (.array [.integer 1]), .stuck "the value has no such member",
      .trapped "stop", .thrown (.string "boom")],
  expect "Interpreter: filter on a value that is not an array is stuck"
    (fun _ => (runBody {} (.lines [.returnStatement (callWithTrailingClosure (.member "elements" "filter") []
      (.mk (.parameters ["element"]) (.inline (.expression (boolean true)))))])
      (withLocals [("elements", .integer 1)])).1)
    (.stuck "the filter receiver is not an array"),
  expect "Interpreter: next gives each step and advances only its own iterator"
    (fun _ => iteratorSteps)
    [.completed (.some (.integer 1)), .completed .none, .thrown (.string "boom"), .completed .none,
      .completed .none],
  expect "Interpreter: tuple and literal patterns do not match other values"
    (fun _ => (Pattern.bindings (.tuple []) (.integer 1), Pattern.bindings (.literal (.boolean true)) (.integer 1)))
    (none, none),
  expect "Interpreter: await, a type as a value, and a body with one expression"
    (fun _ => [outcomeOf [.returnStatement (.awaitOperator (integer 1))],
      outcomeOf [.returnStatement (.typeReference "State")], outcomeOf [.expression (integer 5)]])
    [.completed (.integer 1), .stuck "a type is not a value", .completed (.integer 5)],
  expect "Interpreter: a trap passes through an enclosing expression"
    (fun _ => outcomeOf [.returnStatement (.member (call "preconditionFailure" [text "stop"]) "count")])
    (.trapped "stop"),
  expect "Interpreter: a stuck evaluation passes through an enclosing expression"
    (fun _ => outcomeOf [.returnStatement (.member (.closure (.mk .none (.lines []))) "count")])
    (.stuck "a closure is not a value"),
  expect "Interpreter: an assignment to a literal is stuck"
    (fun _ => outcomeOf [.assignment nilLiteral (integer 1)])
    (.stuck "the assignment target is not a place"),
  expect "Interpreter: setFirst on an empty list gives an empty list"
    (fun _ => setFirst [] "name" (.integer 1)) [],
  expect "Interpreter: a class instance stores its fields on the heap"
    (fun _ => outcomeOf [.binding .letKeyword "box" none (call "Box"), .returnStatement (.member "box" "value")]
      boxProgram)
    (.completed (.integer 1)),
  expect "Interpreter: a write through a reference changes only that object"
    (fun _ => outcomeOf [
      .binding .letKeyword "first" none (call "Box"),
      .binding .letKeyword "second" none (call "Box"),
      .assignment (.member "first" "value") (integer 2),
      .returnStatement (.tuple [.member "first" "value", .member "second" "value"])
    ] boxProgram)
    (.completed (.tuple [.integer 2, .integer 1])),
  expect "Interpreter: a read through a dangling reference is stuck"
    (fun _ => outcomeOf [.returnStatement (.member "dangling" "value")] {} (withLocals [("dangling", .reference 9)]))
    (.stuck "the value has no such member"),
  expect "Interpreter: a read of a field of an integer is stuck"
    (fun _ => outcomeOf [.returnStatement (.member "number" "value")] {} (withLocals [("number", .integer 1)]))
    (.stuck "the value has no such member"),
  expect "Interpreter: a write through a dangling reference is stuck"
    (fun _ => outcomeOf [.assignment (.member "dangling" "value") (integer 1)] {}
      (withLocals [("dangling", .reference 9)]))
    (.stuck "cannot write the place"),
  expect "Interpreter: a write of a field of an integer is stuck"
    (fun _ => outcomeOf [.assignment (.member "number" "value") (integer 1)] {} (withLocals [("number", .integer 1)]))
    (.stuck "cannot write the place"),
  expect "Interpreter: a read of an unknown name is stuck"
    (fun _ => outcomeOf [.returnStatement "missing"]) (.stuck "cannot read the place"),
  expect "Interpreter: integer and string literals"
    (fun _ => outcomeOf [.returnStatement (.tuple [integer 3, text "word"])])
    (.completed (.tuple [.integer 3, .string "word"])),
  expect "Interpreter: the prefix operator ! on an integer is stuck"
    (fun _ => outcomeOf [.returnStatement (.prefixOperator "!" (integer 1))])
    (.stuck "unsupported prefix operator"),
  expect "Interpreter: === compares references"
    (fun _ => outcomeOf [.returnStatement (.tuple [
      .binaryOperator "left" "===" "right", .binaryOperator "left" "===" "other"])] {}
      (withLocals [("left", .reference 1), ("right", .reference 1), ("other", .reference 2)]))
    (.completed (.tuple [.boolean true, .boolean false])),
  expect "Interpreter: an unsupported binary operator is stuck"
    (fun _ => outcomeOf [.returnStatement (.binaryOperator (integer 1) "-" (integer 2))])
    (.stuck "unsupported binary operator"),
  expect "Interpreter: a call of a named value returns the value"
    (fun _ => outcomeOf [.returnStatement (call "shared")] { values := [("shared", .integer 5)] })
    (.completed (.integer 5)),
  expect "Interpreter: a call of an unknown function is stuck"
    (fun _ => outcomeOf [.returnStatement (call "unknown")]) (.stuck "unknown function"),
  expect "Interpreter: a true precondition continues"
    (fun _ => outcomeOf [.expression (call "precondition" [boolean true, text "message"]),
      .returnStatement (integer 1)])
    (.completed (.integer 1)),
  expect "Interpreter: a false precondition traps"
    (fun _ => outcomeOf [.expression (call "precondition" [boolean false, text "message"]),
      .returnStatement (integer 1)])
    (.trapped "message"),
  expect "Interpreter: a function call with unsupported arguments is stuck"
    (fun _ => outcomeOf [.returnStatement (call "unknown" [integer 1])]) (.stuck "unsupported function call"),
  expect "Interpreter: insert puts an element at the index"
    (fun _ => outcomeOf [
      .expression (call (.member "items" "insert") [integer 2, labeled "at" (integer 1)]),
      .returnStatement "items"
    ] {} (withLocals [("items", .array [.integer 1, .integer 3])]))
    (.completed (.array [.integer 1, .integer 2, .integer 3])),
  expect "Interpreter: popLast removes and returns the last element"
    (fun _ => outcomeOf [
      .binding .letKeyword "last" none (call (.member "items" "popLast")),
      .returnStatement (.tuple ["last", "items"])
    ] {} (withLocals [("items", .array [.integer 1, .integer 2])]))
    (.completed (.tuple [.some (.integer 2), .array [.integer 1]])),
  expect "Interpreter: popLast on an empty array returns nil"
    (fun _ => outcomeOf [.returnStatement (call (.member "items" "popLast"))] {} (withLocals [("items", .array [])]))
    (.completed .none),
  expect "Interpreter: resume records each kind of resumption in order"
    (fun _ => resumptions)
    [.returning (.opaque 1) .unit, .returning (.opaque 1) (.integer 2), .throwing (.opaque 1) (.integer 3)],
  expect "Interpreter: an unsupported method call is stuck"
    (fun _ => outcomeOf [.returnStatement (call (.member "items" "count"))] {} (withLocals [("items", .array [])]))
    (.stuck "unsupported method call"),
  expect "Interpreter: removeAll with === removes only the identical reference"
    (fun _ => outcomeOf [.expression (identicalClosure "removeAll"), .returnStatement "waiters"] {} waiters)
    (.completed (.array [.reference 2, .integer 3])),
  expect "Interpreter: an unsupported method with a trailing closure is stuck"
    (fun _ => outcomeOf [.expression (identicalClosure "removeFirst"), .returnStatement "waiters"] {} waiters)
    (.stuck "unsupported method call with a trailing closure"),
  expect "Interpreter: a method call on an unknown receiver is stuck"
    (fun _ => outcomeOf [.returnStatement (call (.member "missing" "next"))]) (.stuck "cannot read the place"),
  expect "Interpreter: a method call on a literal receiver is stuck"
    (fun _ => outcomeOf [.returnStatement (call (.member nilLiteral "next"))]) (.stuck "unsupported method call"),
  expect "Interpreter: a mutating method call on a literal receiver is stuck"
    (fun _ => outcomeOf [.returnStatement (call (.member (.array [integer 1]) "popLast"))])
    (.stuck "the receiver is not a place"),
  expect "Interpreter: a payload-free pattern matches only its own case"
    (fun _ => (Pattern.bindings (.enumCase "none" []) .none, Pattern.bindings (.enumCase "none" []) (.some .unit)))
    (some [], none),
  expect "Interpreter: an enum pattern does not match a value that is not an enum case"
    (fun _ => Pattern.bindings (.enumCase "none" []) (.integer 1)) none,
  expect "Interpreter: a pattern with more payload than the value does not match"
    (fun _ => Pattern.bindings (.enumCase "some" [.valueBinding "wrapped"]) (.enumCase "some" [])) none,
  expect "Interpreter: guard case binds the payload"
    (fun _ => matchSome (.some (.integer 5))) (.completed (.integer 5)),
  expect "Interpreter: guard case runs the else body when the pattern does not match"
    (fun _ => matchSome .none) (.completed (.integer 0)),
  expect "Interpreter: while with continue drains the array"
    (fun _ => outcomeOf (drainLoop [.continueStatement]) (loopProgram 10) threeItems)
    (.completed (.array [])),
  expect "Interpreter: while with a plain body drains the array"
    (fun _ => outcomeOf (drainLoop [.blankLine]) (loopProgram 10) threeItems)
    (.completed (.array [])),
  expect "Interpreter: break leaves the loop"
    (fun _ => outcomeOf (drainLoop [.breakStatement]) (loopProgram 10) threeItems)
    (.completed (.array [.integer 1, .integer 2])),
  expect "Interpreter: return leaves the loop and the function"
    (fun _ => outcomeOf (drainLoop [.returnStatement "item"]) (loopProgram 10) threeItems)
    (.completed (.integer 3)),
  expect "Interpreter: a loop that needs more iterations than the limit is stuck"
    (fun _ => outcomeOf (drainLoop [.continueStatement]) (loopProgram 2) threeItems)
    (.stuck "the loop limit is too small"),
  expect "Interpreter: break leaves a switch case"
    (fun _ => outcomeOf [
      .switchStatement (integer 1) [.mk [.valueBinding "value"] (.inline .breakStatement)],
      .returnStatement (integer 2)
    ])
    (.completed (.integer 2)),
  expect "Interpreter: a guard body that does not exit is stuck"
    (fun _ => outcomeOf [.guardStatement (.expression (boolean false)) (.lines []), .returnStatement (integer 1)])
    (.stuck "the guard body did not exit"),
  expect "Interpreter: an implicit member is a payload-free enum case"
    (fun _ => outcomeOf [.returnStatement (.implicitMember "none")]) (.completed .none),
  expect "Interpreter: a call of an implicit member makes an enum case with a payload"
    (fun _ => outcomeOf [.returnStatement (call (.implicitMember "some") [integer 1])])
    (.completed (.some (.integer 1))),
  expect "Interpreter: a call of a literal is stuck"
    (fun _ => outcomeOf [.returnStatement (call (integer 1))]) (.stuck "unsupported call"),
  expect "Interpreter: a closure is not a value"
    (fun _ => outcomeOf [.returnStatement (.closure (.mk .none (.lines [])))]) (.stuck "a closure is not a value"),
  expect "Interpreter: an array literal"
    (fun _ => outcomeOf [.returnStatement (.array [integer 1, integer 2])])
    (.completed (.array [.integer 1, .integer 2])),
  expect "Interpreter: try! traps when the operand throws"
    (fun _ => outcomeOf [.returnStatement (.tryOperator .force (call (.member "base" "next")))] {} failingIterators)
    (.trapped "try! found an error"),
  expect "Interpreter: try passes the thrown error"
    (fun _ => outcomeOf [.returnStatement (.tryOperator .propagate (call (.member "base" "next")))] {}
      failingIterators)
    (.thrown (.string "boom")),
  expect "Interpreter: a condition that is not a Boolean value is stuck"
    (fun _ => outcomeOf [.guardStatement (.expression (integer 1)) (.inline (.returnStatement (integer 0)))])
    (.stuck "the condition is not a Boolean value"),
  expect "Interpreter: an optional binding of a value that is not an Optional value is stuck"
    (fun _ => outcomeOf [.guardStatement (.optionalBinding "value" (integer 1)) (.inline (.returnStatement (integer 0)))])
    (.stuck "the bound value is not an Optional value"),
  expect "Interpreter: a defer statement is stuck"
    (fun _ => outcomeOf [.deferStatement (.lines []), .returnStatement (integer 1)])
    (.stuck "unsupported defer statement"),
  expect "Interpreter: a do statement is stuck"
    (fun _ => outcomeOf [.doCatch [] [], .returnStatement (integer 1)])
    (.stuck "unsupported do statement"),
  expect "Interpreter: a switch without a matching case is stuck"
    (fun _ => outcomeOf [.switchStatement (integer 1) [.mk [.enumCase "none" []] (.inline .breakStatement)]])
    (.stuck "no case matches the value"),
  expect "Interpreter: a body without return returns the unit value"
    (fun _ => outcomeOf [.blankLine, .blankLine]) (.completed .unit),
  expect "Interpreter: break outside of a loop or a switch is stuck"
    (fun _ => outcomeOf [.breakStatement, .blankLine]) (.stuck "break is outside of a loop or a switch"),
  expect "Interpreter: continue outside of a loop is stuck"
    (fun _ => outcomeOf [.continueStatement, .blankLine]) (.stuck "continue is outside of a loop"),
  expect "Interpreter: a trap ends the body"
    (fun _ => outcomeOf [.expression (call "preconditionFailure" [text "stop"]), .returnStatement (integer 1)])
    (.trapped "stop"),
  expect "Interpreter: a throw ends the body"
    (fun _ => outcomeOf [.throwStatement (text "failure"), .returnStatement (integer 1)])
    (.thrown (.string "failure"))
]

end Tests.Interpreter
