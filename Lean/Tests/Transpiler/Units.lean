import Tests.Framework
import Tests.Transpiler.Samples

/-!
# Transpiler Unit Tests

In this file, we define runtime unit tests for `Transpiler.Names`, `Transpiler.Encode`, `Transpiler.Lemmas`, `Transpiler.Component`, `Transpiler.Translate`, and derived `swiftDenotation` evaluation.
These tests verify concrete transpiler behavior and maintain 100% branch coverage across every measured transpiler module.

Main definitions:
- `denotationTests`, `roundTripTests`, `namesTests`, `encodeTests`, `filterTests`, and `translateTests`: grouped unit test lists.
- `Tests.Transpiler.Units.tests`: combined list added to `Tests.all`.
-/

open Swift Transpiler

namespace Tests.Transpiler.Units

/--
The unit tests call `printAll` to render a list of `Swift.Decl` values at indentation level `0`.
-/
def printAll (declarations : List Decl) : String :=
  Decl.printLines 0 declarations

/--
The unit tests call `describeResult` to flatten an `Except String String` into plain text or `"error: ..."` for `expect` comparisons.
-/
def describeResult : Except String String → String
  | .ok text => text
  | .error message => "error: " ++ message

/--
The unit tests call `roundTrip` to re-translate a quoted `ComponentTerm` through `DeclarationTerm.toSwift` and print its declarations, generic parameters, and conformances.
-/
def roundTrip (term : ComponentTerm) (component : Component) : String :=
  describeResult ((term.declarations.mapM fun (declaration : DeclarationTerm) =>
    declaration.toSwift term.context).map fun declarations =>
      printAll declarations ++ printAll (component.genericParameters.map fun parameter => .enumCase parameter.print []) ++
        printAll component.conformances)

/--
The unit tests call `expectedRoundTrip` to format the corresponding declarations stored directly on `component` and `term`.
-/
def expectedRoundTrip (term : ComponentTerm) (component : Component) : String :=
  printAll (component.types ++ component.functions.map (·.declaration)) ++
    printAll (term.genericParameters.map fun parameter => .enumCase parameter.print []) ++
    printAll term.sendableExtensions

/--
The unit tests use `bufferState` as a non-empty open `Buffer.State Nat String` fixture.
-/
def bufferState : Buffer.State Nat String :=
  { pending := some 4, delivered := 2, label := "busy" }

/--
The unit tests use `closedState` as a closed `Buffer.State Nat String` fixture.
-/
def closedState : Buffer.State Nat String :=
  { bufferState with isOpen := false }

/--
The unit tests use `emptyState` as the default empty `Buffer.State Nat String` fixture.
-/
def emptyState : Buffer.State Nat String :=
  {}

/--
The unit tests use `queueWaiters` as a three-element `Queue.Waiter` fixture for `filter` tests.
-/
def queueWaiters : List Queue.Waiter :=
  [{ identifier := 1, label := "first" }, { identifier := 2, label := "second" }, { identifier := 1, label := "third" }]

/--
The unit tests call `validates` to check at runtime that `denotation arguments` equals `.completed (encode result)`.
-/
def validates {Result : Type} [Encode Result] (denotation : List Value → Outcome Value) (arguments : List Value)
    (result : Result) : Bool :=
  denotation arguments == .completed (encode result)

/--
The unit tests run `denotationTests` to execute derived `swiftDenotation` functions on sample inputs and check `denoteFunction` error paths.
-/
def denotationTests : List Test := [
  expect "Denotation: Buffer.transition offer with an empty buffer"
    (fun _ => validates Buffer.transition.swiftDenotation
      [encode ({} : Buffer.State Nat String), encode (Buffer.Event.offer 3 : Buffer.Event Nat String)]
      (Buffer.transition ({} : Buffer.State Nat String) (.offer 3))) true,
  expect "Denotation: Buffer.transition offer on a closed buffer"
    (fun _ => validates Buffer.transition.swiftDenotation
      [encode ({ isOpen := false } : Buffer.State Nat String), encode (Buffer.Event.offer 3 : Buffer.Event Nat String)]
      (Buffer.transition ({ isOpen := false } : Buffer.State Nat String) (.offer 3))) true,
  expect "Denotation: Buffer.transition take"
    (fun _ => validates Buffer.transition.swiftDenotation [encode bufferState, encode (Buffer.Event.take : Buffer.Event Nat String)]
      (Buffer.transition bufferState .take)) true,
  expect "Denotation: Buffer.transition close"
    (fun _ => validates Buffer.transition.swiftDenotation
      [encode bufferState, encode (Buffer.Event.close "done" : Buffer.Event Nat String)]
      (Buffer.transition bufferState (.close "done"))) true,
  expect "Denotation: Buffer.transition fail"
    (fun _ => validates Buffer.transition.swiftDenotation
      [encode bufferState, encode (Buffer.Event.fail "broken" : Buffer.Event Nat String)]
      (Buffer.transition bufferState (.fail "broken"))) true,
  expect "Denotation: Buffer.outcome on an open and on a closed buffer"
    (fun _ => (validates Buffer.outcome.swiftDenotation [encode bufferState, encode "failure"]
        (Buffer.outcome bufferState "failure"),
      validates Buffer.outcome.swiftDenotation [encode closedState, encode "failure"]
        (Buffer.outcome closedState "failure"))) (true, true),
  expect "Denotation: Buffer.unwrap and Buffer.describe"
    (fun _ => (validates Buffer.unwrap.swiftDenotation [encode (Except.ok 5 : Except String Nat), encode 0]
        (Buffer.unwrap (Except.ok 5 : Except String Nat) 0),
      validates Buffer.unwrap.swiftDenotation [encode (Except.error "no" : Except String Nat), encode 0]
        (Buffer.unwrap (Except.error "no" : Except String Nat) 0),
      validates Buffer.describe.swiftDenotation [encode bufferState] (Buffer.describe bufferState),
      validates Buffer.describe.swiftDenotation [encode emptyState] (Buffer.describe emptyState))) (true, true, true, true),
  expect "Denotation: Queue list functions"
    (fun _ => [validates Queue.firstOrNone.swiftDenotation [encode [1, 2]] (Queue.firstOrNone [1, 2]),
      validates Queue.firstOrNone.swiftDenotation [encode ([] : List Nat)] (Queue.firstOrNone ([] : List Nat)),
      validates Queue.dropHead.swiftDenotation [encode [1, 2]] (Queue.dropHead [1, 2]),
      validates Queue.dropHead.swiftDenotation [encode ([] : List Nat)] (Queue.dropHead ([] : List Nat)),
      validates Queue.keepAll.swiftDenotation [encode [1, 2]] (Queue.keepAll [1, 2]),
      validates Queue.keepAll.swiftDenotation [encode ([] : List Nat)] (Queue.keepAll ([] : List Nat)),
      validates Queue.remaining.swiftDenotation [encode queueWaiters, encode 1] (Queue.remaining queueWaiters 1),
      validates Queue.labelled.swiftDenotation [encode queueWaiters, encode "second"]
        (Queue.labelled queueWaiters "second"),
      validates Queue.total.swiftDenotation [encode [1, 2], encode [3]] (Queue.total [1, 2] [3]),
      validates Queue.enqueue.swiftDenotation [encode [1, 2], encode 3] (Queue.enqueue [1, 2] 3),
      validates Queue.push.swiftDenotation [encode [3], encode 1, encode 2] (Queue.push [3] 1 2),
      validates Queue.hasElements.swiftDenotation [encode [3]] (Queue.hasElements [3]),
      validates Queue.pick.swiftDenotation [encode [7], encode 0] (Queue.pick [7] 0),
      validates Queue.pick.swiftDenotation [encode ([] : List Nat), encode 0] (Queue.pick ([] : List Nat) 0),
      validates Queue.countOf.swiftDenotation [encode queueWaiters, encode 2] (Queue.countOf queueWaiters 2)])
    (List.replicate 15 true),
  expect "Denotation: Signal and Relay"
    (fun _ => [validates Signal.invert.swiftDenotation [encode Signal.Level.low] (Signal.invert .low),
      validates Signal.invert.swiftDenotation [encode Signal.Level.high] (Signal.invert .high),
      validates Relay.forward.swiftDenotation [encode ({ level := .low, last := none } : Relay.State Nat), encode 3]
        (Relay.forward ({ level := .low, last := none } : Relay.State Nat) 3),
      validates Manual.choose.swiftDenotation [encode true, encode 3] (Manual.choose true 3),
      validates Manual.choose.swiftDenotation [encode false, encode 3] (Manual.choose false 3)])
    (List.replicate 5 true),
  expect "Denotation: a wrong number of arguments is stuck"
    (fun _ => Manual.choose.swiftDenotation [encode true])
    (.stuck "the number of arguments does not match the parameters"),
  expect "Denotation: a declaration that is not a function is stuck"
    (fun _ => denoteFunction {} .blankLine []) (.stuck "the declaration is not a function")
]

/--
The unit tests run `roundTripTests` to verify that re-translating each sample `swiftComponentTerm` reproduces its stored `swiftComponent`.
-/
def roundTripTests : List Test := [
  expect "Translate: BufferCore round trip" (fun _ => roundTrip Buffer.swiftComponentTerm Buffer.swiftComponent)
    (expectedRoundTrip Buffer.swiftComponentTerm Buffer.swiftComponent),
  expect "Translate: QueueCore round trip" (fun _ => roundTrip Queue.swiftComponentTerm Queue.swiftComponent)
    (expectedRoundTrip Queue.swiftComponentTerm Queue.swiftComponent),
  expect "Translate: SignalCore round trip" (fun _ => roundTrip Signal.swiftComponentTerm Signal.swiftComponent)
    (expectedRoundTrip Signal.swiftComponentTerm Signal.swiftComponent),
  expect "Translate: RelayCore round trip" (fun _ => roundTrip Relay.swiftComponentTerm Relay.swiftComponent)
    (expectedRoundTrip Relay.swiftComponentTerm Relay.swiftComponent),
  expect "Translate: ManualCore round trip" (fun _ => roundTrip Manual.swiftComponentTerm Manual.swiftComponent)
    (expectedRoundTrip Manual.swiftComponentTerm Manual.swiftComponent),
  expect "Translate: NestedCore round trip" (fun _ => roundTrip Nested.swiftComponentTerm Nested.swiftComponent)
    (expectedRoundTrip Nested.swiftComponentTerm Nested.swiftComponent)
]

/--
The unit tests run `namesTests` to check `isSwiftIdentifier`, `localBase`, and `freshName`.
-/
def namesTests : List Test := [
  expect "Names: identifiers" (fun _ => [isSwiftIdentifier "value", isSwiftIdentifier "", isSwiftIdentifier "self",
    isSwiftIdentifier "9lives", isSwiftIdentifier "has space"]) [true, false, false, false, false],
  expect "Names: local bases" (fun _ => [localBase "count✝", localBase "default", localBase "✝", localBase "a.b"])
    ["count", "defaultValue", "value", "ab"],
  expect "Names: fresh names avoid taken names" (fun _ => [freshName [] "count", freshName ["count"] "count",
    freshName ["count", "count2"] "count"]) ["count", "count2", "count3"]
]

/--
The unit tests run `encodeTests` to check `Encode` on `Option`, `Except`, `Unit`, pairs, and lists.
-/
def encodeTests : List Test := [
  expect "Encode: optional values" (fun _ => [encode (some 1), encode (none : Option Nat)])
    [.enumCase "some" [.integer 1], .enumCase "none" []],
  expect "Encode: results" (fun _ => [encode (Except.ok 1 : Except String Nat), encode (Except.error "no" : Except String Nat)])
    [.enumCase "success" [.integer 1], .enumCase "failure" [.string "no"]],
  expect "Encode: unit, pairs, and lists" (fun _ => [encode (), encode (true, "text"), encode [1, 2]])
    [.tuple [], .tuple [.boolean true, .string "text"], .array [.integer 1, .integer 2]]
]

/--
The unit tests pass `selector` to `filterMapped` to trigger `false`, non-Boolean, `.thrown`, `.trapped`, `.stuck`, and `true` branches.
-/
def selector : Nat → Outcome Value
  | 0 => .completed (.boolean false)
  | 1 => .completed (.integer 1)
  | 2 => .thrown (.string "thrown")
  | 3 => .trapped "trapped"
  | 4 => .stuck "stuck"
  | _ => .completed (.boolean true)

/--
The unit tests run `filterTests` to exercise every branch of `Transpiler.filterMapped` and `Transpiler.separated []`.
-/
def filterTests : List Test := [
  expect "Lemmas: filterMapped keeps and drops" (fun _ => filterMapped selector .integer [5, 0, 6])
    (.completed [.integer 5, .integer 6]),
  expect "Lemmas: filterMapped reports the first failure of each kind"
    (fun _ => [filterMapped selector .integer [1], filterMapped selector .integer [2],
      filterMapped selector .integer [3], filterMapped selector .integer [4]])
    [.stuck "the filter closure did not give a Boolean value", .thrown (.string "thrown"), .trapped "trapped",
      .stuck "stuck"],
  expect "Lemmas: filterMapped passes a failure from the rest of the list"
    (fun _ => [filterMapped selector .integer [5, 2], filterMapped selector .integer [5, 3],
      filterMapped selector .integer [5, 4]])
    [.thrown (.string "thrown"), .trapped "trapped", .stuck "stuck"],
  expect "Component: separated declarations" (fun _ => (separated []).length) 0
]

/--
The unit tests pass `context` (`SampleCore<Element>`) to `Term.toExpr` and `Term.toStatements`.
-/
def context : Context :=
  { swiftName := "SampleCore", parameters := ["Element"] }

/--
The unit tests call `expression` to translate one `Term` with `Term.toExpr` and print it or return `"error: ..."`.
-/
def expression (term : Term) : String :=
  describeResult ((term.toExpr context).map (Expr.print 0))

/--
The unit tests call `statements` to translate one `Term` with `Term.toStatements` and print the statements or return `"error: ..."`.
-/
def statements (term : Term) : String :=
  describeResult ((term.toStatements context).map (Stmt.printLines 0))

/--
The unit tests use `anyFilter` as a minimal `.filter` term to test `Term.containsFilter` recursion.
-/
def anyFilter : Term :=
  .filter "element" (.boolean true) (.reference "elements")

/--
The unit tests use `body` (`.reference "result"`) as the arm body inside `listMatch` tests.
-/
def body : Term :=
  .reference "result"

/--
The unit tests call `listMatch` to translate a single-discriminant list match on `"elements"`.
-/
def listMatch (alternatives : List Alternative) : String :=
  statements (.matchTerm [.reference "elements"] alternatives)

/--
The unit tests run `translateTests` to cover `Transpiler.Translate` error cases, parenthesization, `Sendable` parameter collection, and list-match lowering.
-/
def translateTests : List Test := [
  expect "Translate: Except with a concrete error type is rejected"
    (fun _ => describeResult ((TypeTerm.except .string .boolean).toSwift context |>.map Ty.print))
    "error: Except needs a type parameter or Empty as the error type, because Swift Result needs an Error type",
  expect "Translate: Except with Empty as the error type gives no Error constraint"
    (fun _ => (TypeTerm.except .empty (.parameter "Element")).failureParameters) [],
  expect "Translate: or, pair projections, and cons chains"
    (fun _ => [expression (.binary .or (.boolean true) (.boolean false)),
      expression (.first (.reference "pair")), expression (.second (.binary .append (.reference "a") (.reference "b"))),
      expression (.cons (.reference "head") (.reference "tail")),
      expression (.cons (.reference "first") (.cons (.reference "second") (.reference "tail")))])
    ["true || false", "pair.0", "(a + b).1", "[head] + tail", "[first, second] + tail"],
  expect "Translate: a list literal needs no parentheses as a member base, a cons with a tail does"
    (fun _ => [expression (.length (.cons (.reference "head") .nil)),
      expression (.length (.cons (.reference "head") (.reference "tail"))),
      expression (.length (.cons (.reference "first") (.cons (.reference "second") .nil)))])
    ["[head].count", "([head] + tail).count", "[first, second].count"],
  expect "Translate: Sendable requirements collect the type parameters of every kind of type"
    (fun _ => TypeTerm.parameterNamesAll [.pair (.parameter "First") .boolean, .list (.parameter "Second"),
      .except (.parameter "Third") .unit, .component "State" [.parameter "Fourth"], .natural])
    ["First", "Second", "Third", "Fourth"],
  expect "Translate: a filter anywhere in a condition needs parentheses"
    (fun _ => [anyFilter, .enumCase "some" [anyFilter], .pair .unit anyFilter, .cons .unit anyFilter,
      .structure .boolean [("flag", .unit), ("other", anyFilter)], .first anyFilter, .second anyFilter,
      .isEmpty anyFilter, .length anyFilter, .structure .boolean [], .pair .unit .unit].map Term.containsFilter)
    [true, true, true, true, true, true, true, true, true, false, false],
  expect "Translate: match, if, and let outside of a tail position are rejected"
    (fun _ => [expression (.matchTerm [] []), expression (.ifThenElse (.boolean true) .unit .unit),
      expression (.letTerm "name" .unit .unit .unit)])
    ["error: a match occurs outside of a tail position; only a function body, a match arm, an if branch, or a let body can contain it",
      "error: an if occurs outside of a tail position; only a function body, a match arm, an if branch, or a let body can contain it",
      "error: a let occurs outside of a tail position; only a function body, a match arm, an if branch, or a let body can contain it"],
  expect "Translate: a list pattern inside of another pattern is rejected"
    (fun _ => describeResult ((PatternTerm.enumCase "some" [.nil]).toSwift.map Pattern.print))
    "error: a list pattern occurs inside of another pattern or in a match with more than one discriminant",
  expect "Translate: list matches with each kind of head and tail"
    (fun _ => [listMatch [.mk [.cons (.binding "head") (.binding "tail")] body, .mk [.nil] body],
      listMatch [.mk [.cons .wildcard .wildcard] body, .mk [.wildcard] body],
      listMatch [.mk [.nil] body, .mk [.wildcard] body]])
    ["if let head = elements.first {\n  let tail = Array(elements.dropFirst())\n  return result\n} else {\n  return result\n}\n",
      "if let _ = elements.first {\n  return result\n} else {\n  return result\n}\n",
      "if let _ = elements.first {\n  return result\n} else {\n  return result\n}\n"],
  expect "Translate: unsupported list matches are rejected"
    (fun _ => [listMatch [.mk [.cons (.enumCase "some" []) .wildcard] body, .mk [.nil] body],
      listMatch [.mk [.nil, .wildcard] body],
      listMatch [.mk [.nil] body],
      statements (.matchTerm [.reference "first", .reference "second"] [.mk [.nil, .wildcard] body])])
    ["error: a list pattern needs a variable or _ as the head and as the tail",
      "error: a match on a list must have exactly one discriminant",
      "error: a match on a list does not cover the empty and the non-empty list",
      "error: a match on a list must have exactly one discriminant"]
]

/--
The test suite runs `Tests.Transpiler.Units.tests` to combine all six transpiler unit test groups into `Tests.all`.
-/
def tests : List Test :=
  denotationTests ++ roundTripTests ++ namesTests ++ encodeTests ++ filterTests ++ translateTests

end Tests.Transpiler.Units
