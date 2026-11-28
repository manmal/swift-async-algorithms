import Swift.Interpreter

/-!
# Lightweight Test Framework

In this file, we define the `Test` record and the `expect` helper used by every runtime test list in `Tests/`.
Each test wraps its computation in a `Unit → Bool` thunk so `CoverageReport` executes every branch at runtime after stderr capture starts.

Main definitions:
- `Test`: pairs a descriptive test name with a lazy pass predicate.
- `expect`: compares a lazy actual value against an expected value using `BEq`.
-/

open Swift

namespace Tests

/--
The test runner stores each unit test as a `name` and a lazy `passes` thunk evaluated during `coverage run`.
-/
structure Test where
  /-- The human-readable test label printed on failure. -/
  name : String
  /-- Thunk that executes the test case at runtime and returns `true` if it passed. -/
  passes : Unit → Bool

/--
You call `expect` to create one `Test` that evaluates `actual ()` lazily and compares it with `expected` using `==`.
-/
def expect {Result : Type} [BEq Result] (name : String) (actual : Unit → Result) (expected : Result) :
    Test where
  name := name
  passes := fun _ => actual () == expected

end Tests
