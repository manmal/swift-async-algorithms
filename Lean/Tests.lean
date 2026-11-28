import Tests.Framework
import Tests.Printer
import Tests.Interpreter
import Tests.Shells
import Tests.Transpiler.Samples
import Tests.Transpiler.Output
import Tests.Transpiler.Errors
import Tests.Transpiler.Axioms
import Tests.Transpiler.Units
import Tests.Transpiler.Validation

/-!
# Tooling Test Suite Root

In this file, we import all compile-time and runtime test modules and combine every pure unit test into `Tests.all`.
Compile-time modules (`Tests.Transpiler.Samples`, `Errors`, `Axioms`, and `Validation`) execute during `lake build` via `derive_swift`, `certify_swift`, and `#guard_msgs`.
Runtime unit tests in `Tests.all` and IO comparisons in `Tests.Shells` execute under `CoverageReport` (`./coverage.sh`).

Main definitions:
- `Tests.all`: combined list of all pure printer, interpreter, transpiler-output, and transpiler-unit tests.
-/

namespace Tests

/--
The coverage test runner evaluates every `Test` in `Tests.all` during `coverage run`.
-/
def all : List Test :=
  Printer.tests ++ Interpreter.tests ++ Transpiler.Output.tests ++ Transpiler.Units.tests

end Tests
