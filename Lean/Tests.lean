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

namespace Tests

def all : List Test :=
  Printer.tests ++ Interpreter.tests ++ Transpiler.Output.tests ++ Transpiler.Units.tests

end Tests
