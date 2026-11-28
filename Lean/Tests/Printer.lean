import Tests.Framework
import Swift.Printer
import Swift.Shorthand

/-!
# Swift Printer Unit Tests

In this file, we define targeted unit tests for `Swift.Printer` branches that the generated Swift files do not cover on their own.
The tests cover function types, typed `let` bindings, standalone blank lines, and `if` without `else`.
They also cover trailing closures with arguments, `guard case`, inline `switch` cases, and unlabeled parameters.

Main definitions:
- `Tests.Printer.tests`: list of unit tests added to `Tests.all`.
-/

open Swift

namespace Tests.Printer

/--
The test suite runs `Tests.Printer.tests` to verify `Swift.Printer` formatting edge cases and keep 100% branch coverage on `Swift.Printer`.
-/
def tests : List Test := [
  expect "Printer: a synchronous non-throwing function type"
    (fun _ => Ty.print (.function ["Int"] false .never "Void")) "(Int) -> Void",
  expect "Printer: a binding with a type annotation"
    (fun _ => Stmt.print 0 (.binding .letKeyword "count" (some "Int") (.literal (.integer 1)))) "let count: Int = 1",
  expect "Printer: a blank statement on its own" (fun _ => Stmt.print 0 .blankLine) "",
  expect "Printer: a parameter without a label and without a default value"
    (fun _ => Parameter.print { name := "value", type := "Int" }) "value: Int",
  expect "Printer: a blank declaration on its own" (fun _ => Decl.print 0 .blankLine) "",
  expect "Printer: an if statement without an else body"
    (fun _ => Stmt.print 0 (.ifStatement (.expression (.literal (.boolean true))) [] [])) "if true {\n}",
  expect "Printer: a call with arguments and a trailing closure"
    (fun _ => Expr.print 0 (callWithTrailingClosure "sorted" [labeled "by" "order"] (.mk .none (.inline .breakStatement))))
    "sorted(by: order) { break }",
  expect "Printer: a guard statement with a pattern match, break, and continue"
    (fun _ => Stmt.print 0 (.guardStatement (.patternMatch (.enumCase "some" [.valueBinding "value"]) "optional")
      (.lines [.continueStatement, .blankLine, .breakStatement])))
    "guard case .some(let value) = optional else {\n  continue\n\n  break\n}",
  expect "Printer: a switch case with an inline body"
    (fun _ => Stmt.print 0 (.switchStatement "value" [.mk [.wildcard] (.inline .breakStatement)]))
    "switch value {\ncase _: break\n}",
  expect "Printer: a parameter without a label and with a default value"
    (fun _ => Parameter.print { name := "count", type := "Int", defaultValue := some (.literal (.integer 0)) })
    "count: Int = 0"
]

end Tests.Printer
