import Tests.Framework
import Tests.Transpiler.Samples

/-!
# Transpiler Golden Output Tests

In this file, we compare the printed Swift source of every sample component in `Tests.Transpiler.Samples` against its golden file in `Tests/Transpiler/Expected/*.swift`.
The suite also checks `Component.sourceFile` path and declaration count on `Manual.swiftComponent`.

Main definitions:
- `Tests.Transpiler.Output.tests`: list of golden-file comparison tests included in `Tests.all`.
-/

namespace Tests.Transpiler.Output

/--
The test suite runs `Tests.Transpiler.Output.tests` to check all six sample core components against `Expected/*.swift` and verify `Component.sourceFile`.
-/
def tests : List Test := [
  expect "Transpiler: BufferCore.swift" (fun _ => Buffer.swiftComponent.print)
    (include_str "Expected/BufferCore.swift"),
  expect "Transpiler: QueueCore.swift" (fun _ => Queue.swiftComponent.print)
    (include_str "Expected/QueueCore.swift"),
  expect "Transpiler: SignalCore.swift" (fun _ => Signal.swiftComponent.print)
    (include_str "Expected/SignalCore.swift"),
  expect "Transpiler: RelayCore.swift" (fun _ => Relay.swiftComponent.print)
    (include_str "Expected/RelayCore.swift"),
  expect "Transpiler: ManualCore.swift" (fun _ => Manual.swiftComponent.print)
    (include_str "Expected/ManualCore.swift"),
  expect "Transpiler: NestedCore.swift" (fun _ => Nested.swiftComponent.print)
    (include_str "Expected/NestedCore.swift"),
  expect "Transpiler: a component source file has the given path and one declaration"
    (fun _ => ((Manual.swiftComponent.sourceFile "ManualCore.swift").path,
      (Manual.swiftComponent.sourceFile "ManualCore.swift").declarations.length))
    ("ManualCore.swift", 1)
]

end Tests.Transpiler.Output
