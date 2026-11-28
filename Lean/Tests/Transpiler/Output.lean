import Tests.Framework
import Tests.Transpiler.Samples

namespace Tests.Transpiler.Output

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
