import Dispatch
import Testing

final class UnsafeBox<Value>: @unchecked Sendable {
  var value: Value
  init(_ value: Value) { self.value = value }
}

struct TestError: Error, Equatable {}

func completes(within duration: Duration, _ operation: @escaping @Sendable () async -> Void) async -> Bool {
  let (stream, continuation) = AsyncStream.makeStream(of: Bool.self)
  Task {
    await operation()
    continuation.yield(true)
  }
  let timer = Task {
    try? await Task.sleep(for: duration)
    continuation.yield(false)
  }
  for await finished in stream {
    timer.cancel()
    return finished
  }
  return false
}

func pause() async {
  try? await Task.sleep(for: .milliseconds(50))
}

func stream<Element: Sendable>(_ elements: [Element]) -> AsyncStream<Element> {
  AsyncStream { continuation in
    for element in elements { continuation.yield(element) }
    continuation.finish()
  }
}

func collect<Source: AsyncSequence>(_ source: Source) async throws(Source.Failure) -> [Source.Element] {
  var elements: [Source.Element] = []
  var iterator = source.makeAsyncIterator()
  while let element = try await iterator.next(isolation: #isolation) { elements.append(element) }
  return elements
}

final class SuspendableExecutor: TaskExecutor {
  let queue = DispatchQueue(label: "SuspendableExecutor")

  func enqueue(_ job: consuming ExecutorJob) {
    let job = UnownedJob(job)
    queue.async { job.runSynchronously(on: self.asUnownedTaskExecutor()) }
  }
}
