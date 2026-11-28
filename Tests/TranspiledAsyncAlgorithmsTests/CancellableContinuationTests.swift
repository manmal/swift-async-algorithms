import Testing
import TranspiledAsyncAlgorithms

@Suite struct CancellableContinuationTests {
  @Test func resumeBeforeWaitReturnsAtOnce() async throws {
    let continuation = CancellableContinuation<Int>()
    #expect(continuation.resume(returning: 1))
    #expect(try await continuation.waitUnlessCancelled() == 1)
  }

  @Test func resumeWhileWaitingDelivers() async throws {
    let continuation = CancellableContinuation<Int>()
    let waiter = Task { try await continuation.waitUnlessCancelled() }
    await pause()
    #expect(continuation.resume(returning: 2))
    waiter.cancel()
    #expect(try await waiter.value == 2)
  }

  @Test func cancellationBeforeWaitThrowsAtOnce() async {
    let continuation = CancellableContinuation<Int>()
    let waiter = Task {
      withUnsafeCurrentTask { $0?.cancel() }
      return try await continuation.waitUnlessCancelled()
    }
    await #expect(throws: CancellationError.self) { try await waiter.value }
    #expect(continuation.resume(returning: 3) == false)
  }

  @Test func cancellationWhileWaitingThrowsAndLaterResumeReportsFalse() async {
    let continuation = CancellableContinuation<Int>()
    let waiter = Task { try await continuation.waitUnlessCancelled() }
    await pause()
    waiter.cancel()
    await #expect(throws: CancellationError.self) { try await waiter.value }
    #expect(continuation.resume(returning: 4) == false)
  }

  @Test func waitIgnoresCancellation() async {
    let continuation = CancellableContinuation<Int>()
    let waiter = Task {
      withUnsafeCurrentTask { $0?.cancel() }
      return await continuation.wait()
    }
    await pause()
    #expect(continuation.resume(returning: 5))
    #expect(await waiter.value == 5)
  }

  @Test func resumeAndCancellationRaceGivesExactlyOneConsistentOutcome() async {
    let count = 10_000
    let tally = await withTaskGroup(of: (consistent: Bool, delivered: Bool).self) { group in
      for index in 0..<count {
        group.addTask {
          let continuation = CancellableContinuation<Int>()
          let waiter = Task { try? await continuation.waitUnlessCancelled() }
          async let delivered = continuation.resume(returning: index)
          async let cancelled: Void = waiter.cancel()
          _ = await cancelled
          let received = await waiter.value
          let wasDelivered = await delivered
          return ((received == index) == wasDelivered && (received == nil || received == index), wasDelivered)
        }
      }
      var tally = (mismatches: 0, delivered: 0, cancelled: 0)
      for await outcome in group {
        if !outcome.consistent { tally.mismatches += 1 }
        if outcome.delivered { tally.delivered += 1 } else { tally.cancelled += 1 }
      }
      return tally
    }
    #expect(tally.mismatches == 0)
    #expect(tally.delivered + tally.cancelled == count)
  }
}
