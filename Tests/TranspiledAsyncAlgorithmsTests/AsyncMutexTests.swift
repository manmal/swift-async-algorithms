import Synchronization
import Testing
import TranspiledAsyncAlgorithms

@Suite struct AsyncMutexTests {
  @Test func mutualExclusionProtectsAnUnsafeCounter() async {
    let mutex = AsyncMutex()
    let counter = UnsafeBox(0)
    await withTaskGroup(of: Void.self) { group in
      for _ in 0..<100 {
        group.addTask {
          for _ in 0..<100 {
            await mutex.withLock {
              let value = counter.value
              await Task.yield()
              counter.value = value + 1
            }
          }
        }
      }
    }
    #expect(counter.value == 10_000)
  }

  @Test func tryLockTakesOnlyAFreeMutex() {
    let mutex = AsyncMutex()
    #expect(mutex.tryLock())
    #expect(mutex.tryLock() == false)
    mutex.unlock()
    #expect(mutex.tryLock())
    mutex.unlock()
  }

  @Test func cancelledQueuedWaiterThrowsAndLaterWaitersProceed() async {
    let mutex = AsyncMutex()
    let laterAcquired = UnsafeBox(false)
    await mutex.lock()
    let cancelled = Task { try await mutex.lockUnlessCancelled() }
    await pause()
    let later = Task {
      await mutex.lock()
      laterAcquired.value = true
      mutex.unlock()
    }
    await pause()
    cancelled.cancel()
    await #expect(throws: CancellationError.self) { try await cancelled.value }
    #expect(laterAcquired.value == false)
    mutex.unlock()
    await later.value
    #expect(laterAcquired.value)
    #expect(mutex.tryLock())
    mutex.unlock()
  }

  @Test func declinedGrantPassesTheMutexToTheNextWaiter() async {
    let mutex = AsyncMutex()
    let executor = SuspendableExecutor()
    let laterAcquired = UnsafeBox(false)
    await mutex.lock()
    let cancelled = Task(executorPreference: executor) { try await mutex.lockUnlessCancelled() }
    await pause()
    let later = Task {
      await mutex.lock()
      laterAcquired.value = true
      mutex.unlock()
    }
    await pause()
    executor.queue.suspend()
    cancelled.cancel()
    mutex.unlock()
    executor.queue.resume()
    await #expect(throws: CancellationError.self) { try await cancelled.value }
    #expect(await completes(within: .seconds(5)) { await later.value })
    #expect(laterAcquired.value)
    #expect(mutex.tryLock())
    mutex.unlock()
  }

  @Test func mixedOperationsWithRandomCancellationLeaveTheMutexFree() async {
    let mutex = AsyncMutex()
    let occupants = Atomic<Int>(0)
    let violations = Atomic<Int>(0)
    @Sendable func occupy() async {
      if occupants.add(1, ordering: .sequentiallyConsistent).newValue != 1 {
        violations.add(1, ordering: .relaxed)
      }
      for _ in 0..<Int.random(in: 0..<3) { await Task.yield() }
      occupants.subtract(1, ordering: .sequentiallyConsistent)
      mutex.unlock()
    }
    let finished = await completes(within: .seconds(20)) {
      await withTaskGroup(of: Void.self) { group in
        for index in 0..<5_000 {
          let task = Task {
            switch index % 4 {
            case 0:
              await mutex.lock()
              await occupy()
            case 1, 2:
              if (try? await mutex.lockUnlessCancelled()) != nil { await occupy() }
            default:
              if mutex.tryLock() { await occupy() }
            }
          }
          group.addTask {
            if Bool.random() {
              for _ in 0..<Int.random(in: 0..<4) { await Task.yield() }
              task.cancel()
            }
            await task.value
          }
        }
      }
    }
    #expect(finished)
    #expect(violations.load(ordering: .relaxed) == 0)
    #expect(mutex.tryLock())
    mutex.unlock()
  }
}
