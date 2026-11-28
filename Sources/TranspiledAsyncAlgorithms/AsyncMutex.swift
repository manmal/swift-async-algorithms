// Lean generates this file with "lake exe transpile write". Do not edit it.

import Synchronization

extension AsyncMutexCore.Failure: Error {}

public final class AsyncMutex: Sendable {
  typealias Core = AsyncMutexCore<CancellableContinuation<Void>>

  enum Stop {
    case complete(Bool)
    case fail(Core.Failure)
    case wait(CancellableContinuation<Void>, Bool, Core.Context)
  }

  let state = Mutex<Core.State>(Core.State())

  public init() {}

  public func lock() async {
    _ = try! await run(.lock(false))
  }

  public func lockUnlessCancelled() async throws {
    do {
      _ = try await run(.lock(true))
    } catch {
      throw CancellationError()
    }
  }

  @discardableResult
  public func tryLock() -> Bool {
    return try! run(.tryLock)
  }

  public func unlock() {
    _ = try! run(.unlock)
  }

  nonisolated(nonsending) public func withLock<Result, Failure: Error>(_ operation: () async throws(Failure) -> Result) async throws(Failure) -> Result {
    await lock()
    defer { unlock() }
    return try await operation()
  }

  nonisolated(nonsending) public func withLockUnlessCancelled<Result>(_ operation: () async throws -> Result) async throws -> Result {
    try await lockUnlessCancelled()
    defer { unlock() }
    return try await operation()
  }

  func advance(_ firstEvent: Core.Event) -> Stop {
    var event = firstEvent
    while true {
      let action = state.withLock { state in
        let step = Core.transition(state, event)
        state = step.1
        return step.0
      }
      switch action {
      case .complete(let output):
        return .complete(output)
      case .fail(let failure):
        return .fail(failure)
      case .trap(let message):
        preconditionFailure(message)
      case .create(let context):
        event = .created(CancellableContinuation<Void>(), context)
      case .wait(let handle, let cancellable, let context):
        return .wait(handle, cancellable, context)
      case .resume(let handle, let context):
        event = .resumed(handle, handle.resume(returning: ()), context)
      }
    }
  }

  func run(_ event: Core.Event) throws(Core.Failure) -> Bool {
    switch advance(event) {
    case .complete(let output):
      return output
    case .fail(let failure):
      throw failure
    case .wait(_, _, _):
      preconditionFailure("AsyncMutex received a wait action outside of an asynchronous call.")
    }
  }

  func run(_ event: Core.Event) async throws(Core.Failure) -> Bool {
    var stop = advance(event)
    while true {
      switch stop {
      case .complete(let output):
        return output
      case .fail(let failure):
        throw failure
      case .wait(let handle, let cancellable, let context):
        if cancellable {
          do {
            try await handle.waitUnlessCancelled()
            stop = advance(.waited(handle, .resumed, context))
          } catch {
            stop = advance(.waited(handle, .cancelled, context))
          }
        } else {
          await handle.wait()
          stop = advance(.waited(handle, .resumed, context))
        }
      }
    }
  }
}
