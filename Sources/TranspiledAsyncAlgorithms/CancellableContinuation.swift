// Lean generates this file with "lake exe transpile write". Do not edit it.

import Synchronization

public final class CancellableContinuation<Success: Sendable>: Sendable {
  typealias Core = CancellableContinuationCore<CheckedContinuation<Success, any Error>, Success>

  let state = Mutex<Core.State>(.idle)

  public init() {}

  public func wait() async -> Success {
    try! await withCheckedThrowingContinuation { raw in send(.wait(raw)) }
  }

  public func waitUnlessCancelled() async throws -> Success {
    try await withTaskCancellationHandler(
      operation: { try await withCheckedThrowingContinuation { raw in send(.wait(raw)) } },
      onCancel: { send(.cancel) }
    )
  }

  @discardableResult
  public func resume(returning value: Success) -> Bool {
    send(.resume(value))
  }

  @discardableResult
  func send(_ event: Core.Event) -> Bool {
    let action = state.withLock { state in
      let step = Core.transition(state, event)
      state = step.1
      return step.0
    }
    switch action {
    case .nothing:
      return false
    case .resume(.returning(let raw, let value)):
      raw.resume(returning: value)
      return false
    case .resume(.throwing(let raw)):
      raw.resume(throwing: CancellationError())
      return false
    case .report(let delivered):
      return delivered
    case .deliver(let raw, let value):
      raw.resume(returning: value)
      return true
    case .trap(let message):
      preconditionFailure(message)
    }
  }
}
