// Lean generates this file with "lake exe transpile write". Do not edit it.

enum CancellableContinuationCore<Raw, Success> {
  enum State {
    case idle
    case waiting(Raw)
    case resumed(Success)
    case delivered
    case cancelled
    case thrown
    case refused
    case finished
  }

  enum Event {
    case wait(Raw)
    case resume(Success)
    case cancel
  }

  enum Resumption {
    case returning(Raw, Success)
    case throwing(Raw)
  }

  enum Action {
    case nothing
    case resume(Resumption)
    case report(Bool)
    case deliver(Raw, Success)
    case trap(String)
  }

  static func transition(_ state: State, _ event: Event) -> (Action, State) {
    switch (state, event) {
    case (.idle, .wait(let raw)):
      return (.nothing, .waiting(raw))
    case (.idle, .resume(let value)):
      return (.report(true), .resumed(value))
    case (.idle, .cancel):
      return (.nothing, .cancelled)
    case (.waiting(let raw), .resume(let value)):
      return (.deliver(raw, value), .delivered)
    case (.waiting(let raw), .cancel):
      return (.resume(.throwing(raw)), .thrown)
    case (.resumed(let value), .wait(let raw)):
      return (.resume(.returning(raw, value)), .delivered)
    case (.cancelled, .wait(let raw)):
      return (.resume(.throwing(raw)), .thrown)
    case (.cancelled, .resume(_)):
      return (.report(false), .refused)
    case (.thrown, .resume(_)):
      return (.report(false), .finished)
    case (.refused, .wait(let raw)):
      return (.resume(.throwing(raw)), .finished)
    case (_, .wait(_)):
      return (.trap("CancellableContinuation.wait() called more than once."), state)
    case (_, .resume(_)):
      return (.trap("CancellableContinuation.resume(returning:) called more than once."), state)
    case (_, .cancel):
      return (.nothing, state)
    }
  }
}

extension CancellableContinuationCore.State: Sendable where Raw: Sendable, Success: Sendable {}

extension CancellableContinuationCore.Event: Sendable where Raw: Sendable, Success: Sendable {}

extension CancellableContinuationCore.Resumption: Sendable where Raw: Sendable, Success: Sendable {}

extension CancellableContinuationCore.Action: Sendable where Raw: Sendable, Success: Sendable {}
