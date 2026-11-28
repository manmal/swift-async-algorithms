// Lean generates this file with "lake exe transpile write". Do not edit it.

public struct UnwrapResultSequence<Upstream: AsyncSequence, Success, Failure: Error>: AsyncSequence where Upstream.Element == Result<Success, Failure>, Upstream.Failure == Never {
  public typealias Element = Success

  let upstream: Upstream

  public func makeAsyncIterator() -> Iterator {
    Iterator(state: UnwrapResultSequenceCore<Success, Failure>.State(), upstream: upstream.makeAsyncIterator())
  }

  public struct Iterator: AsyncIteratorProtocol {
    var state: UnwrapResultSequenceCore<Success, Failure>.State
    var upstream: Upstream.AsyncIterator

    public mutating func next(isolation actor: isolated (any Actor)?) async throws(Failure) -> Success? {
      var event = IteratorStateMachineCore<Result<Success, Failure>, Never>.IteratorEvent.next
      while true {
        let step = UnwrapResultSequenceCore<Success, Failure>.transition(state, event)
        state = step.1
        switch step.0 {
        case .emit(let output):
          return output
        case .finish:
          return nil
        case .fail(let failure):
          throw failure
        case .pull:
          event = .pulled(await upstream.next(isolation: actor))
        }
      }
    }

    public mutating func next() async throws(Failure) -> Success? {
      try await next(isolation: nil)
    }
  }
}

extension UnwrapResultSequence: Sendable where Upstream: Sendable {}

extension AsyncSequence where Failure == Never {
  public func unwrapResult<Success, ResultFailure: Error>() -> UnwrapResultSequence<Self, Success, ResultFailure> where Element == Result<Success, ResultFailure> {
    UnwrapResultSequence(upstream: self)
  }
}
