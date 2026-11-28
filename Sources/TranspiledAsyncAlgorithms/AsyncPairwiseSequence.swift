// Lean generates this file with "lake exe transpile write". Do not edit it.

public struct AsyncPairwiseSequence<Base: AsyncSequence>: AsyncSequence {
  public typealias Element = (Base.Element?, Base.Element)

  let base: Base

  public func makeAsyncIterator() -> Iterator {
    Iterator(state: AsyncPairwiseSequenceCore<Base.Element>.State(), base: base.makeAsyncIterator())
  }

  public struct Iterator: AsyncIteratorProtocol {
    var state: AsyncPairwiseSequenceCore<Base.Element>.State
    var base: Base.AsyncIterator

    public mutating func next(isolation actor: isolated (any Actor)?) async throws(Base.Failure) -> (Base.Element?, Base.Element)? {
      var event = IteratorStateMachineCore<Base.Element, Never>.IteratorEvent.next
      while true {
        let step = AsyncPairwiseSequenceCore<Base.Element>.transition(state, event)
        state = step.1
        switch step.0 {
        case .emit(let output):
          return output
        case .finish:
          return nil
        case .pull:
          event = .pulled(try await base.next(isolation: actor))
        }
      }
    }

    public mutating func next() async throws(Base.Failure) -> (Base.Element?, Base.Element)? {
      try await next(isolation: nil)
    }
  }
}

extension AsyncPairwiseSequence: Sendable where Base: Sendable, Base.Element: Sendable {}

extension AsyncSequence {
  public func pairwise() -> AsyncPairwiseSequence<Self> {
    AsyncPairwiseSequence(base: self)
  }
}
