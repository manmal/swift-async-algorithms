// Lean generates this file with "lake exe transpile write". Do not edit it.

public struct FinishedSequence: AsyncSequence, Sendable {
  public init() {}

  public func makeAsyncIterator() -> Iterator {
    Iterator(state: FinishedSequenceCore.State())
  }

  public struct Iterator: AsyncIteratorProtocol {
    var state: FinishedSequenceCore.State

    public mutating func next(isolation actor: isolated (any Actor)?) async -> Never? {
      var event = IteratorStateMachineCore<Never, Never>.IteratorEvent.next
      while true {
        let step = FinishedSequenceCore.transition(state, event)
        state = step.1
        switch step.0 {
        case .finish:
          return nil
        case .pull:
          event = .pulled(nil)
        }
      }
    }

    public mutating func next() async -> Never? {
      await next(isolation: nil)
    }
  }
}
