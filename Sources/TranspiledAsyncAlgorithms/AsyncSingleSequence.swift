// Lean generates this file with "lake exe transpile write". Do not edit it.

public struct AsyncSingleSequence<Element, Failure: Error>: AsyncSequence {
  let element: Element

  public init(_ element: Element, _ failureType: Failure.Type = Failure.self) {
    self.element = element
  }

  public func makeAsyncIterator() -> Iterator {
    Iterator(state: AsyncSingleSequenceCore<Element>.State(element: element))
  }

  public struct Iterator: AsyncIteratorProtocol {
    var state: AsyncSingleSequenceCore<Element>.State

    public mutating func next(isolation actor: isolated (any Actor)?) async throws(Failure) -> Element? {
      var event = IteratorStateMachineCore<Never, Never>.IteratorEvent.next
      while true {
        let step = AsyncSingleSequenceCore<Element>.transition(state, event)
        state = step.1
        switch step.0 {
        case .emit(let output):
          return output
        case .finish:
          return nil
        case .pull:
          event = .pulled(nil)
        }
      }
    }

    public mutating func next() async throws(Failure) -> Element? {
      try await next(isolation: nil)
    }
  }
}

extension AsyncSingleSequence where Failure == Never {
  public init(_ element: Element) {
    self.element = element
  }
}

extension AsyncSingleSequence: Sendable where Element: Sendable {}
