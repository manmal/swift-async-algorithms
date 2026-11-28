// Lean generates this file with "lake exe transpile write". Do not edit it.

enum AsyncPairwiseSequenceCore<Element> {
  struct State {
    var previousElement: Element? = .none
  }

  static func transition(_ state: State, _ event: IteratorStateMachineCore<Element, Never>.IteratorEvent) -> (IteratorStateMachineCore<(Element?, Element), Never>.IteratorAction, State) {
    switch event {
    case .next:
      return (.pull, state)
    case .pulled(.some(let value)):
      return (.emit((state.previousElement, value)), State(previousElement: .some(value)))
    case .pulled(.none):
      return (.finish, state)
    }
  }
}

extension AsyncPairwiseSequenceCore.State: Sendable where Element: Sendable {}
