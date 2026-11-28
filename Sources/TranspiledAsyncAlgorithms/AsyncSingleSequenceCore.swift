// Lean generates this file with "lake exe transpile write". Do not edit it.

enum AsyncSingleSequenceCore<Element> {
  struct State {
    var done: Bool = false
    var element: Element
  }

  static func transition(_ state: State, _ event: IteratorStateMachineCore<Never, Never>.IteratorEvent) -> (IteratorStateMachineCore<Element, Never>.IteratorAction, State) {
    switch event {
    case .next:
      if state.done {
        return (.finish, state)
      } else {
        return (.emit(state.element), State(done: true, element: state.element))
      }
    case .pulled(_):
      return (.finish, state)
    }
  }
}

extension AsyncSingleSequenceCore.State: Sendable where Element: Sendable {}
