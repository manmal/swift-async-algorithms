// Lean generates this file with "lake exe transpile write". Do not edit it.

enum FinishedSequenceCore {
  struct State {}

  static func transition(_ state: State, _ event: IteratorStateMachineCore<Never, Never>.IteratorEvent) -> (IteratorStateMachineCore<Never, Never>.IteratorAction, State) {
    switch event {
    case .next:
      return (.finish, state)
    case .pulled(_):
      return (.finish, state)
    }
  }
}

extension FinishedSequenceCore.State: Sendable {}
