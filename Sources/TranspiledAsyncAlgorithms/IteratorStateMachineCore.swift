// Lean generates this file with "lake exe transpile write". Do not edit it.

enum IteratorStateMachineCore<Output, Failure> {
  enum IteratorEvent {
    case next
    case pulled(Output?)
  }

  enum IteratorAction {
    case emit(Output)
    case finish
    case fail(Failure)
    case pull
  }
}

extension IteratorStateMachineCore.IteratorEvent: Sendable where Output: Sendable {}

extension IteratorStateMachineCore.IteratorAction: Sendable where Output: Sendable, Failure: Sendable {}
