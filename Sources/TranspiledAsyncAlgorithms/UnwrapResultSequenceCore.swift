// Lean generates this file with "lake exe transpile write". Do not edit it.

enum UnwrapResultSequenceCore<Success, Failure: Error> {
  struct State {}

  static func transition(_ state: State, _ event: IteratorStateMachineCore<Result<Success, Failure>, Never>.IteratorEvent) -> (IteratorStateMachineCore<Success, Failure>.IteratorAction, State) {
    switch event {
    case .next:
      return (.pull, state)
    case .pulled(.some(.success(let value))):
      return (.emit(value), state)
    case .pulled(.some(.failure(let error))):
      return (.fail(error), state)
    case .pulled(.none):
      return (.finish, state)
    }
  }
}

extension UnwrapResultSequenceCore.State: Sendable {}
