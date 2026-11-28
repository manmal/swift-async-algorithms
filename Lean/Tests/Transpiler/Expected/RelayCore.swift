enum RelayCore<Element> {
  struct State {
    var level: SignalCore<Never, Never>.Level
    var last: Element?
  }

  static func forward(_ state: State, _ element: Element) -> (SignalCore<Element, Bool>.Step, State) {
    switch SignalCore<Element, Bool>.emitBoth(element, state.level) {
    case (let step, let level):
      return (step, State(level: level, last: .some(element)))
    }
  }
}

extension RelayCore.State: Sendable where Element: Sendable {}
