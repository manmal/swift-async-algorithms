enum BufferCore<Element, Failure: Error> {
  struct State {
    var pending: Element? = .none
    var delivered: Int = 0
    var isOpen: Bool = true
    var label: String = "idle"
  }

  enum Event {
    case offer(Element)
    case take
    case close(String)
    case fail(Failure)
  }

  enum Action {
    case idle
    case deliver(Element, Int)
    case reject(String)
    case report(Failure)
  }

  static func canOffer(_ state: State) -> Bool {
    switch state.pending {
    case .some(_):
      return false
    case .none:
      return state.isOpen
    }
  }

  static func transition(_ state: State, _ event: Event) -> (Action, State) {
    switch (event, state.pending) {
    case (.offer(let element), .none):
      if canOffer(state) {
        return (.idle, State(pending: .some(element), delivered: state.delivered, isOpen: state.isOpen, label: state.label))
      } else {
        return (.reject("closed"), state)
      }
    case (.offer(_), .some(_)):
      return (.reject("full"), state)
    case (.take, .some(let element)):
      let count: Int = state.delivered + 1
      return (.deliver(element, count), State(pending: .none, delivered: count, isOpen: state.isOpen, label: state.label))
    case (.take, .none):
      return (.idle, state)
    case (.close(let reason), _):
      return (.reject(reason), State(pending: state.pending, delivered: state.delivered, isOpen: false, label: reason))
    case (.fail(let failure), _):
      return (.report(failure), State(pending: .none, delivered: 0, isOpen: true, label: "idle"))
    }
  }

  static func outcome(_ state: State, _ failure: Failure) -> Result<Element?, Failure> {
    switch (state.isOpen, state.pending) {
    case (true, let pending):
      return .success(pending)
    case (false, _):
      return .failure(failure)
    }
  }

  static func unwrap(_ result: Result<Element, Failure>, _ fallback: Element) -> (Element, Bool) {
    switch result {
    case .success(let value):
      return (value, true)
    case .failure(_):
      return (fallback, false)
    }
  }

  static func describe(_ state: State) -> (String, Void) {
    if state.isOpen && (!(state.label == "idle")) {
      return (state.label, ())
    } else {
      return ("closed", ())
    }
  }
}

extension BufferCore.State: Sendable where Element: Sendable {}

extension BufferCore.Event: Sendable where Element: Sendable, Failure: Sendable {}

extension BufferCore.Action: Sendable where Element: Sendable, Failure: Sendable {}
