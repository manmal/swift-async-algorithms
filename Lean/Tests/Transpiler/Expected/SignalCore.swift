enum SignalCore<Output, Failure> {
  enum Level {
    case low
    case high
  }

  enum Step {
    case emit(Output)
    case finish
    case fail(Failure)
  }

  static func invert(_ level: SignalCore<Never, Never>.Level) -> SignalCore<Never, Never>.Level {
    switch level {
    case .low:
      return .high
    case .high:
      return .low
    }
  }

  static func emitBoth(_ output: Output, _ level: SignalCore<Never, Never>.Level) -> (Step, SignalCore<Never, Never>.Level) {
    return (.emit(output), invert(level))
  }
}

extension SignalCore.Level: Sendable {}

extension SignalCore.Step: Sendable where Output: Sendable, Failure: Sendable {}
