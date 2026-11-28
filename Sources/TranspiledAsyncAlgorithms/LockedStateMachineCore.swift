// Lean generates this file with "lake exe transpile write". Do not edit it.

enum LockedStateMachineCore<Output, Failure, Handle, Context> {
  enum WaitOutcome {
    case resumed
    case cancelled
  }

  enum Action {
    case complete(Output)
    case fail(Failure)
    case trap(String)
    case create(Context)
    case wait(Handle, Bool, Context)
    case resume(Handle, Context)
  }
}

extension LockedStateMachineCore.WaitOutcome: Sendable {}

extension LockedStateMachineCore.Action: Sendable where Output: Sendable, Failure: Sendable, Handle: Sendable, Context: Sendable {}
