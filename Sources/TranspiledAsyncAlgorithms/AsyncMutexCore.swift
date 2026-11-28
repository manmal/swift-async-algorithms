// Lean generates this file with "lake exe transpile write". Do not edit it.

enum AsyncMutexCore<Handle> {
  struct Waiter {
    var identifier: Int
    var handle: Handle
  }

  struct State {
    var isLocked: Bool = false
    var waiters: [Waiter] = []
    var nextIdentifier: Int = 0
  }

  enum Context {
    case acquiring(Bool)
    case queued(Int)
    case releasing
  }

  enum Failure {
    case cancelled
  }

  enum Event {
    case lock(Bool)
    case tryLock
    case unlock
    case created(Handle, Context)
    case waited(Handle, LockedStateMachineCore<Never, Never, Never, Never>.WaitOutcome, Context)
    case resumed(Handle, Bool, Context)
  }

  static func release(_ state: State) -> (LockedStateMachineCore<Bool, Failure, Handle, Context>.Action, State) {
    if let waiter = state.waiters.first {
      let remaining = Array(state.waiters.dropFirst())
      return (.resume(waiter.handle, .releasing), State(isLocked: state.isLocked, waiters: remaining, nextIdentifier: state.nextIdentifier))
    } else {
      return (.complete(true), State(isLocked: false, waiters: state.waiters, nextIdentifier: state.nextIdentifier))
    }
  }

  static func enqueue(_ state: State, _ handle: Handle, _ cancellable: Bool) -> (LockedStateMachineCore<Bool, Failure, Handle, Context>.Action, State) {
    if state.isLocked {
      return (.wait(handle, cancellable, .queued(state.nextIdentifier)), State(isLocked: state.isLocked, waiters: state.waiters + [Waiter(identifier: state.nextIdentifier, handle: handle)], nextIdentifier: state.nextIdentifier + 1))
    } else {
      return (.complete(true), State(isLocked: true, waiters: state.waiters, nextIdentifier: state.nextIdentifier))
    }
  }

  static func transition(_ state: State, _ event: Event) -> (LockedStateMachineCore<Bool, Failure, Handle, Context>.Action, State) {
    switch event {
    case .tryLock:
      if state.isLocked {
        return (.complete(false), state)
      } else {
        return (.complete(true), State(isLocked: true, waiters: state.waiters, nextIdentifier: state.nextIdentifier))
      }
    case .lock(let cancellable):
      if state.isLocked {
        return (.create(.acquiring(cancellable)), state)
      } else {
        return (.complete(true), State(isLocked: true, waiters: state.waiters, nextIdentifier: state.nextIdentifier))
      }
    case .created(let handle, .acquiring(let cancellable)):
      return enqueue(state, handle, cancellable)
    case .waited(_, .resumed, .queued(_)):
      return (.complete(true), state)
    case .waited(_, .cancelled, .queued(let identifier)):
      return (.fail(.cancelled), State(isLocked: state.isLocked, waiters: state.waiters.filter { waiter in !(waiter.identifier == identifier) }, nextIdentifier: state.nextIdentifier))
    case .unlock:
      if state.isLocked {
        return release(state)
      } else {
        return (.trap("AsyncMutex.unlock() called while the mutex is not locked."), state)
      }
    case .resumed(_, true, .releasing):
      return (.complete(true), state)
    case .resumed(_, false, .releasing):
      return release(state)
    case _:
      return (.trap("AsyncMutex received a feedback event that does not match its context."), state)
    }
  }
}

extension AsyncMutexCore.Waiter: Sendable where Handle: Sendable {}

extension AsyncMutexCore.State: Sendable where Handle: Sendable {}

extension AsyncMutexCore.Context: Sendable {}

extension AsyncMutexCore.Failure: Sendable {}

extension AsyncMutexCore.Event: Sendable where Handle: Sendable {}
