//===----------------------------------------------------------------------===//
//
// This source file is part of the Swift Async Algorithms open source project
//
// Copyright (c) 2022 Apple Inc. and the Swift project authors
// Licensed under Apache License v2.0 with Runtime Library Exception
//
// See https://swift.org/LICENSE.txt for license information
//
//===----------------------------------------------------------------------===//

import DequeModule

/// The state machine for any of the `merge` operator.
///
/// Right now this state machine supports 3 upstream `AsyncSequences`; however, this can easily be extended.
/// Once variadic generic land we should migrate this to use them instead.
@available(AsyncAlgorithms 1.0, *)
struct MergeStateMachine<
  Base1: AsyncSequence,
  Base2: AsyncSequence,
  Base3: AsyncSequence
>
where
  Base1.Element == Base2.Element,
  Base1.Element == Base3.Element,
  Base1: Sendable,
  Base2: Sendable,
  Base3: Sendable,
  Base1.Element: Sendable
{
  typealias Element = Base1.Element
  typealias Promise = MergePromise<Element>
  typealias UpstreamContinuation = CheckedContinuation<Void, Error>
  
  private enum State {
    /// The initial state before a call to `makeAsyncIterator` happened.
    case initial(
      base1: Base1,
      base2: Base2,
      base3: Base3?
    )

    /// The state after `makeAsyncIterator` was called and we created our `Task` to consume the upstream.
    case merging(
      task: Task<Void, Never>?,
      buffer: Deque<Element>,
      upstreamContinuations: [UpstreamContinuation],
      upstreamsFinished: Int,
      downstreamPromise: Promise?
    )

    /// The state once any of the upstream sequences threw an `Error`.
    case upstreamFailure(
      buffer: Deque<Element>,
      error: Error
    )
    
    /// The state once all upstream sequences finished or the downstream consumer stopped.
    case finished

    /// Internal state to avoid CoW.
    case modifying
  }

  /// The state machine's current state.
  private var state: State

  private let numberOfUpstreamSequences: Int

  /// Initializes a new `StateMachine`.
  init(
    base1: Base1,
    base2: Base2,
    base3: Base3?
  ) {
    state = .initial(
      base1: base1,
      base2: base2,
      base3: base3
    )

    if base3 == nil {
      self.numberOfUpstreamSequences = 2
    } else {
      self.numberOfUpstreamSequences = 3
    }
  }
  
  // MARK: - Action Types
  
  /// Unified action type for all state machine operations
  enum Action {
    case none
    case returnElement(Result<Element, Error>)
    case returnNil
    case suspendWithPromise(
      Promise,
      upstreamContinuations: [UpstreamContinuation],
      shouldStartTask: (Base1, Base2, Base3?)?
    )
    case resumeDownstreamPromise(Promise, Result<Element?, Error>)
    case cancelTaskAndUpstreamContinuations(Task<Void, Never>?, [UpstreamContinuation], Promise?)
    case resumeContinuation(UpstreamContinuation)
    case resumeContinuationWithError(UpstreamContinuation, Error)
  }
  
  // MARK: - Iterator Management
  
  mutating func iteratorDeinitialized() -> Action {
    switch self.state {
    case .initial:
      // Nothing to do here. No demand was signalled until now
      return .none

    case .merging(_, _, _, _, .some):
      // An iterator was deinitialized while we have a suspended promise.
      preconditionFailure(
        "Internal inconsistency current state \(self.state) and received iteratorDeinitialized()"
      )

    case let .merging(task, _, upstreamContinuations, _, .none):
      // The iterator was dropped which signals that the consumer is finished.
      // We can transition to finished now and need to clean everything up.
      state = .finished
      
      return .cancelTaskAndUpstreamContinuations(task, upstreamContinuations, Promise?.none)
      
    case .upstreamFailure:
      // The iterator was dropped which signals that the consumer is finished.
      self.state = .finished
      return .none

    case .finished:
      // We are already finished so there is nothing left to clean up.
      // This is just the references dropping afterwards.
      return .none

    case .modifying:
      preconditionFailure("Invalid state")
    }
  }
  
  mutating func taskStarted(_ task: Task<Void, Never>) -> Action {
    switch self.state {
    case .initial:
      // The user called `makeAsyncIterator` and we are starting the `Task`
      // to consume the upstream sequences
      self.state = .merging(
        task: task,
        buffer: .init(),
        upstreamContinuations: [],
        upstreamsFinished: 0,
        downstreamPromise: nil
      )
      return .none
      
    case .merging(nil, let buffer, let upstreamContinuations, let upstreamsFinished, let downstreamPromise):
      // Set the real task (replaces the nil placeholder)
      // This happens when next() creates the initial merging state without a task
      self.state = .merging(
        task: task,
        buffer: buffer,
        upstreamContinuations: upstreamContinuations,
        upstreamsFinished: upstreamsFinished,
        downstreamPromise: downstreamPromise
      )
      return .none
      
    case .merging(.some, _, _, _, _):
      // Task already set, this shouldn't happen
      preconditionFailure("Task already started, cannot start again")
      
    case .upstreamFailure, .finished:
      // We only allow a single iterator to be created so this must never happen.
      preconditionFailure(
        "Internal inconsistency current state \(self.state) and received taskStarted()"
      )
      
    case .modifying:
      preconditionFailure("Invalid state")
    }
  }
  
  // MARK: - Downstream Consumer (next)
  
  mutating func next() -> Action {
    switch self.state {
    case let .initial(base1, base2, base3):
      // First call to next - need to start everything
      let promise = Promise()
      // Don't transition yet - let startTask handle the transition with the real task
      // But we need to store the promise, so create an initial merging state without task
      self.state = .merging(
        task: nil,  // Will be set by taskStarted
        buffer: .init(),
        upstreamContinuations: [],
        upstreamsFinished: 0,
        downstreamPromise: promise
      )
      return .suspendWithPromise(promise, upstreamContinuations: [], shouldStartTask: (base1, base2, base3))
      
    case .merging(let task, var buffer, let upstreamContinuations, let upstreamsFinished, nil):
      // Check if we have buffered elements
      if !buffer.isEmpty {
        state = .modifying
        let element = buffer.removeFirst()
        state = .merging(
          task: task,
          buffer: buffer,
          upstreamContinuations: upstreamContinuations,
          upstreamsFinished: upstreamsFinished,
          downstreamPromise: nil
        )
        return .returnElement(.success(element))
      }
      
      // Check if all upstreams finished
      if upstreamsFinished == numberOfUpstreamSequences {
        self.state = .finished
        return .returnNil
      }
      
      // Need to wait for elements - create promise
      let promise = Promise()
      precondition(buffer.isEmpty, "INVARIANT violated: setting promise while buffer not empty")
      self.state = .merging(
        task: task,
        buffer: buffer,
        upstreamContinuations: [],  // Clear continuations after taking them
        upstreamsFinished: upstreamsFinished,
        downstreamPromise: promise
      )
      
      // Return upstream continuations that should be resumed
      return .suspendWithPromise(promise, upstreamContinuations: upstreamContinuations, shouldStartTask: nil)
      
    case .merging(_, _, _, _, .some):
      // Only one downstream waiter allowed
      preconditionFailure("Only one downstream waiter allowed at a time")
      
    case .upstreamFailure(var buffer, let error):
      // Drain buffer first
      if !buffer.isEmpty {
        state = .modifying
        let element = buffer.removeFirst()
        state = .upstreamFailure(buffer: buffer, error: error)
        return .returnElement(.success(element))
      }
      
      // Buffer drained, return the error
      self.state = .finished
      return .returnElement(.failure(error))
      
    case .finished:
      return .returnNil
      
    case .modifying:
      preconditionFailure("Invalid state")
    }
  }
  
  // MARK: - Upstream Management
  
  mutating func childTaskSuspended(_ continuation: UpstreamContinuation) -> Action {
    switch self.state {
    case .initial:
      preconditionFailure(
        "Internal inconsistency current state \(self.state) and received childTaskSuspended()"
      )
      
    case .merging(_, _, _, _, .some):
      // We have outstanding demand so request the next element
      return .resumeContinuation(continuation)
      
    case .merging(let task, let buffer, var upstreamContinuations, let upstreamsFinished, .none):
      // There is no outstanding demand from the downstream
      // so we are storing the continuation and resume it once there is demand.
      state = .modifying

      upstreamContinuations.append(continuation)

      state = .merging(
        task: task,
        buffer: buffer,
        upstreamContinuations: upstreamContinuations,
        upstreamsFinished: upstreamsFinished,
        downstreamPromise: nil
      )

      return .none

    case .upstreamFailure:
      // Another upstream already threw so we just need to throw from this continuation
      // which will end the consumption of the upstream.
      return .resumeContinuationWithError(continuation, CancellationError())
      
    case .finished:
      // Since cancellation is cooperative it might be that child tasks are still getting
      // suspended even though we already cancelled them. We must tolerate this and just resume
      // the continuation with an error.
      return .resumeContinuationWithError(continuation, CancellationError())
      
    case .modifying:
      preconditionFailure("Invalid state")
    }
  }
  
  mutating func elementProduced(_ element: Element) -> Action {
    switch self.state {
    case .initial:
      preconditionFailure(
        "Internal inconsistency current state \(self.state) and received elementProduced()"
      )
      
    case let .merging(task, buffer, upstreamContinuations, upstreamsFinished, .some(promise)):
      // We have a waiting promise - fulfill it immediately
      precondition(buffer.isEmpty, "INVARIANT violated: have promise but buffer not empty")
      
      self.state = .merging(
        task: task,
        buffer: buffer,
        upstreamContinuations: upstreamContinuations,
        upstreamsFinished: upstreamsFinished,
        downstreamPromise: nil
      )
      
      return .resumeDownstreamPromise(promise, .success(element))
      
    case .merging(let task, var buffer, let upstreamContinuations, let upstreamsFinished, .none):
      // There is not outstanding downstream continuation so we must buffer the element
      // This happens if we race our upstream sequences to produce elements
      // and the _losers_ are signalling their produced element
      state = .modifying

      buffer.append(element)

      state = .merging(
        task: task,
        buffer: buffer,
        upstreamContinuations: upstreamContinuations,
        upstreamsFinished: upstreamsFinished,
        downstreamPromise: nil
      )

      return .none

    case .upstreamFailure:
      // Another upstream already produced an error so we just drop the new element
      return .none

    case .finished:
      // Since cancellation is cooperative it might be that child tasks
      // are still producing elements after we finished.
      // We are just going to drop them since there is nothing we can do
      return .none

    case .modifying:
      preconditionFailure("Invalid state")
    }
  }
  
  mutating func upstreamFinished() -> Action {
    switch self.state {
    case .initial:
      preconditionFailure(
        "Internal inconsistency current state \(self.state) and received upstreamFinished()"
      )
      
    case .merging(let task, let buffer, let upstreamContinuations, var upstreamsFinished, let promise):
      upstreamsFinished += 1
      
      if upstreamsFinished == numberOfUpstreamSequences {
        // All upstreams finished
        if let promise = promise {
          // Have waiting promise - complete it with nil
          precondition(buffer.isEmpty, "INVARIANT violated: have promise but buffer not empty")
          self.state = .finished
          return .cancelTaskAndUpstreamContinuations(task, upstreamContinuations, promise)
        } else if buffer.isEmpty {
          // No promise and no buffered elements - we're done
          self.state = .finished
          return .cancelTaskAndUpstreamContinuations(task, upstreamContinuations, Promise?.none)
        } else {
          // Have buffered elements - keep state but mark all finished
          self.state = .merging(
            task: task,
            buffer: buffer,
            upstreamContinuations: upstreamContinuations,
            upstreamsFinished: upstreamsFinished,
            downstreamPromise: nil
          )
          return .cancelTaskAndUpstreamContinuations(task, upstreamContinuations, Promise?.none)
        }
      } else {
        // Still have active upstreams
        self.state = .merging(
          task: task,
          buffer: buffer,
          upstreamContinuations: upstreamContinuations,
          upstreamsFinished: upstreamsFinished,
          downstreamPromise: promise
        )
        return .none
      }
      
    case .upstreamFailure:
      // Another upstream threw already so we can just ignore this finish
      return .none

    case .finished:
      // This is just everything finishing up, nothing to do here
      return .none

    case .modifying:
      preconditionFailure("Invalid state")
    }
  }
  
  mutating func upstreamThrew(_ error: Error) -> Action {
    switch self.state {
    case .initial:
      preconditionFailure(
        "Internal inconsistency current state \(self.state) and received upstreamThrew()"
      )
      
    case let .merging(task, buffer, upstreamContinuations, _, .some(promise)):
      // Have waiting promise - fail it immediately
      precondition(buffer.isEmpty, "INVARIANT violated: have promise but buffer not empty")
      precondition(upstreamContinuations.isEmpty, "Expected no stored upstream continuations when a downstream promise exists")
      self.state = .finished
      
      // Cancel task and continuations will be handled by task cancellation
      task?.cancel()
      
      // Store continuations to be cancelled in the promise error
      // Actually, just fail the promise and the task cancellation will handle the rest
      return .resumeDownstreamPromise(promise, .failure(error))
      
    case let .merging(task, buffer, upstreamContinuations, _, _):
      // No waiting promise - transition to failure state
      state = .upstreamFailure(buffer: buffer, error: error)
      return .cancelTaskAndUpstreamContinuations(task, upstreamContinuations, Promise?.none)
      
    case .upstreamFailure:
      // Another upstream threw already so we can just ignore this error
      return .none

    case .finished:
      // This is just everything finishing up, nothing to do here
      return .none

    case .modifying:
      preconditionFailure("Invalid state")
    }
  }
  
  mutating func cancelled() -> Action {
    switch self.state {
    case .initial:
      // Since we are only transitioning to merging when the task is started we
      // can be cancelled already.
      state = .finished

      return .none
      
    case let .merging(task, _, upstreamContinuations, _, promise):
      self.state = .finished
      return .cancelTaskAndUpstreamContinuations(task, upstreamContinuations, promise)
      
    case .upstreamFailure:
      // An upstream already threw  and we cancelled everything already.
      // We can just transition to finished now
      state = .finished

      return .none

    case .finished:
      // We are already finished so nothing to do here:
      return .none
      
    case .modifying:
      preconditionFailure("Invalid state")
    }
  }
}
