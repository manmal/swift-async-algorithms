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
import Foundation

// MARK: - Promise

/// A thread-safe, one-shot box for handling the async handoff between producer and consumer.
/// Handles the race between continuation registration and result delivery.
@available(AsyncAlgorithms 1.0, *)
final class MergePromise<Element: Sendable>: @unchecked Sendable {
  private enum State {
    case pending                                        // No continuation yet, no result yet
    case waiting(CheckedContinuation<Element?, Error>)  // Continuation registered, waiting for result
    case completed(Result<Element?, Error>)            // Result buffered, waiting for continuation
    case resolved                                       // Terminal state - handoff completed
  }
  
  private let lock = Lock.allocate()
  private var state: State = .pending
  
  /// Register a continuation to be resumed when result is available.
  /// If result is already available, resumes immediately.
  func register(_ continuation: CheckedContinuation<Element?, Error>) {
    let continueWithResult: Result<Element?, any Error>? = lock.withLock {
      switch state {
      case .pending:
        state = .waiting(continuation)
        return nil
        
      case .completed(let result):
        state = .resolved
        return result
        
      case .waiting:
        fatalError("MergePromise: double registration attempted")
        
      case .resolved:
        fatalError("MergePromise: registration after resolution")
      }
    }
    if let continueWithResult {
      continuation.resume(with: continueWithResult)
    }
  }
  
  /// Fulfill the promise with an element.
  func fulfill(_ element: Element?) {
    complete(.success(element))
  }
  
  /// Fail the promise with an error.
  func fail(_ error: Error) {
    complete(.failure(error))
  }
  
  /// Cancel the promise (completes with CancellationError).
  func cancel() {
    fulfill(nil)
  }
  
  private func complete(_ result: Result<Element?, Error>) {
    let continueWithResult: (Result<Element?, any Error>, CheckedContinuation<Element?, Error>)? =
    lock.withLock {
      switch state {
      case .waiting(let continuation):
        // Normal case - continuation was registered
        state = .resolved
        return (result, continuation)
        
      case .pending:
        // Result arrives before continuation
        state = .completed(result)
        return nil
        
      case .completed, .resolved:
        // Already completed - ignore duplicate completion
        return nil
      }
    }
    
    if let continueWithResult {
      continueWithResult.1.resume(with: continueWithResult.0)
    }
  }
}

// MARK: - MergeStorage

@available(AsyncAlgorithms 1.0, *)
final class MergeStorage<
  Base1: AsyncSequence,
  Base2: AsyncSequence,
  Base3: AsyncSequence
>: @unchecked Sendable where
Base1.Element == Base2.Element,
Base1.Element == Base3.Element,
Base1: Sendable, Base2: Sendable, Base3: Sendable,
Base1.Element: Sendable {
  
  typealias Element = Base1.Element
  typealias Promise = MergePromise<Element>
  typealias UpstreamContinuation = CheckedContinuation<Void, Error>
  
  /// The lock that protects our state.
  private let lock = Lock.allocate()
  /// The state machine.
  private var stateMachine: MergeStateMachine<Base1, Base2, Base3>

  init(
    base1: Base1,
    base2: Base2,
    base3: Base3?
  ) {
    stateMachine = .init(base1: base1, base2: base2, base3: base3)
  }

  deinit {
    self.lock.deinitialize()
  }

  func iteratorDeinitialized() {
    let action = self.lock.withLock {
      stateMachine.iteratorDeinitialized()
    }
    
    executeAction(action)
  }
  
  func next() async rethrows -> Element? {
    // Fast path - check for immediately available element
    let immediateAction = self.lock.withLock {
      stateMachine.next()
    }
    
    switch immediateAction {
    case .returnElement(let element):
      return try element.get()
      
    case .returnNil:
      return nil
      
    case .suspendWithPromise(let promise, let upstreamContinuations, let shouldStartTask):
      // Resume upstream continuations first (outside lock)
      // These are continuations that were waiting for downstream demand
      for continuation in upstreamContinuations {
        continuation.resume(returning: ())
      }
      
      // Start task if needed (outside lock)
      if let (base1, base2, base3) = shouldStartTask {
        startTask(base1: base1, base2: base2, base3: base3)
      }
      
      // Suspend and wait for promise to be fulfilled
      return try await withTaskCancellationHandler {
        try await withCheckedThrowingContinuation { continuation in
          promise.register(continuation)
        }
      } onCancel: {
        let cancelAction = self.lock.withLock {
          stateMachine.cancelled()
        }
        executeAction(cancelAction)
      }
      
    default:
      fatalError("Unexpected action from next(): \(immediateAction)")
    }
  }
  
  // MARK: - Private Helpers
  
  private func startTask(base1: Base1, base2: Base2, base3: Base3?) {
    let task = Task {
      await withThrowingTaskGroup(of: Void.self) { group in
        self.iterateAsyncSequence(base1, in: &group)
        self.iterateAsyncSequence(base2, in: &group)
        
        if let base3 {
          self.iterateAsyncSequence(base3, in: &group)
        }
        
        do {
          while let _ = try await group.next() {
            // Continue draining the group
          }
        } catch {
          // One of the upstream sequences threw an error
          let action = self.lock.withLock {
            stateMachine.upstreamThrew(error)
          }
          executeAction(action)
          group.cancelAll()
        }
      }
    }
    
    // Inform state machine that task has been started
    let action = self.lock.withLock {
      stateMachine.taskStarted(task)
    }
    executeAction(action)
  }

  private func iterateAsyncSequence<AsyncSequence: _Concurrency.AsyncSequence>(
    _ base: AsyncSequence,
    in taskGroup: inout ThrowingTaskGroup<Void, Error>
  ) where AsyncSequence.Element == Base1.Element, AsyncSequence: Sendable {
    taskGroup.addTask {
      var iterator = base.makeAsyncIterator()
      
      loop: while true {
        // Wait for demand signal from downstream
        try await withCheckedThrowingContinuation { (continuation: CheckedContinuation<Void, Error>) in
          let action = self.lock.withLock {
            self.stateMachine.childTaskSuspended(continuation)
          }

          switch action {
          case .resumeContinuation:
            // Resume immediately - we have demand
            // Note: The continuation in the action is the same one we passed in
            continuation.resume(returning: ())
          case .resumeContinuationWithError(_, let error):
            // Resume with error
            continuation.resume(throwing: error)
          case .none:
            // Continuation stored, will be resumed later
            break
          case .returnElement, .returnNil, .suspendWithPromise, .resumeDownstreamPromise,
              .cancelTaskAndUpstreamContinuations:
            break
          }
        }
        
        // Fetch next element from upstream
        if let element = try await iterator.next() {
          let action = self.lock.withLock {
            self.stateMachine.elementProduced(element)
          }
          self.executeAction(action)
        } else {
          // Upstream finished
          let action = self.lock.withLock {
            self.stateMachine.upstreamFinished()
          }
          self.executeAction(action)
          break loop
        }
      }
    }
  }
  
  private func executeAction(_ action: MergeStateMachine<Base1, Base2, Base3>.Action) {
    switch action {
    case .none:
      break
      
    case .resumeDownstreamPromise(let promise, let result):
      switch result {
      case .success(let element):
        promise.fulfill(element)
      case .failure(let error):
        promise.fail(error)
      }
      
    case let .cancelTaskAndUpstreamContinuations(task, upstreamContinuations, downstreamPromise):
      for continuation in upstreamContinuations {
        continuation.resume(throwing: CancellationError())
      }
      if let downstreamPromise {
        downstreamPromise.cancel()
      }
      task?.cancel()
      
    case .resumeContinuation(_):
      // This should be handled directly in iterateAsyncSequence, not here
      fatalError("resumeContinuation should not reach executeAction")
      
    case .resumeContinuationWithError(_, _):
      // This should be handled directly in iterateAsyncSequence, not here
      fatalError("resumeContinuationWithError should not reach executeAction")
      
    case .returnElement, .returnNil, .suspendWithPromise:
      break
    }
  }
}
