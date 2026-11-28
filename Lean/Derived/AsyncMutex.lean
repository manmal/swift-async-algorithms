import Derived.LockedStateMachine
import Operators.AsyncMutex.Model

derive_swift AsyncMutex as "AsyncMutexCore" [Waiter, State, Context, Failure, Event, release, enqueue, transition]
