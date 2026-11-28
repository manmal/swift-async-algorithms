import Coverage

namespace LockedStateMachine

inductive WaitOutcome where
  | resumed
  | cancelled
  deriving DecidableEq, Repr

inductive Action (Output Failure Handle Context : Type) where
  | complete (output : Output)
  | fail (error : Failure)
  | trap (message : String)
  | create (context : Context)
  | wait (handle : Handle) (cancellable : Bool) (context : Context)
  | resume (handle : Handle) (context : Context)
  deriving DecidableEq, Repr

end LockedStateMachine
