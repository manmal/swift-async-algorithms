import Transpiler
import Primitives.LockedStateMachine.Model

derive_swift LockedStateMachine as "LockedStateMachineCore" [WaitOutcome, Action]
