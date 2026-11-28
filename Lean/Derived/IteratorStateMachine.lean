import Transpiler
import Primitives.IteratorStateMachine.Model

derive_swift Primitives as "IteratorStateMachineCore" [IteratorEvent, IteratorAction]
