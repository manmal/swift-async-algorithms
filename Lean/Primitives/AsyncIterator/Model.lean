import Coverage

namespace Primitives

inductive IterationStep (Element Failure : Type) where
  | element (value : Element)
  | finished
  | failure (error : Failure)
  deriving BEq, Repr

structure AsyncIterator (Element Failure : Type) where
  script : Nat → IterationStep Element Failure

namespace AsyncIterator

variable {Element Failure : Type}

def next (iterator : AsyncIterator Element Failure) :
    IterationStep Element Failure × AsyncIterator Element Failure :=
  (iterator.script 0, { script := fun index => iterator.script (index + 1) })

instrumented
def ofList (elements : List Element) (ending : IterationStep Element Failure) :
    AsyncIterator Element Failure where
  script := fun index =>
    match elements[index]? with
    | some element => .element element
    | none => if index = elements.length then ending else .finished

end AsyncIterator

instrumented
def results {State Result : Type} (next : State → Result × State) :
    Nat → State → List Result
  | 0, _ => []
  | count + 1, state => (next state).1 :: results next count (next state).2

instrumented
def stateAfter {State Result : Type} (next : State → Result × State) :
    Nat → State → State
  | 0, state => state
  | count + 1, state => stateAfter next count (next state).2

end Primitives
