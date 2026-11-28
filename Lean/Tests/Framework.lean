import Swift.Interpreter

open Swift

namespace Tests

structure Test where
  name : String
  passes : Unit → Bool

def expect {Result : Type} [BEq Result] (name : String) (actual : Unit → Result) (expected : Result) :
    Test where
  name := name
  passes := fun _ => actual () == expected

end Tests
