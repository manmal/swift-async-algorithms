import Transpiler

namespace Tests.Transpiler.Validation.Partial
def increment (count : Nat) : Nat := count + 1
def double (count : Nat) : Nat := count + count
end Tests.Transpiler.Validation.Partial

derive_swift Tests.Transpiler.Validation.Partial as "PartialCore" [increment]

namespace Tests.Transpiler.Validation.Unproved
def negate (flag : Bool) : Bool := !flag
end Tests.Transpiler.Validation.Unproved

derive_swift Tests.Transpiler.Validation.Unproved as "UnprovedCore" [negate] manual [negate]

/--
error: require_validated_models: these functions of derived model files have no validation theorem:
  Tests.Transpiler.Validation.Partial.double in Tests.Transpiler.Validation
  Tests.Transpiler.Validation.Unproved.negate in Tests.Transpiler.Validation
-/
#guard_msgs in
require_validated_models

theorem Tests.Transpiler.Validation.Unproved.negate.swift_validation :
    Tests.Transpiler.Validation.Unproved.negate.swiftValidation
      Tests.Transpiler.Validation.Unproved.negate.swiftDeclaration := by
  intro flag
  cases flag <;> rfl

/--
error: require_validated_models: these functions of derived model files have no validation theorem:
  Tests.Transpiler.Validation.Partial.double in Tests.Transpiler.Validation
-/
#guard_msgs in
require_validated_models
