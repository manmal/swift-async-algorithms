import Transpiler

/-!
# Whole-Model Validation Audit Tests

In this file, we test `require_validated_models` at build time using `#guard_msgs`.
The first check verifies that `require_validated_models` reports both an omitted model function (`Partial.double`) and an unproved manual function (`Unproved.negate`).
After we prove `Unproved.negate.swift_validation`, the second check verifies that only `Partial.double` remains reported.
-/

namespace Tests.Transpiler.Validation.Partial
/-- Test function included in `PartialCore` and automatically validated. -/
def increment (count : Nat) : Nat := count + 1
/-- Test function intentionally omitted from `PartialCore` so `require_validated_models` reports it. -/
def double (count : Nat) : Nat := count + count
end Tests.Transpiler.Validation.Partial

-- Derive `PartialCore` without `double`.
derive_swift Tests.Transpiler.Validation.Partial as "PartialCore" [increment]

namespace Tests.Transpiler.Validation.Unproved
/-- Test function derived with `manual [negate]` so we can test missing and then completed proofs. -/
def negate (flag : Bool) : Bool := !flag
end Tests.Transpiler.Validation.Unproved

-- Derive `UnprovedCore` without proving `negate.swift_validation` yet.
derive_swift Tests.Transpiler.Validation.Unproved as "UnprovedCore" [negate] manual [negate]

/--
error: require_validated_models: these functions of derived model files have no validation theorem:
  Tests.Transpiler.Validation.Partial.double in Tests.Transpiler.Validation
  Tests.Transpiler.Validation.Unproved.negate in Tests.Transpiler.Validation
-/
#guard_msgs in
require_validated_models

/--
We prove `Unproved.negate.swift_validation` by case analysis on `flag` so the second `require_validated_models` check clears it.
-/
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
