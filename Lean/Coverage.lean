import Coverage.Hit
import Coverage.Instrument

/-!
# Branch Coverage

In this file, we re-export the branch coverage modules for Lean source files.
You import `Coverage` to use the `instrumented` command prefix and the `registered_branches%` term elaborator.
When the build sets `-Kcoverage=true`, the instrument wraps each `match` arm and `if` branch in `instrumented` definitions and records every branch location.
-/
