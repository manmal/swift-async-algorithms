/-!
# Coverage Hit Probe

In this file, we define the runtime probe that reports branch execution during coverage runs.
The coverage instrument inserts calls to `Coverage.hit` into each branch of an `instrumented` definition.
The probe writes one marker line to standard error and then runs the original branch expression unchanged.

Main definitions:
- `hit`: emits one `COVERAGE` trace line and evaluates the branch continuation.
-/

namespace Coverage

/--
The coverage instrument calls `hit` to record execution of one `branch` identifier and return the result of `continuation`.

The runtime uses `dbgTrace` to print `COVERAGE <branch>` to standard error before it evaluates `continuation ()`.
Because the probe evaluates `continuation` unconditionally, the probe preserves the value of the original expression.
-/
def hit {α : Type} (branch : String) (continuation : Unit → α) : α :=
  dbgTrace ("COVERAGE " ++ branch) continuation

end Coverage
