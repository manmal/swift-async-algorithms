import Lake

/-!
# Lake Package Configuration

In this file, we configure the `AsyncAlgorithmsLean` Lean 4 package, its library roots, and its two executables.
When you pass `-Kcoverage=true` (as `./coverage.sh` does), Lake switches `buildDir` to `.lake/build-coverage` and passes `-Dweak.coverage.instrument=true` so `instrumented` definitions record branch hits without polluting the default build artifacts.

Main targets:
- `AsyncAlgorithmsLean` (default): builds all library roots, proofs, derived components, and tests with `autoImplicit = false`.
- `transpile`: builds `Transpile.lean` (`lake exe transpile write|check <directory>`).
- `coverage`: builds `CoverageReport.lean` (run by `./coverage.sh`).
-/

open Lake DSL

/--
The build configuration sets `instrumented` to `true` whenever the `coverage` Lake config key is present (for example `-Kcoverage=true`).
-/
def instrumented : Bool := get_config? coverage == some "true"

-- Configure separate build output and coverage compiler flags when `instrumented` is active, and disable `autoImplicit` globally.
package AsyncAlgorithmsLean where
  buildDir := if instrumented then ".lake/build-coverage" else ".lake/build"
  leanOptions := #[⟨`autoImplicit, false⟩]
  moreLeanArgs := if instrumented then #["-Dweak.coverage.instrument=true"] else #[]

-- Default library target that compiles every root module of the project.
@[default_target]
lean_lib AsyncAlgorithmsLean where
  roots := #[`Coverage, `Swift, `Transpiler, `Shells, `Primitives, `Operators, `Derived, `Refinement, `Theorems, `Tests]

-- CLI executable for writing and checking generated Swift files under `Sources/TranspiledAsyncAlgorithms/`.
lean_exe transpile where
  root := `Transpile

-- Test and branch-coverage executable invoked by `Lean/coverage.sh`.
lean_exe coverage where
  root := `CoverageReport
