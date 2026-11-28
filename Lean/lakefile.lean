import Lake
open Lake DSL

def instrumented : Bool := (get_config? coverage).isSome

package AsyncAlgorithmsLean where
  buildDir := if instrumented then ".lake/build-coverage" else ".lake/build"
  leanOptions := #[⟨`autoImplicit, false⟩]
  moreLeanArgs := if instrumented then #["-Dweak.coverage.instrument=true"] else #[]

@[default_target]
lean_lib AsyncAlgorithmsLean where
  roots := #[`Coverage, `Swift, `Transpiler, `Shells, `Primitives, `Operators, `Derived, `Refinement, `Theorems, `Tests]

lean_exe transpile where
  root := `Transpile

lean_exe coverage where
  root := `CoverageReport
