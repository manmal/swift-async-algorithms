import Tests

/-!
# Test Runner and Branch Coverage Report (`./coverage.sh`)

In this file, we define the `coverage` executable invoked by `Lean/coverage.sh`.
In `run` mode, the executable runs every pure unit test in `Tests.all` and every on-disk shell comparison in `Tests.Shells.failures`.
When built with `-Kcoverage=true`, `Coverage.hit` writes `COVERAGE <branch>` trace lines to standard error during `run`.
In `report <file>` mode, the executable reads that captured stderr file and compares it against `registered_branches%`.
It skips `.Model` and `.Driver` modules and requires 100% branch coverage on every measured module.

Main definitions:
- `unmeasuredModuleSuffixes` and `moduleOf`: filter out model and driver modules from coverage enforcement.
- `runTests`, `report`, and `main`: execute tests, compute per-module coverage tables, and parse CLI arguments.
-/

/--
The coverage reporter skips modules ending in `.Model` or `.Driver` because formal proofs and validation cover them instead of unit-test execution.
-/
def unmeasuredModuleSuffixes : List String := [".Model", ".Driver"]

/--
The coverage reporter calls `moduleOf` to extract the leading module name before the first `:` from a `module:line:column:kind` branch identifier.
-/
def moduleOf (branch : String) : String :=
  (branch.splitOn ":").headD branch

/--
The executable runs `runTests` to evaluate `Tests.all` and `Tests.Shells.failures`, print each failure and the pass count, and return `0` only if all tests pass.
-/
def runTests : IO UInt32 := do
  let failures := (Tests.all.filter fun test => !test.passes ()).map (·.name)
  let shellFailures ← Tests.Shells.failures
  for failure in failures ++ shellFailures do
    IO.println s!"FAILED: {failure}"
  let count := Tests.all.length + Shells.files.length
  IO.println s!"{count - failures.length - shellFailures.length}/{count} tests passed"
  return if failures.isEmpty && shellFailures.isEmpty then 0 else 1

/--
The executable runs `report` on captured stderr file `capture` to compare hit branches against `registered_branches%` for every measured module.

The command fails with exit code `1` if no branches are registered or if any measured module has an uncovered branch.
-/
def report (capture : System.FilePath) : IO UInt32 := do
  let registered := registered_branches%
  if registered.isEmpty then
    IO.println "no branch is registered: build with `lake -R -Kcoverage=true build coverage`"
    return 1
  let hits := ((← IO.FS.readFile capture).splitOn "\n").filterMap (·.dropPrefix? "COVERAGE ")
    |>.map (·.toString)
  let modules := (registered.map moduleOf).eraseDups.mergeSort (· ≤ ·)
  let mut failed := false
  for module in modules do
    if unmeasuredModuleSuffixes.any (module.endsWith ·) then
      IO.println s!"{module}: not measured"
      continue
    let branches := registered.filter (moduleOf · == module)
    let uncovered := branches.filter (!hits.contains ·)
    IO.println s!"{module}: {branches.length - uncovered.length}/{branches.length}"
    for branch in uncovered do
      IO.println s!"  uncovered: {branch}"
    if !uncovered.isEmpty then
      failed := true
  return if failed then 1 else 0

/--
The executable entry point `main` dispatches `run` and `report <file>` and exits with status `2` on invalid arguments.
-/
def main (arguments : List String) : IO UInt32 :=
  match arguments with
  | ["run"] => runTests
  | ["report", capture] => report capture
  | _ => do
    IO.eprintln "usage: coverage (run | report <file>)"
    return 2
