import Tests

def unmeasuredModuleSuffixes : List String := [".Model", ".Driver"]

def moduleOf (branch : String) : String :=
  (branch.splitOn ":").headD branch

def runTests : IO UInt32 := do
  let failures := (Tests.all.filter fun test => !test.passes ()).map (·.name)
  let shellFailures ← Tests.Shells.failures
  for failure in failures ++ shellFailures do
    IO.println s!"FAILED: {failure}"
  let count := Tests.all.length + Shells.files.length
  IO.println s!"{count - failures.length - shellFailures.length}/{count} tests passed"
  return if failures.isEmpty && shellFailures.isEmpty then 0 else 1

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

def main (arguments : List String) : IO UInt32 :=
  match arguments with
  | ["run"] => runTests
  | ["report", capture] => report capture
  | _ => do
    IO.eprintln "usage: coverage (run | report <file>)"
    return 2
