import Shells

/-!
# Generated Shell Comparison Tests

In this file, we define the IO test helper that compares all six generated Swift shell files against the checked-in files under `../Sources/TranspiledAsyncAlgorithms`.
The coverage runner calls `Tests.Shells.failures` in `CoverageReport.runTests` to verify shell synchronization and cover every shell generator branch.

Main definitions:
- `directory`: relative path to the checked-in Swift target directory.
- `failures`: reads each shell file from disk and returns a failure message for any mismatch.
-/

namespace Tests.Shells

/--
The shell test helper reads checked-in Swift files from `directory` (`../Sources/TranspiledAsyncAlgorithms`).
-/
def directory : System.FilePath :=
  "../Sources/TranspiledAsyncAlgorithms"

/--
The coverage runner calls `Tests.Shells.failures` to compare each printed file in `Shells.files` against disk and collect any mismatch messages.
-/
def failures : IO (List String) :=
  _root_.Shells.files.filterMapM fun file => do
    let onDisk ← IO.FS.readFile (directory / file.path)
    return if onDisk == file.print then none else some s!"Shells: {file.path} differs from the file on disk"

end Tests.Shells
