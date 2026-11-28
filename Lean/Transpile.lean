import Derived
import Shells

/-!
# Swift Transpilation CLI (`lake exe transpile`)

In this file, we define the `transpile` command-line executable (`lake exe transpile write|check <directory>`).
It emits all eight certified core files from `Derived.components` and all six shell files from `Shells.files` into a target directory (normally `../Sources/TranspiledAsyncAlgorithms`).
In `check` mode, the command verifies that the directory matches the generated files byte for byte with no missing, changed, or extra files.
In `write` mode, the command removes stale generated files that carry `Shells.generatedNotice`, keeps hand-written files, and writes every current generated file.

Main definitions:
- `generatedFiles`: combined list of all 14 generated `Swift.SourceFile` outputs.
- `firstDifference`: locates the first differing line between generated text and disk text.
- `check`, `write`, and `main`: CLI subcommands and entry point.
-/

open Swift

/--
The CLI builds `generatedFiles` by wrapping each certified component from `Derived.components` with `Shells.generated` and appending `Shells.files`.
-/
def generatedFiles : List SourceFile :=
  Derived.components.map (fun component => Shells.generated (component.sourceFile (component.name ++ ".swift")))
    ++ Shells.files

/--
The CLI calls `firstDifference` to report the 1-based line number and line text where generated output first differs from the file on disk.
-/
def firstDifference (expected actual : List String) (line : Nat := 1) : String :=
  match expected, actual with
  | [], [] => "no difference"
  | expectedLine :: expectedRest, actualLine :: actualRest =>
    if expectedLine == actualLine then
      firstDifference expectedRest actualRest (line + 1)
    else
      s!"line {line}\n  generated: {expectedLine}\n  on disk:   {actualLine}"
  | expectedLine :: _, [] => s!"line {line}\n  generated: {expectedLine}\n  on disk:   <end of file>"
  | [], actualLine :: _ => s!"line {line}\n  generated: <end of file>\n  on disk:   {actualLine}"

/--
The CLI runs `check` to verify that `directory` contains every file in `generatedFiles` identically and has no extra entries.

The command prints `identical:`, `MISSING:`, `DIFFERENT:`, or `EXTRA:` for each entry and returns exit code `0` on full match or `1` otherwise.
-/
def check (directory : System.FilePath) : IO UInt32 := do
  let mut failures := 0
  for file in generatedFiles do
    let path := directory / file.path
    if !(← path.pathExists) then
      failures := failures + 1
      IO.println s!"MISSING: {path}"
      continue
    let onDisk ← IO.FS.readFile path
    if onDisk == file.print then
      IO.println s!"identical: {path}"
    else
      failures := failures + 1
      IO.println s!"DIFFERENT: {path}, {firstDifference (file.print.splitOn "\n") (onDisk.splitOn "\n")}"
  for entry in ← directory.readDir do
    if !generatedFiles.any (·.path == entry.fileName) then
      failures := failures + 1
      IO.println s!"EXTRA: {entry.path}"
  return if failures == 0 then 0 else 1

/--
The CLI runs `write` to create `directory`, remove obsolete generated files carrying `Shells.generatedNotice`, keep unrelated files or directories, and write every file in `generatedFiles`.
-/
def write (directory : System.FilePath) : IO UInt32 := do
  IO.FS.createDirAll directory
  for entry in ← directory.readDir do
    if !generatedFiles.any (·.path == entry.fileName) then
      if (← entry.path.isDir) then
        IO.println s!"kept, not a generated file: {entry.path}"
      else if (← IO.FS.readFile entry.path).startsWith ("// " ++ Shells.generatedNotice) then
        IO.FS.removeFile entry.path
        IO.println s!"removed: {entry.path}"
      else
        IO.println s!"kept, not a generated file: {entry.path}"
  for file in generatedFiles do
    IO.FS.writeFile (directory / file.path) file.print
    IO.println s!"wrote: {directory / file.path}"
  return 0

/--
The executable entry point `main` dispatches `check <directory>` and `write <directory>` and exits with status `2` on invalid arguments.
-/
def main (arguments : List String) : IO UInt32 :=
  match arguments with
  | ["check", directory] => check directory
  | ["write", directory] => write directory
  | _ => do
    IO.eprintln "usage: transpile (check | write) <directory>"
    return 2
