import Derived
import Shells

open Swift

def generatedFiles : List SourceFile :=
  Derived.components.map (fun component => Shells.generated (component.sourceFile (component.name ++ ".swift")))
    ++ Shells.files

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

def main (arguments : List String) : IO UInt32 :=
  match arguments with
  | ["check", directory] => check directory
  | ["write", directory] => write directory
  | _ => do
    IO.eprintln "usage: transpile (check | write) <directory>"
    return 2
