import Shells

namespace Tests.Shells

def directory : System.FilePath :=
  "../Sources/TranspiledAsyncAlgorithms"

def failures : IO (List String) :=
  _root_.Shells.files.filterMapM fun file => do
    let onDisk ← IO.FS.readFile (directory / file.path)
    return if onDisk == file.print then none else some s!"Shells: {file.path} differs from the file on disk"

end Tests.Shells
