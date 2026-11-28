import Shells.Components

namespace Shells

def files : List Swift.SourceFile := [
  cancellableContinuation.sourceFile,
  asyncMutex.sourceFile,
  finishedSequence.sourceFile,
  asyncSingleSequence.sourceFile,
  asyncPairwiseSequence.sourceFile,
  unwrapResultSequence.sourceFile
]

end Shells
