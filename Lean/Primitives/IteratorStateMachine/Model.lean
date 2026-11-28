namespace Primitives

inductive IteratorEvent (Element : Type) where
  | next
  | pulled (element : Option Element)

inductive IteratorAction (Output Failure : Type) where
  | emit (output : Output)
  | finish
  | fail (error : Failure)
  | pull

end Primitives
