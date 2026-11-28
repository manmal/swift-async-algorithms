import Transpiler

namespace Tests.Transpiler.Buffer

structure State (Element Failure : Type) where
  pending : Option Element := none
  delivered : Nat := 0
  isOpen : Bool := true
  label : String := "idle"

inductive Event (Element Failure : Type) where
  | offer (element : Element)
  | take
  | close (reason : String)
  | fail (failure : Failure)

inductive Action (Element Failure : Type) where
  | idle
  | deliver (element : Element) (count : Nat)
  | reject (reason : String)
  | report (failure : Failure)

def canOffer {Element Failure : Type} (state : State Element Failure) : Bool :=
  match state.pending with
  | some _ => false
  | none => state.isOpen

def transition {Element Failure : Type} (state : State Element Failure) (event : Event Element Failure) :
    Action Element Failure × State Element Failure :=
  match event, state.pending with
  | .offer element, none =>
    if canOffer state then (.idle, { state with pending := some element })
    else (.reject "closed", state)
  | .offer _, some _ => (.reject "full", state)
  | .take, some element =>
    let count := state.delivered + 1
    (.deliver element count, { state with pending := none, delivered := count })
  | .take, none => (.idle, state)
  | .close reason, _ => (.reject reason, { state with isOpen := false, label := reason })
  | .fail failure, _ => (.report failure, {})

def outcome {Element Failure : Type} (state : State Element Failure) (failure : Failure) :
    Except Failure (Option Element) :=
  match state.isOpen, state.pending with
  | true, pending => .ok pending
  | false, _ => .error failure

def unwrap {Element Failure : Type} (result : Except Failure Element) (fallback : Element) : Element × Bool :=
  match result with
  | .ok value => (value, true)
  | .error _ => (fallback, false)

def describe {Element Failure : Type} (state : State Element Failure) : String × Unit :=
  bif state.isOpen && !(state.label == "idle") then (state.label, ()) else ("closed", ())

end Tests.Transpiler.Buffer

derive_swift Tests.Transpiler.Buffer as "BufferCore"
  [State, Event, Action, canOffer, transition, outcome, unwrap, describe]

namespace Tests.Transpiler.Queue

structure Waiter where
  identifier : Nat
  label : String

def firstOrNone {Element : Type} (elements : List Element) : Option Element :=
  match elements with
  | [] => none
  | head :: _ => some head

def dropHead {Element : Type} (elements : List Element) : List Element :=
  match elements with
  | _ :: tail => tail
  | [] => []

def keepAll {Element : Type} (elements : List Element) : List Element :=
  match elements with
  | [] => []
  | other => other

def remaining (waiters : List Waiter) (identifier : Nat) : List Waiter :=
  waiters.filter (fun waiter => !(waiter.identifier == identifier))

def labelled (waiters : List Waiter) (label : String) : List Waiter :=
  List.filter (fun waiter => waiter.label == label) waiters

def total {Element : Type} (first : List Element) (second : List Element) : Nat :=
  (first ++ second).length

def enqueue {Element : Type} (elements : List Element) (element : Element) : List Element :=
  elements ++ [element]

def push {Element : Type} (elements : List Element) (first : Element) (second : Element) : List Element :=
  first :: second :: elements

def hasElements {Element : Type} (elements : List Element) : Bool :=
  !elements.isEmpty

def pick {Element : Type} (elements : List Element) (fallback : Element) : Element :=
  match firstOrNone elements with
  | some element => element
  | none => fallback

def countOf (waiters : List Waiter) (identifier : Nat) : Nat :=
  (remaining waiters identifier).length + 0

end Tests.Transpiler.Queue

derive_swift Tests.Transpiler.Queue as "QueueCore"
  [Waiter, firstOrNone, dropHead, keepAll, remaining, labelled, total, enqueue, push, hasElements, pick, countOf]

namespace Tests.Transpiler.Signal

inductive Level where
  | low
  | high

inductive Step (Output Failure : Type) where
  | emit (output : Output)
  | finish
  | fail (failure : Failure)

def invert (level : Level) : Level :=
  match level with
  | .low => .high
  | .high => .low

def emitBoth {Output Failure : Type} (output : Output) (level : Level) : Step Output Failure × Level :=
  (.emit output, invert level)

end Tests.Transpiler.Signal

derive_swift Tests.Transpiler.Signal as "SignalCore" [Level, Step, invert, emitBoth]

namespace Tests.Transpiler.Relay

structure State (Element : Type) where
  level : Tests.Transpiler.Signal.Level
  last : Option Element

def forward {Element : Type} (state : State Element) (element : Element) :
    Tests.Transpiler.Signal.Step Element Bool × State Element :=
  match Tests.Transpiler.Signal.emitBoth element state.level with
  | (step, level) => (step, { level := level, last := some element })

end Tests.Transpiler.Relay

derive_swift Tests.Transpiler.Relay as "RelayCore" [State, forward]

namespace Tests.Transpiler.Manual

def choose (flag : Bool) (count : Nat) : Nat :=
  if flag then count + 1 else count

end Tests.Transpiler.Manual

derive_swift Tests.Transpiler.Manual as "ManualCore" [choose] manual [choose]

theorem Tests.Transpiler.Manual.choose.swift_validation :
    Tests.Transpiler.Manual.choose.swiftValidation Tests.Transpiler.Manual.choose.swiftDeclaration := by
  intro flag count
  cases flag <;> rfl

certify_swift Tests.Transpiler.Manual

namespace Tests.Transpiler.Nested

structure Marker where
  deriving DecidableEq, Repr

inductive Tag (Unused : Type) where
  | plain
  deriving DecidableEq, Repr

def classify {Unused : Type} (marker : Marker) (value : Option (Except Empty (Option Nat))) (tag : Tag Unused) :
    Marker × Nat × Tag Unused :=
  match value with
  | some (.ok (some count)) => (marker, count, tag)
  | some (.ok none) => (marker, 1, .plain)
  | _ => (marker, 0, tag)

end Tests.Transpiler.Nested

derive_swift Tests.Transpiler.Nested as "NestedCore" [Marker, Tag, classify]
