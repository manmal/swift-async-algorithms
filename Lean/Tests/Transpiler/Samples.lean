import Transpiler

/-!
# Transpiler Sample Components

In this file, we define six synthetic Lean components (`Buffer`, `Queue`, `Signal`, `Relay`, `Manual`, and `Nested`) and derive Swift cores for them.
The test modules `Output`, `Axioms`, and `Units` use these components to check golden Swift output, axiom cleanliness, and transpiler features.

Sample components:
- `Buffer`: structures with defaults, enums, `if`, `let`, `bif` (`cond`), and `Except` with a generic `Failure`.
- `Queue`: `List` patterns, `List.filter`, `List.isEmpty`, `List.length`, `++`, and `::` chains.
- `Signal` and `Relay`: cross-component foreign types and foreign function calls.
- `Manual`: `derive_swift ... manual [...]`, a hand-written `swift_validation` proof, and `certify_swift`.
- `Nested`: zero-field structure, unused type parameter, `Except Empty`, and nested `Option`/`Except` patterns.
-/

namespace Tests.Transpiler.Buffer

/--
The `Buffer` sample stores an optional pending element, a delivery count, an open flag, and a status label.
-/
structure State (Element Failure : Type) where
  /-- Currently buffered element, or `none` when empty. -/
  pending : Option Element := none
  /-- Number of elements delivered so far. -/
  delivered : Nat := 0
  /-- Whether the buffer still accepts offers. -/
  isOpen : Bool := true
  /-- Status label string initialized to `"idle"`. -/
  label : String := "idle"

/--
The `Buffer` sample receives one `Event` per transition.
-/
inductive Event (Element Failure : Type) where
  /-- Offers `element` into the buffer. -/
  | offer (element : Element)
  /-- Takes the pending element if present. -/
  | take
  /-- Closes the buffer with `reason`. -/
  | close (reason : String)
  /-- Reports an external `failure` and resets the buffer. -/
  | fail (failure : Failure)

/--
The `Buffer` sample returns one `Action` paired with its next `State`.
-/
inductive Action (Element Failure : Type) where
  /-- No output action occurs. -/
  | idle
  /-- Delivers `element` together with the updated `count`. -/
  | deliver (element : Element) (count : Nat)
  /-- Rejects an operation with `reason`. -/
  | reject (reason : String)
  /-- Reports `failure` to the caller. -/
  | report (failure : Failure)

/--
The `Buffer` sample calls `canOffer` to check that `pending` is `none` and `isOpen` is `true`.
-/
def canOffer {Element Failure : Type} (state : State Element Failure) : Bool :=
  match state.pending with
  | some _ => false
  | none => state.isOpen

/--
The `Buffer` sample calls `transition` to exercise two-discriminant `match`, own helper calls (`canOffer`), `if`, `let`, structure update, and default construction.
-/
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

/--
The `Buffer` sample calls `outcome` to test `Except` return types with a generic `Failure` parameter.
-/
def outcome {Element Failure : Type} (state : State Element Failure) (failure : Failure) :
    Except Failure (Option Element) :=
  match state.isOpen, state.pending with
  | true, pending => .ok pending
  | false, _ => .error failure

/--
The `Buffer` sample calls `unwrap` to test pattern matching on `Except.ok` and `Except.error`.
-/
def unwrap {Element Failure : Type} (result : Except Failure Element) (fallback : Element) : Element × Bool :=
  match result with
  | .ok value => (value, true)
  | .error _ => (fallback, false)

/--
The `Buffer` sample calls `describe` to test `bif` (`cond`), `&&`, `!`, string `==`, and `Unit` tuples.
-/
def describe {Element Failure : Type} (state : State Element Failure) : String × Unit :=
  bif state.isOpen && !(state.label == "idle") then (state.label, ()) else ("closed", ())

end Tests.Transpiler.Buffer

-- Derive `BufferCore` automatically with `swift_validation`.
derive_swift Tests.Transpiler.Buffer as "BufferCore"
  [State, Event, Action, canOffer, transition, outcome, unwrap, describe]

namespace Tests.Transpiler.Queue

/--
The `Queue` sample stores one waiter with an `identifier` and a `label` for `List.filter` tests.
-/
structure Waiter where
  /-- Numeric waiter identifier. -/
  identifier : Nat
  /-- Text label for string-equality filtering. -/
  label : String

/--
The `Queue` sample calls `firstOrNone` to test `[]` and `head :: _` list patterns.
-/
def firstOrNone {Element : Type} (elements : List Element) : Option Element :=
  match elements with
  | [] => none
  | head :: _ => some head

/--
The `Queue` sample calls `dropHead` to test `_ :: tail` list patterns.
-/
def dropHead {Element : Type} (elements : List Element) : List Element :=
  match elements with
  | _ :: tail => tail
  | [] => []

/--
The `Queue` sample calls `keepAll` to test `[]` with a catch-all variable pattern `other`.
-/
def keepAll {Element : Type} (elements : List Element) : List Element :=
  match elements with
  | [] => []
  | other => other

/--
The `Queue` sample calls `remaining` to test `List.filter` with negated `Nat` equality.
-/
def remaining (waiters : List Waiter) (identifier : Nat) : List Waiter :=
  waiters.filter (fun waiter => !(waiter.identifier == identifier))

/--
The `Queue` sample calls `labelled` to test `List.filter` with `String` equality.
-/
def labelled (waiters : List Waiter) (label : String) : List Waiter :=
  List.filter (fun waiter => waiter.label == label) waiters

/--
The `Queue` sample calls `total` to test `++` followed by `.length`.
-/
def total {Element : Type} (first : List Element) (second : List Element) : Nat :=
  (first ++ second).length

/--
The `Queue` sample calls `enqueue` to test appending a singleton list literal `elements ++ [element]`.
-/
def enqueue {Element : Type} (elements : List Element) (element : Element) : List Element :=
  elements ++ [element]

/--
The `Queue` sample calls `push` to test nested `::` folding into `[first, second] + elements`.
-/
def push {Element : Type} (elements : List Element) (first : Element) (second : Element) : List Element :=
  first :: second :: elements

/--
The `Queue` sample calls `hasElements` to test negated `List.isEmpty`.
-/
def hasElements {Element : Type} (elements : List Element) : Bool :=
  !elements.isEmpty

/--
The `Queue` sample calls `pick` to test calling an own helper (`firstOrNone`) as a `match` discriminant.
-/
def pick {Element : Type} (elements : List Element) (fallback : Element) : Element :=
  match firstOrNone elements with
  | some element => element
  | none => fallback

/--
The `Queue` sample calls `countOf` to test `.length + 0` on the result of an own helper (`remaining`).
-/
def countOf (waiters : List Waiter) (identifier : Nat) : Nat :=
  (remaining waiters identifier).length + 0

end Tests.Transpiler.Queue

-- Derive `QueueCore` automatically with `swift_validation`.
derive_swift Tests.Transpiler.Queue as "QueueCore"
  [Waiter, firstOrNone, dropHead, keepAll, remaining, labelled, total, enqueue, push, hasElements, pick, countOf]

namespace Tests.Transpiler.Signal

/--
The `Signal` sample defines a zero-parameter enum referenced as a foreign type by `Relay`.
-/
inductive Level where
  /-- Low signal level. -/
  | low
  /-- High signal level. -/
  | high

/--
The `Signal` sample defines a two-parameter enum referenced as a foreign type by `Relay`.
-/
inductive Step (Output Failure : Type) where
  /-- Emits `output`. -/
  | emit (output : Output)
  /-- Signals completion. -/
  | finish
  /-- Signals `failure`. -/
  | fail (failure : Failure)

/--
The `Signal` sample calls `invert` to flip `.low` and `.high`.
-/
def invert (level : Level) : Level :=
  match level with
  | .low => .high
  | .high => .low

/--
The `Signal` sample calls `emitBoth` to test a two-parameter function calling a zero-parameter own helper (`invert`).
-/
def emitBoth {Output Failure : Type} (output : Output) (level : Level) : Step Output Failure × Level :=
  (.emit output, invert level)

end Tests.Transpiler.Signal

-- Derive `SignalCore` so `Relay` can reference its types and `emitBoth` as foreign declarations.
derive_swift Tests.Transpiler.Signal as "SignalCore" [Level, Step, invert, emitBoth]

namespace Tests.Transpiler.Relay

/--
The `Relay` sample holds a foreign `Signal.Level` alongside an optional `Element`.
-/
structure State (Element : Type) where
  /-- Current signal level from `SignalCore`. -/
  level : Tests.Transpiler.Signal.Level
  /-- Most recent forwarded element. -/
  last : Option Element

/--
The `Relay` sample calls `forward` to test calling foreign `Signal.emitBoth` and matching on the returned pair.
-/
def forward {Element : Type} (state : State Element) (element : Element) :
    Tests.Transpiler.Signal.Step Element Bool × State Element :=
  match Tests.Transpiler.Signal.emitBoth element state.level with
  | (step, level) => (step, { level := level, last := some element })

end Tests.Transpiler.Relay

-- Derive `RelayCore` against the foreign `SignalCore` component.
derive_swift Tests.Transpiler.Relay as "RelayCore" [State, forward]

namespace Tests.Transpiler.Manual

/--
The `Manual` sample defines `choose` to test `derive_swift ... manual [...]` followed by a hand-written proof and `certify_swift`.
-/
def choose (flag : Bool) (count : Nat) : Nat :=
  if flag then count + 1 else count

end Tests.Transpiler.Manual

-- Derive `ManualCore` without automatic validation so we can supply the manual theorem below.
derive_swift Tests.Transpiler.Manual as "ManualCore" [choose] manual [choose]

/--
We prove `Manual.choose.swift_validation` manually by case analysis on `flag` before calling `certify_swift`.
-/
theorem Tests.Transpiler.Manual.choose.swift_validation :
    Tests.Transpiler.Manual.choose.swiftValidation Tests.Transpiler.Manual.choose.swiftDeclaration := by
  intro flag count
  cases flag <;> rfl

-- Certify `ManualCore` now that `choose.swift_validation` exists.
certify_swift Tests.Transpiler.Manual

namespace Tests.Transpiler.Nested

/--
The `Nested` sample defines a zero-field structure to test empty-record `Encode` generation.
-/
structure Marker where
  deriving DecidableEq, Repr

/--
The `Nested` sample defines an enum with an unused type parameter to test `Sendable` requirement filtering.
-/
inductive Tag (Unused : Type) where
  /-- Single tag case with no payload. -/
  | plain
  deriving DecidableEq, Repr

/--
The `Nested` sample calls `classify` to test nested `Option (Except Empty (Option Nat))` patterns and triple-like nested pairs.
-/
def classify {Unused : Type} (marker : Marker) (value : Option (Except Empty (Option Nat))) (tag : Tag Unused) :
    Marker × Nat × Tag Unused :=
  match value with
  | some (.ok (some count)) => (marker, count, tag)
  | some (.ok none) => (marker, 1, .plain)
  | _ => (marker, 0, tag)

end Tests.Transpiler.Nested

-- Derive `NestedCore` automatically with `swift_validation`.
derive_swift Tests.Transpiler.Nested as "NestedCore" [Marker, Tag, classify]
