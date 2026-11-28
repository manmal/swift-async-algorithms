import Coverage
import Swift.Interpreter

/-!
# Filter Validation Lemmas

In this file, we prove the bridge lemmas that connect Swift `Array.filter` under `Swift.Interpreter` to Lean `List.filter`.
The `swift_validation` tactic rewrites interpreter filter calls through `filterValues_map` and `filterMapped_boolean` so it can discharge filter expressions without induction in every component proof.

Main laws:
- `filterValues_map`: running `Swift.filterValues` over an encoded list equals running `filterMapped` directly over the Lean elements.
- `filterMapped_boolean`: when every encoded element test completes with `.boolean (predicate element)`, `filterMapped` equals `.completed ((elements.filter predicate).map encodeElement)`.
-/

open Swift

namespace Transpiler

instrumented
/--
The validation tactic uses `filterMapped` as an intermediate recursion over Lean `Element` values between `Swift.filterValues` and `List.filter`.
-/
def filterMapped {Element : Type} (test : Element → Outcome Value) (encodeElement : Element → Value) :
    List Element → Outcome (List Value)
  | [] => .completed []
  | element :: rest =>
    match test element with
    | .completed (.boolean selected) =>
      match filterMapped test encodeElement rest with
      | .completed kept => .completed (if selected then encodeElement element :: kept else kept)
      | .thrown error => .thrown error
      | .trapped message => .trapped message
      | .stuck reason => .stuck reason
    | .completed _ => .stuck "the filter closure did not give a Boolean value"
    | .thrown error => .thrown error
    | .trapped message => .trapped message
    | .stuck reason => .stuck reason

/--
We prove that running `Swift.filterValues test` on `elements.map encodeElement` produces the same `Outcome` as running `filterMapped` on `elements` directly.
-/
theorem filterValues_map {Element : Type} (test : Value → Outcome Value) (encodeElement : Element → Value)
    (elements : List Element) :
    filterValues test (elements.map encodeElement) =
      filterMapped (fun element => test (encodeElement element)) encodeElement elements := by
  induction elements with
  | nil => rfl
  | cons element rest induction =>
    simp only [List.map_cons, filterValues, filterMapped, induction]
    generalize test (encodeElement element) = outcome
    generalize filterMapped (fun element => test (encodeElement element)) encodeElement rest = kept
    cases outcome with
    | completed value => cases value <;> first | rfl | cases kept <;> rfl
    | _ => rfl

/--
We prove that when `test` always completes with `.boolean (predicate element)`, `filterMapped` completes with `(elements.filter predicate).map encodeElement`.
-/
theorem filterMapped_boolean {Element : Type} (predicate : Element → Bool) (encodeElement : Element → Value)
    (elements : List Element) :
    filterMapped (fun element => .completed (.boolean (predicate element))) encodeElement elements =
      .completed ((elements.filter predicate).map encodeElement) := by
  induction elements with
  | nil => rfl
  | cons element rest induction =>
    simp only [filterMapped, induction, List.filter_cons]
    cases predicate element <;> rfl

end Transpiler
