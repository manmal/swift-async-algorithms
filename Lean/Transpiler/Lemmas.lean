import Coverage
import Swift.Interpreter

open Swift

namespace Transpiler

instrumented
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
