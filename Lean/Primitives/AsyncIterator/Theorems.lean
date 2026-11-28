import Primitives.AsyncIterator.Model

/-!
# Base Async Iterator Theorems

In this file, we prove algebraic laws for `AsyncIterator`, `results`, and `stateAfter`.
Operator theorem files use these laws to connect scripted upstream iterators to multi-step driver traces.

Main laws:
- When you step an `AsyncIterator` `count` times, the system advances `script` by `count` and reads `List.range count`.
- When you construct an iterator with `ofList`, the iterator yields every element, then `ending`, and then `.finished`.
- When you split a trace of `first + second` steps, the system produces the concatenation of the two sub-traces.
-/

namespace Primitives

variable {State Element Failure : Type}

/--
You use `elementValue?` to extract the payload from `.element value` and return `none` for `.finished` or `.failure`.
-/
def IterationStep.elementValue? : IterationStep Element Failure → Option Element
  | .element value => some value
  | _ => none

/--
When you wrap a list of values with `.element` and filter with `elementValue?`, you recover the original list.
-/
theorem IterationStep.filterMap_elementValue?_map_element (values : List Element) :
    (values.map (IterationStep.element (Failure := Failure))).filterMap IterationStep.elementValue? =
      values := by
  induction values with
  | nil => rfl
  | cons value values induction => simp [IterationStep.elementValue?, induction]

namespace AsyncIterator

/--
You use `Delivers` to state that an iterator yields `elements` in order and then `ending` on the next call.
-/
def Delivers (iterator : AsyncIterator Element Failure) (elements : List Element)
    (ending : IterationStep Element Failure) : Prop :=
  results next (elements.length + 1) iterator = elements.map .element ++ [ending]

/--
We use this simp lemma to replace the output of `iterator.next` with `iterator.script 0`.
-/
@[simp]
theorem next_fst (iterator : AsyncIterator Element Failure) : iterator.next.1 = iterator.script 0 :=
  rfl

/--
We use this simp lemma to replace the shifted script after `iterator.next` with `iterator.script (index + 1)`.
-/
@[simp]
theorem next_snd_script (iterator : AsyncIterator Element Failure) (index : Nat) :
    iterator.next.2.script index = iterator.script (index + 1) :=
  rfl

/--
We use this helper to split an iterator script into its head at `0` and its shifted tail at `index + 1`.
-/
theorem eq_split_at_head (iterator : AsyncIterator Element Failure) :
    iterator = ⟨fun index => match index with
      | 0 => iterator.script 0
      | index + 1 => iterator.script (index + 1)⟩ := by
  cases iterator
  congr
  funext index
  cases index <;> rfl

/--
When you step an iterator `count` times, the system shifts every script index forward by `count`.
-/
theorem stateAfter_script (count index : Nat) (iterator : AsyncIterator Element Failure) :
    (stateAfter next count iterator).script index = iterator.script (count + index) := by
  induction count generalizing iterator index with
  | zero => simp [stateAfter]
  | succ count induction =>
    simp only [stateAfter, induction, next_snd_script]
    congr 1
    omega

/--
When you collect `count` results from an iterator, you get `iterator.script` mapped over `0, ..., count - 1`.
-/
theorem results_eq_map_range (count : Nat) (iterator : AsyncIterator Element Failure) :
    results next count iterator = (List.range count).map iterator.script := by
  induction count generalizing iterator with
  | zero => rfl
  | succ count induction =>
    simp only [results, induction, next_fst, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    rfl

/--
When an index is less than `elements.length`, the `ofList` iterator yields `.element elements[index]` at that index.
-/
theorem ofList_script_of_lt (elements : List Element) (ending : IterationStep Element Failure)
    (index : Nat) (bounded : index < elements.length) :
    (ofList elements ending).script index = .element elements[index] := by
  simp [ofList, List.getElem?_eq_getElem bounded]

/--
At index `elements.length`, the `ofList` iterator yields `ending`.
-/
theorem ofList_script_length (elements : List Element) (ending : IterationStep Element Failure) :
    (ofList elements ending).script elements.length = ending := by
  simp [ofList]

/--
When an index is greater than `elements.length`, the `ofList` iterator yields `.finished`.
-/
theorem ofList_script_of_length_lt (elements : List Element) (ending : IterationStep Element Failure)
    (index : Nat) (beyond : elements.length < index) :
    (ofList elements ending).script index = .finished := by
  simp [ofList, List.getElem?_eq_none (Nat.le_of_lt beyond), Nat.ne_of_gt beyond]

/--
When you call `next` on a nonempty `ofList` iterator, the system yields the head element and advances to the tail.
-/
theorem ofList_cons_next (element : Element) (elements : List Element)
    (ending : IterationStep Element Failure) :
    (ofList (element :: elements) ending).next = (.element element, ofList elements ending) := by
  simp only [next, ofList, List.getElem?_cons_zero, List.getElem?_cons_succ, List.length_cons,
    Nat.add_right_cancel_iff]

/--
When you call `next` on an empty `ofList` iterator, the system yields `ending` and switches to `.finished` forever.
-/
theorem ofList_nil_next (ending : IterationStep Element Failure) :
    (ofList [] ending).next = (ending, ofList [] .finished) := by
  simp only [next, ofList, List.getElem?_nil, List.length_nil]
  congr
  funext index
  simp

/--
When you read `elements.length + 1 + extra` steps from `ofList`, the system yields `elements`, `ending`, and `extra` `.finished` steps.
-/
theorem results_ofList (elements : List Element) (ending : IterationStep Element Failure)
    (extra : Nat) :
    results next (elements.length + 1 + extra) (ofList elements ending) =
      elements.map .element ++ [ending] ++ List.replicate extra .finished := by
  induction elements with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Nat.add_comm, results, ofList_nil_next]
    simp only [List.map_nil, List.nil_append, List.cons_append, List.cons.injEq, true_and]
    induction extra with
    | zero => rfl
    | succ extra induction =>
      rw [results, List.replicate_succ, ← induction]
      simp [ofList_nil_next]
  | cons element elements induction =>
    rw [List.length_cons, Nat.add_right_comm elements.length 1 1, Nat.add_right_comm _ 1 extra,
      results, ofList_cons_next]
    simp only [induction, List.map_cons, List.cons_append]

/--
When you build an iterator with `ofList elements ending`, the iterator satisfies `Delivers` for `elements` and `ending`.
-/
theorem delivers_ofList (elements : List Element) (ending : IterationStep Element Failure) :
    Delivers (ofList elements ending) elements ending := by
  simpa [Delivers] using results_ofList elements ending 0

/--
An iterator satisfies `Delivers` for an empty list if and only if the iterator produces `ending` at index `0`.
-/
theorem delivers_nil_iff (iterator : AsyncIterator Element Failure)
    (ending : IterationStep Element Failure) :
    Delivers iterator [] ending ↔ iterator.script 0 = ending := by
  simp [Delivers, results]

/--
We use this equivalence to unpack `Delivers` on `element :: elements` into the head element and a tail `Delivers` proof.
-/
theorem delivers_cons_iff (iterator : AsyncIterator Element Failure) (element : Element)
    (elements : List Element) (ending : IterationStep Element Failure) :
    Delivers iterator (element :: elements) ending ↔
      iterator.script 0 = .element element ∧ Delivers iterator.next.2 elements ending := by
  simp [Delivers, results]

end AsyncIterator

section Iteration

variable {Result : Type}

/--
When you collect `count` outputs with `results`, the system returns a list of length `count`.
-/
theorem results_length (next : State → Result × State) (count : Nat)
    (state : State) : (results next count state).length = count := by
  induction count generalizing state with
  | zero => rfl
  | succ count induction => simp [results, induction]

/--
When you step a state `first + second` times, you reach the same state as `first` steps followed by `second` steps.
-/
theorem stateAfter_add (next : State → Result × State) (first second : Nat)
    (state : State) :
    stateAfter next (first + second) state = stateAfter next second (stateAfter next first state) := by
  induction first generalizing state with
  | zero => simp [stateAfter]
  | succ first induction =>
    rw [Nat.add_right_comm, stateAfter, stateAfter, induction]

/--
When you collect `first + second` outputs, you get the first `first` outputs followed by `second` outputs from the intermediate state.
-/
theorem results_add (next : State → Result × State) (first second : Nat)
    (state : State) :
    results next (first + second) state =
      results next first state ++ results next second (stateAfter next first state) := by
  induction first generalizing state with
  | zero => simp [results, stateAfter]
  | succ first induction =>
    rw [Nat.add_right_comm, results, results, stateAfter, induction, List.cons_append]

/--
We use this lemma to peel the last output off a trace of `count + 1` steps.
-/
theorem results_succ_last (next : State → Result × State) (count : Nat)
    (state : State) :
    results next (count + 1) state =
      results next count state ++ [(next (stateAfter next count state)).1] := by
  rw [results_add]
  rfl

end Iteration

end Primitives
