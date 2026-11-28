import Primitives.AsyncIterator.Model

namespace Primitives

variable {State Element Failure : Type}

def IterationStep.elementValue? : IterationStep Element Failure → Option Element
  | .element value => some value
  | _ => none

theorem IterationStep.filterMap_elementValue?_map_element (values : List Element) :
    (values.map (IterationStep.element (Failure := Failure))).filterMap IterationStep.elementValue? =
      values := by
  induction values with
  | nil => rfl
  | cons value values induction => simp [IterationStep.elementValue?, induction]

namespace AsyncIterator

def Delivers (iterator : AsyncIterator Element Failure) (elements : List Element)
    (ending : IterationStep Element Failure) : Prop :=
  results next (elements.length + 1) iterator = elements.map .element ++ [ending]

@[simp]
theorem next_fst (iterator : AsyncIterator Element Failure) : iterator.next.1 = iterator.script 0 :=
  rfl

@[simp]
theorem next_snd_script (iterator : AsyncIterator Element Failure) (index : Nat) :
    iterator.next.2.script index = iterator.script (index + 1) :=
  rfl

theorem eq_split_at_head (iterator : AsyncIterator Element Failure) :
    iterator = ⟨fun index => match index with
      | 0 => iterator.script 0
      | index + 1 => iterator.script (index + 1)⟩ := by
  cases iterator
  congr
  funext index
  cases index <;> rfl

theorem stateAfter_script (count index : Nat) (iterator : AsyncIterator Element Failure) :
    (stateAfter next count iterator).script index = iterator.script (count + index) := by
  induction count generalizing iterator index with
  | zero => simp [stateAfter]
  | succ count induction =>
    simp only [stateAfter, induction, next_snd_script]
    congr 1
    omega

theorem results_eq_map_range (count : Nat) (iterator : AsyncIterator Element Failure) :
    results next count iterator = (List.range count).map iterator.script := by
  induction count generalizing iterator with
  | zero => rfl
  | succ count induction =>
    simp only [results, induction, next_fst, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    rfl

theorem ofList_script_of_lt (elements : List Element) (ending : IterationStep Element Failure)
    (index : Nat) (bounded : index < elements.length) :
    (ofList elements ending).script index = .element elements[index] := by
  simp [ofList, List.getElem?_eq_getElem bounded]

theorem ofList_script_length (elements : List Element) (ending : IterationStep Element Failure) :
    (ofList elements ending).script elements.length = ending := by
  simp [ofList]

theorem ofList_script_of_length_lt (elements : List Element) (ending : IterationStep Element Failure)
    (index : Nat) (beyond : elements.length < index) :
    (ofList elements ending).script index = .finished := by
  simp [ofList, List.getElem?_eq_none (Nat.le_of_lt beyond), Nat.ne_of_gt beyond]

theorem ofList_cons_next (element : Element) (elements : List Element)
    (ending : IterationStep Element Failure) :
    (ofList (element :: elements) ending).next = (.element element, ofList elements ending) := by
  simp only [next, ofList, List.getElem?_cons_zero, List.getElem?_cons_succ, List.length_cons,
    Nat.add_right_cancel_iff]

theorem ofList_nil_next (ending : IterationStep Element Failure) :
    (ofList [] ending).next = (ending, ofList [] .finished) := by
  simp only [next, ofList, List.getElem?_nil, List.length_nil]
  congr
  funext index
  simp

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

theorem delivers_ofList (elements : List Element) (ending : IterationStep Element Failure) :
    Delivers (ofList elements ending) elements ending := by
  simpa [Delivers] using results_ofList elements ending 0

theorem delivers_nil_iff (iterator : AsyncIterator Element Failure)
    (ending : IterationStep Element Failure) :
    Delivers iterator [] ending ↔ iterator.script 0 = ending := by
  simp [Delivers, results]

theorem delivers_cons_iff (iterator : AsyncIterator Element Failure) (element : Element)
    (elements : List Element) (ending : IterationStep Element Failure) :
    Delivers iterator (element :: elements) ending ↔
      iterator.script 0 = .element element ∧ Delivers iterator.next.2 elements ending := by
  simp [Delivers, results]

end AsyncIterator

section Iteration

variable {Result : Type}

theorem results_length (next : State → Result × State) (count : Nat)
    (state : State) : (results next count state).length = count := by
  induction count generalizing state with
  | zero => rfl
  | succ count induction => simp [results, induction]

theorem stateAfter_add (next : State → Result × State) (first second : Nat)
    (state : State) :
    stateAfter next (first + second) state = stateAfter next second (stateAfter next first state) := by
  induction first generalizing state with
  | zero => simp [stateAfter]
  | succ first induction =>
    rw [Nat.add_right_comm, stateAfter, stateAfter, induction]

theorem results_add (next : State → Result × State) (first second : Nat)
    (state : State) :
    results next (first + second) state =
      results next first state ++ results next second (stateAfter next first state) := by
  induction first generalizing state with
  | zero => simp [results, stateAfter]
  | succ first induction =>
    rw [Nat.add_right_comm, results, results, stateAfter, induction, List.cons_append]

theorem results_succ_last (next : State → Result × State) (count : Nat)
    (state : State) :
    results next (count + 1) state =
      results next count state ++ [(next (stateAfter next count state)).1] := by
  rw [results_add]
  rfl

end Iteration

end Primitives
