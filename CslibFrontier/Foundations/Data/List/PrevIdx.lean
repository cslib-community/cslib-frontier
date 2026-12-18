/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.List.FindLastMatchIdx

/-!
# Last matching index before a cutoff

A query considers only positions strictly before the cutoff. It returns no index on a miss.
A lower-bound characterization lets a caller combine answers for concatenated lists and
disjunctions without comparing the witnesses by hand.

## Main results

* `listPrevIdx_eq_some_iff` characterizes a hit by maximality.
* `listPrevIdx_append` reduces a concatenation to its two blocks.
* `listPrevIdx_any_mem` combines searches for individual keys.
-/

@[expose] public section

namespace Cslib

variable {α β : Type*}

/-- The largest index `j < min k l.length` where `P (l[j]) = true`. -/
def listPrevIdx (l : List α) (P : α → Bool) (k : ℕ) : Option ℕ :=
  List.findLastMatchIdx? P (l.take k)

/-- An optional maximum is determined by which lower bounds it reaches. -/
theorem eq_of_exists_mem_ge_iff {x y : Option ℕ}
    (h : ∀ a, (∃ i ∈ x, a ≤ i) ↔ ∃ i ∈ y, a ≤ i) : x = y := by
  cases x <;> cases y
  · rfl
  · simpa using h 0
  · simpa using h 0
  · rename_i i j
    apply congrArg some
    exact le_antisymm (by simpa using (h i).mp ⟨i, rfl, le_rfl⟩)
      (by simpa using (h j).mpr ⟨j, rfl, le_rfl⟩)

/-- A lower bound on the last hit is witnessed by any matching slot above that
bound. This avoids choosing a last hit separately in every block of a circuit. -/
theorem exists_mem_listPrevIdx_iff {l : List α} {P : α → Bool} {k a : ℕ} :
    (∃ i ∈ listPrevIdx l P k, a ≤ i) ↔
      ∃ j, a ≤ j ∧ j < min k l.length ∧ ∃ w, l[j]? = some w ∧ P w = true := by
  unfold listPrevIdx
  constructor
  · rintro ⟨i, hi, hai⟩
    obtain ⟨hlt, hP, _⟩ := List.findLastMatchIdx?_eq_some_iff.mp hi
    have hj : i < min k l.length := by simpa using hlt
    refine ⟨i, hai, hj, _, List.getElem?_eq_getElem (hj.trans_le (min_le_right _ _)), ?_⟩
    simpa using hP
  · rintro ⟨j, haj, hj, w, hw, hP⟩
    have hj' : j < (l.take k).length := by simpa using hj
    have hm : P (l.take k)[j] = true := by
      rw [List.getElem?_eq_getElem (hj.trans_le (min_le_right _ _))] at hw
      cases Option.some.inj hw
      simpa using hP
    cases he : List.findLastMatchIdx? P (l.take k) with
    | none =>
      have := List.findLastMatchIdx?_eq_none_iff.mp he _ (List.getElem_mem hj')
      exact absurd (hm.symm.trans this) (by decide)
    | some i =>
      refine ⟨i, rfl, haj.trans (le_of_not_gt fun h => ?_)⟩
      obtain ⟨_, _, hl⟩ := List.findLastMatchIdx?_eq_some_iff.mp he
      exact absurd (hm.symm.trans (hl j hj' h)) (by decide)

theorem listPrevIdx_eq_none_iff {l : List α} {P : α → Bool} {k : ℕ} :
    listPrevIdx l P k = none ↔
      ∀ j < min k l.length, ∀ w, l[j]? = some w → P w = false := by
  have h := not_congr (exists_mem_listPrevIdx_iff (l := l) (P := P) (k := k) (a := 0))
  cases he : listPrevIdx l P k <;> simpa [he] using h

theorem listPrevIdx_eq_some_iff {l : List α} {P : α → Bool} {k j : ℕ} :
    listPrevIdx l P k = some j ↔
      j < min k l.length ∧ (∃ w, l[j]? = some w ∧ P w = true) ∧
        ∀ j', j < j' → j' < min k l.length → ∀ w, l[j']? = some w → P w = false := by
  constructor
  · intro heq
    have bound (i) (hi : i < min k l.length) (w) (hw : l[i]? = some w)
        (hP : P w = true) : i ≤ j := by
      have h := (exists_mem_listPrevIdx_iff (P := P)).mpr ⟨i, le_rfl, hi, w, hw, hP⟩
      simpa [heq] using h
    obtain ⟨i, hji, hi, w, hw, hP⟩ := exists_mem_listPrevIdx_iff.mp ⟨j, heq, le_rfl⟩
    obtain rfl := le_antisymm hji (bound i hi w hw hP)
    exact ⟨hi, ⟨w, hw, hP⟩, fun i hij hi w hw =>
      Bool.eq_false_iff.mpr fun hP => hij.not_ge (bound i hi w hw hP)⟩
  · rintro ⟨hj, hw, hmax⟩
    apply eq_of_exists_mem_ge_iff
    intro a
    rw [exists_mem_listPrevIdx_iff]
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨i, hai, hi, w, hwi, hP⟩
      exact hai.trans (le_of_not_gt fun h => by simpa [hP] using hmax i h hi w hwi)
    · exact fun h => ⟨j, h, hj, hw⟩

theorem listPrevIdx_congr {l : List α} {P Q : α → Bool} {k : ℕ}
    (h : ∀ x ∈ l, P x = Q x) : listPrevIdx l P k = listPrevIdx l Q k := by
  apply eq_of_exists_mem_ge_iff
  intro a
  simp only [exists_mem_listPrevIdx_iff]
  exact exists_congr fun i => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun w => and_congr_right fun hw => by rw [h w (List.mem_of_getElem? hw)]

theorem listPrevIdx_map (f : α → β) (l : List α) (P : β → Bool) (k : ℕ) :
    listPrevIdx (l.map f) P k = listPrevIdx l (fun x => P (f x)) k := by
  apply eq_of_exists_mem_ge_iff
  intro a
  rw [exists_mem_listPrevIdx_iff, exists_mem_listPrevIdx_iff]
  simp [List.getElem?_map]

theorem listPrevIdx_eq_none_of_all_false {l : List α} {P : α → Bool} {k : ℕ}
    (h : ∀ x ∈ l, P x = false) : listPrevIdx l P k = none :=
  listPrevIdx_eq_none_iff.2 fun _ _ w hw => h w (List.mem_of_getElem? hw)

theorem listPrevIdx_min (l : List α) (P : α → Bool) (k : ℕ) :
    listPrevIdx l P (min l.length k) = listPrevIdx l P k := by
  rw [listPrevIdx, listPrevIdx, min_comm, ← List.take_take, List.take_length]

theorem listPrevIdx_of_le {l : List α} {P : α → Bool} {k : ℕ} (h : l.length ≤ k) :
    listPrevIdx l P k = listPrevIdx l P l.length := by
  simp [listPrevIdx, List.take_of_length_le h]

/-- A hit in an append comes from either side. Right-hand indices are local,
so both the lower bound and the cutoff move by the length of the left list. -/
theorem exists_mem_listPrevIdx_append_iff {l r : List α} {P : α → Bool} {k a : ℕ} :
    (∃ i ∈ listPrevIdx (l ++ r) P k, a ≤ i) ↔
      (∃ i ∈ listPrevIdx l P k, a ≤ i) ∨
      ∃ i ∈ listPrevIdx r P (k - l.length), a - l.length ≤ i := by
  simp only [exists_mem_listPrevIdx_iff, List.length_append]
  constructor
  · rintro ⟨i, hai, hi, w, hw, hP⟩
    by_cases h : i < l.length
    · rw [List.getElem?_append_left h] at hw
      exact Or.inl ⟨i, hai, by omega, w, hw, hP⟩
    · rw [List.getElem?_append_right (by omega)] at hw
      exact Or.inr ⟨i - l.length, by omega, by omega, w, hw, hP⟩
  · rintro (⟨i, hai, hi, w, hw, hP⟩ | ⟨i, hai, hi, w, hw, hP⟩)
    · exact ⟨i, hai, by omega, w, (List.getElem?_append_left (by omega)).trans hw, hP⟩
    · refine ⟨l.length + i, by omega, by omega, w, ?_, hP⟩
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hw]

theorem listPrevIdx_append (l₁ l₂ : List α) (P : α → Bool) (k : ℕ) :
    listPrevIdx (l₁ ++ l₂) P k =
      if k ≤ l₁.length then listPrevIdx l₁ P k
      else match listPrevIdx l₂ P (k - l₁.length) with
        | some j => some (l₁.length + j)
        | none => listPrevIdx l₁ P l₁.length := by
  apply eq_of_exists_mem_ge_iff
  intro a
  rw [exists_mem_listPrevIdx_append_iff]
  by_cases hk : k ≤ l₁.length
  · simp [hk, Nat.sub_eq_zero_of_le hk, listPrevIdx]
  · rw [ite_eq_right hk, listPrevIdx_of_le (le_of_not_ge hk)]
    cases he : listPrevIdx l₂ P (k - l₁.length) with
    | none => simp
    | some j =>
      have h : (∃ i ∈ listPrevIdx l₁ P l₁.length, a ≤ i) → a ≤ l₁.length + j := by
        rw [exists_mem_listPrevIdx_iff]
        rintro ⟨i, hai, hi, _⟩
        omega
      simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Nat.sub_le_iff_le_add']
      exact or_iff_right_of_imp h

theorem listPrevIdx_zero (l : List α) (P : α → Bool) : listPrevIdx l P 0 = none := by
  simp [listPrevIdx]

theorem exists_mem_max_iff {x y : Option ℕ} {a : ℕ} :
    (∃ i ∈ max x y, a ≤ i) ↔ (∃ i ∈ x, a ≤ i) ∨ ∃ i ∈ y, a ≤ i := by
  cases x <;> cases y <;> simp [le_max_iff]

theorem listPrevIdx_or (l : List α) (P Q : α → Bool) (k : ℕ) :
    listPrevIdx l (fun x => P x || Q x) k = max (listPrevIdx l P k) (listPrevIdx l Q k) := by
  apply eq_of_exists_mem_ge_iff
  intro a
  simp only [exists_mem_max_iff, exists_mem_listPrevIdx_iff, Bool.or_eq_true,
    and_or_left, exists_or]

/-- Maximum over a list of optional indices. -/
def maxOptList : List (Option ℕ) → Option ℕ
  | [] => none
  | x :: xs => max x (maxOptList xs)

theorem exists_mem_maxOptList_map_iff {xs : List α} {f : α → Option ℕ} {a : ℕ} :
    (∃ i ∈ maxOptList (xs.map f), a ≤ i) ↔ ∃ t ∈ xs, ∃ i ∈ f t, a ≤ i := by
  induction xs with
  | nil => simp [maxOptList]
  | cons x xs ih =>
    rw [List.map_cons, maxOptList, exists_mem_max_iff, ih]
    simp

theorem listPrevIdx_any_mem [DecidableEq α] (l : List α) (os : List α) (k : ℕ) :
    listPrevIdx l (fun x => decide (x ∈ os)) k =
      maxOptList (os.map fun o => listPrevIdx l (· == o) k) := by
  induction os with
  | nil =>
    simpa [maxOptList] using listPrevIdx_eq_none_of_all_false (l := l) (k := k) fun _ _ => rfl
  | cons o os ih =>
    simp only [List.map_cons, maxOptList, ← ih]
    rw [← listPrevIdx_or]
    refine listPrevIdx_congr fun x _ => ?_
    by_cases h1 : x = o <;> by_cases h2 : x ∈ os <;> simp [h1, h2]

end Cslib
