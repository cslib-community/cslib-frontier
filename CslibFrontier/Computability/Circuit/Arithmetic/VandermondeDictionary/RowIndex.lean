/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import Mathlib.Data.List.GetD

/-!
# Ranking bit strings subject to an integer budget

The packed row alphabet in the proof of [OpenAI2026HamiltonianPermanent, Theorem 11.2]
is a family of bit strings under a sum-of-costs constraint. Its suffix counts give
indices and recover the corresponding masks without enumerating the admissible strings.
This step establishes the finite recurrence, the count bit bound, and the correctness
of ranking and decoding. `RowIndexPolyTime` proves machine bounds for counting and decoding.
The order theorem, ranking-time bound, and retained-index application remain part of #8623.

## Main definitions

* `Cslib.PartyTensor.RowIndex.cost`, `Cslib.PartyTensor.RowIndex.update` and
  `Cslib.PartyTensor.RowIndex.table`: mask cost and the bounded suffix-count computation.
* `Cslib.PartyTensor.RowIndex.count`, `Cslib.PartyTensor.RowIndex.rank` and
  `Cslib.PartyTensor.RowIndex.unrank`: counting, ranking and decoding.

## Main results

* `Cslib.PartyTensor.RowIndex.rank_spec` and `Cslib.PartyTensor.RowIndex.unrank_spec`:
  inverse properties for admissible masks and indices below the count.
* `Cslib.PartyTensor.RowIndex.count_le_two_pow_length`: a bit bound on the suffix count.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 11][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.PartyTensor.RowIndex

/-- The total cost of the selected bits in a mask. -/
@[expose] def cost : List ℕ → List Bool → ℕ
  | c :: cs, x :: xs => (if x then c else 0) + cost cs xs
  | _, _ => 0

/-- One step of the budget dynamic program, adding the two possible first bits.
The machine-cost certificate uses this transition as the step of its bounded fold. -/
@[expose] def update (A c : ℕ) (previous : List ℕ) : List ℕ :=
  (List.range (A + 1)).map fun a =>
    previous.getD a 0 + (if c ≤ a then previous.getD (a - c) 0 else 0)

/-- Counts at each budget through `A`, computed by one update per item. -/
@[expose] def table (A : ℕ) (cs : List ℕ) : List ℕ :=
  cs.foldr (update A) (List.replicate (A + 1) 1)

/-- There is one count for each budget from zero through the requested capacity. -/
@[simp] theorem length_table (A : ℕ) (cs : List ℕ) : (table A cs).length = A + 1 := by
  cases cs <;> simp [table, update]

/-- The number of admissible masks, read from the final table. -/
@[expose] def count (cs : List ℕ) (A : ℕ) : ℕ := (table A cs).getD A 0

private def suffixCount : List ℕ → ℕ → ℕ
  | [], _ => 1
  | c :: cs, a => suffixCount cs a + if c ≤ a then suffixCount cs (a - c) else 0

private theorem table_getD (cs : List ℕ) {a A : ℕ} (ha : a ≤ A) :
    (table A cs).getD a 0 = suffixCount cs a := by
  induction cs generalizing a with
  | nil => exact List.getD_replicate 1 (by omega)
  | cons c cs ih =>
    change (update A c (table A cs)).getD a 0 = _
    rw [List.getD_eq_getElem _ _ (by simp [update]; omega)]
    simp only [update, List.getElem_map, List.getElem_range, suffixCount]
    rw [ih ha]
    rw [ih (by omega : a - c ≤ A)]

/-- The empty cost list admits exactly the empty mask, at every budget. -/
@[simp] theorem count_nil (A : ℕ) : count [] A = 1 := table_getD [] le_rfl

/-- Split the count into masks beginning with `false` and affordable masks beginning with `true`. -/
theorem count_cons (c : ℕ) (cs : List ℕ) (a : ℕ) :
    count (c :: cs) a = count cs a + if c ≤ a then count cs (a - c) else 0 := by
  simp only [count, table_getD _ le_rfl, suffixCount]

/-- Every table count, including intermediate suffix counts, fits in at most `n+1` bits. -/
theorem count_le_two_pow_length (cs : List ℕ) (a : ℕ) : count cs a ≤ 2 ^ cs.length := by
  induction cs generalizing a with
  | nil => simp
  | cons c cs ih =>
    rw [count_cons, List.length_cons, Nat.pow_succ]
    split <;> have := ih a <;> have := ih (a - c) <;> omega

/-- The bit bound holds at each budget in the table, with zero as the out-of-range default. -/
theorem table_entry_le (cs : List ℕ) (A i : ℕ) : (table A cs).getD i 0 ≤ 2 ^ cs.length := by
  by_cases h : i ≤ A
  · rw [table_getD _ h, ← table_getD _ (le_rfl : i ≤ i)]
    exact count_le_two_pow_length cs i
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    exact Nat.zero_le _

/-- The raw rank, using the suffix count to skip the block of unselected prefixes.
The guarantees of `rank_spec` require the mask to have the same length as the cost list
and total cost at most the budget. The function also returns a number for other masks. -/
@[expose] def rank : List ℕ → ℕ → List Bool → ℕ
  | c :: cs, a, x :: xs =>
    if x then count cs a + rank cs (a - c) xs else rank cs a xs
  | _, _, _ => 0

/-- The raw decoder compares the index with the number of completions of the zero prefix.
It returns a mask for every index. The guarantees of `unrank_spec` require the index
to be below the count at the given budget. -/
@[expose] def unrank : List ℕ → ℕ → ℕ → List Bool
  | [], _, _ => []
  | c :: cs, a, k =>
    let z := count cs a
    if k < z then false :: unrank cs a k else true :: unrank cs (a - c) (k - z)

/-- A valid mask has a bounded rank and is recovered by unranking it. -/
theorem rank_spec {cs : List ℕ} {xs : List Bool} {a : ℕ}
    (hlen : xs.length = cs.length) (hc : cost cs xs ≤ a) :
    rank cs a xs < count cs a ∧ unrank cs a (rank cs a xs) = xs := by
  induction cs generalizing xs a with
  | nil =>
    have := List.eq_nil_of_length_eq_zero hlen
    subst xs
    simp [rank, unrank]
  | cons c cs ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases x
      · simp only [cost, Bool.false_eq_true, ite_false, Nat.zero_add] at hc
        obtain ⟨hr, hu⟩ := ih hlen hc
        simp [rank, unrank, hr, hu, count_cons, Nat.lt_of_lt_of_le hr (Nat.le_add_right ..)]
      · simp only [cost, ite_true] at hc
        have hca : c ≤ a := by omega
        obtain ⟨hr, hu⟩ := ih hlen (by omega : cost cs xs ≤ a - c)
        simp [rank, unrank, count_cons, hca, hr, hu]

/-- Every number below the suffix count decodes to an admissible mask of that rank. -/
theorem unrank_spec {cs : List ℕ} {a k : ℕ} (hk : k < count cs a) :
    (unrank cs a k).length = cs.length ∧ cost cs (unrank cs a k) ≤ a ∧
      rank cs a (unrank cs a k) = k := by
  induction cs generalizing a k with
  | nil =>
    have : k = 0 := by simpa using hk
    subst k
    simp [unrank, rank, cost]
  | cons c cs ih =>
    rw [count_cons] at hk
    by_cases h : k < count cs a
    · obtain ⟨hl, hc, hr⟩ := ih h
      simp [unrank, h, cost, rank, hl, hc, hr]
    · have hca : c ≤ a := by_contra fun hn =>
        h (by simpa only [ite_eq_right hn, Nat.add_zero] using hk)
      have hk' : k - count cs a < count cs (a - c) := by rw [ite_eq_left hca] at hk; omega
      obtain ⟨hl, hc, hr⟩ := ih hk'
      simp [unrank, h, cost, rank, hl, hr]
      omega

end Cslib.PartyTensor.RowIndex
