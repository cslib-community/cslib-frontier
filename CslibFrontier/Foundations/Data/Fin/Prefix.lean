/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Fintype/Fin.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

/-!
# Prefix step lemmas for `Fin n`

One-step splitting lemmas for quantifiers, filtered cardinalities and sums over
`{v : Fin n | v.val < k + 1}` in terms of `{v : Fin n | v.val < k}` and `⟨k, hk⟩`.

## Main results

* `Fin.forall_val_lt_succ`: splits a universal quantifier over `v.val < k + 1`.
* `Fin.exists_val_lt_succ`: splits an existential quantifier over `v.val < k + 1`.
* `Fin.card_filter_val_lt_succ`: increments `(S.filter fun v => v.val < k).card` by one index.
* `Fin.sum_filter_val_lt_succ`: extends a filtered prefix sum by one index.
* `Fin.sum_pad_zero`: padding a sum over `Fin m` into `Fin r` (`m ≤ r`) with zeros leaves the sum
  unchanged.
-/

public section

namespace Fin

private theorem val_lt_succ_iff {n k : ℕ} (hk : k < n) (v : Fin n) :
    v.val < k + 1 ↔ v.val < k ∨ v = ⟨k, hk⟩ := by
  rw [Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]

/-- Splitting a universal quantifier over `v : Fin n` with `v.val < k + 1`. -/
theorem forall_val_lt_succ {n k : ℕ} (hk : k < n) {P : Fin n → Prop} :
    (∀ v : Fin n, v.val < k + 1 → P v) ↔ (∀ v : Fin n, v.val < k → P v) ∧ P ⟨k, hk⟩ := by
  simp only [val_lt_succ_iff hk, or_imp, forall_and, forall_eq]

/-- Splitting an existential quantifier over `v : Fin n` with `v.val < k + 1`. -/
theorem exists_val_lt_succ {n k : ℕ} (hk : k < n) {P : Fin n → Prop} :
    (∃ v : Fin n, v.val < k + 1 ∧ P v) ↔ (∃ v : Fin n, v.val < k ∧ P v) ∨ P ⟨k, hk⟩ := by
  simp only [val_lt_succ_iff hk, or_and_right, exists_or, exists_eq_left]

open Finset in
/-- Extending a filtered prefix sum by one index adds its weight if it satisfies `P`. -/
theorem sum_filter_val_lt_succ {n k : ℕ} {M : Type*} [AddCommMonoid M] (hk : k < n)
    (P : Fin n → Prop) [DecidablePred P] (weight : Fin n → M) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k + 1 ∧ P i), weight i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k ∧ P i), weight i) +
        if P ⟨k, hk⟩ then weight ⟨k, hk⟩ else 0 := by
  let last : Fin n := ⟨k, hk⟩
  have hsplit : (univ.filter fun i : Fin n => i.val < k + 1) =
      insert last (univ.filter fun i : Fin n => i.val < k) := by
    ext i
    simp [val_lt_succ_iff hk, last, or_comm]
  have hfresh : last ∉ (univ.filter fun i : Fin n => i.val < k).filter P := by
    simp [last]
  rw [← filter_filter, hsplit, filter_insert, ← filter_filter]
  by_cases h : P last
  · rw [ite_eq_left h, ite_eq_left h, sum_insert hfresh, add_comm]
  · rw [ite_eq_right h, ite_eq_right h, add_zero]

/-- Incrementing the prefix-cardinality of a `Finset (Fin n)` by one index. -/
theorem card_filter_val_lt_succ {n k : ℕ} (hk : k < n) (S : Finset (Fin n)) :
    (S.filter fun v => v.val < k + 1).card =
      (S.filter fun v => v.val < k).card + if ⟨k, hk⟩ ∈ S then 1 else 0 := by
  have hfilter (j : ℕ) : (Finset.univ.filter fun v : Fin n => v.val < j ∧ v ∈ S) =
      S.filter fun v => v.val < j := by
    ext v
    simp [and_comm]
  simpa only [hfilter, ← Finset.card_eq_sum_ones] using
    sum_filter_val_lt_succ hk (· ∈ S) (fun _ => (1 : ℕ))

/-- Padding a sum over `Fin m` into `Fin r` (`m ≤ r`) with zeros leaves the sum unchanged. -/
theorem sum_pad_zero {M : Type*} [AddCommMonoid M] {m r : ℕ} (hmr : m ≤ r) (f : Fin m → M) :
    (∑ k : Fin r, if hk : (k : ℕ) < m then f ⟨k.val, hk⟩ else 0) = ∑ k : Fin m, f k := by
  symm
  refine Finset.sum_of_injOn (Fin.castLE hmr) (fun _ _ _ _ h => Fin.castLE_injective hmr h)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_ ?_
  · intro k _ hk
    have hge : ¬ (k : ℕ) < m := fun hlt =>
      hk ⟨⟨k.val, hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
    simp only [hge, ↓reduceDIte]
  · intro k _
    simp only [Fin.val_castLE, k.isLt, ↓reduceDIte, Fin.eta]

end Fin
