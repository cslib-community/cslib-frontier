/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Monotonicity and Elementary Bounds on Integer Partition Counts

Elementary combinatorics leaf proving monotonicity of integer partition numbers
`Fintype.card (Nat.Partition a) ≤ Fintype.card (Nat.Partition b)` for `a ≤ b`, the distinct-parts
square-root bound `μ.parts.toFinset.card ≤ Nat.sqrt (2 * k)`, and the elementary upper bound
`Fintype.card (Nat.Partition k) ≤ (k + 1) ^ (2 * Nat.sqrt (2 * k))` without importing real
analysis or special functions.

## Main results

* `Cslib.card_partition_mono`: `Fintype.card (Nat.Partition a) ≤ Fintype.card (Nat.Partition b)`
  whenever `a ≤ b`.
* `Cslib.card_distinctParts_le_sqrt`: every integer partition of `k` has at most `Nat.sqrt (2 * k)`
  distinct parts.
* `Cslib.card_partition_le_pow_sqrt`: elementary subexponential bound
  `Fintype.card (Nat.Partition k) ≤ (k + 1) ^ (2 * Nat.sqrt (2 * k))`.
-/

public section

namespace Cslib

/-- Partition numbers are monotone: `p(a) ≤ p(b)` for `a ≤ b` (pad with `b - a` ones). -/
theorem card_partition_mono {a b : ℕ} (hab : a ≤ b) :
    Fintype.card (Nat.Partition a) ≤ Fintype.card (Nat.Partition b) := by
  let pad : Nat.Partition a → Nat.Partition b := fun p =>
    { parts := p.parts + Multiset.replicate (b - a) 1
      parts_pos := fun {x} hx => by
        rcases Multiset.mem_add.mp hx with h | h
        · exact p.parts_pos h
        · rw [Multiset.eq_of_mem_replicate h]; exact Nat.one_pos
      parts_sum := by simp [p.parts_sum, hab] }
  exact Fintype.card_le_of_injective pad fun p1 p2 h =>
    Nat.Partition.ext (add_right_cancel (congrArg Nat.Partition.parts h))

/-- Every integer partition of `k` has at most `Nat.sqrt (2 * k)` distinct parts. -/
theorem card_distinctParts_le_sqrt {k : ℕ} (μ : Nat.Partition k) :
    μ.parts.toFinset.card ≤ Nat.sqrt (2 * k) := by
  let S : Finset ℕ := μ.parts.toFinset
  let L : List ℕ := S.sort (· ≤ ·)
  have hsort : L.Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
  have hget : ∀ (i : ℕ) (hi : i < L.length), i + 1 ≤ L[i] := by
    intro i
    induction i with
    | zero => exact fun hi => μ.parts_pos (Multiset.mem_toFinset.mp
        ((Finset.mem_sort _).mp (List.getElem_mem hi)))
    | succ i ih =>
      intro hi
      have := List.pairwise_iff_getElem.mp hsort i (i + 1) (by omega) hi (Nat.lt_succ_self i)
      have := ih (by omega)
      omega
  have hlhs : 2 * ∑ i : Fin L.length, (i.val + 1) = L.length * (L.length + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => j + 1) L.length]
    induction L.length with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have htri : S.card * (S.card + 1) ≤ 2 * L.sum := by
    rw [← Finset.length_sort (r := (· ≤ ·)) (s := S), ← hlhs]
    exact Nat.mul_le_mul_left 2 ((Finset.sum_le_sum fun i _ => hget i.val i.isLt).trans_eq
      (by rw [← List.sum_ofFn, List.ofFn_getElem]))
  have hLsum : L.sum ≤ k := by
    have h1 : L.sum = ∑ x ∈ S, x := by
      rw [← Multiset.sum_coe]
      change (S.val.sort (· ≤ ·) : Multiset ℕ).sum = ∑ x ∈ S, x
      rw [Multiset.sort_eq, Finset.sum_eq_multiset_sum, Multiset.map_id']
    have h3 : ∑ x ∈ S, μ.parts.count x * x = μ.parts.sum := by
      simpa [S, smul_eq_mul] using
        (Finset.sum_multiset_count_of_subset μ.parts S Finset.Subset.rfl).symm
    exact h1 ▸ (Finset.sum_le_sum fun x hx => Nat.le_mul_of_pos_left x
      (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx))).trans_eq (h3.trans μ.parts_sum)
  exact Nat.le_sqrt.mpr (by nlinarith)

/-- Elementary `2 ^ (O(√k * log k))` upper bound on integer partition numbers:
`Fintype.card (Nat.Partition k) ≤ (k + 1) ^ (2 * Nat.sqrt (2 * k))`. -/
theorem card_partition_le_pow_sqrt (k : ℕ) :
    Fintype.card (Nat.Partition k) ≤ (k + 1) ^ (2 * Nat.sqrt (2 * k)) := by
  classical
  let M := Nat.sqrt (2 * k)
  let encode (μ : Nat.Partition k) : Fin M → Fin (k + 1) × Fin (k + 1) :=
    let L := μ.parts.toFinset.sort (· ≤ ·)
    fun i =>
      if hi : i.val < L.length then
        let x := L[i.val]
        have hm : x ∈ μ.parts := Multiset.mem_toFinset.mp
          ((Finset.mem_sort _).mp (List.getElem_mem hi))
        have hsum : ∑ y ∈ μ.parts.toFinset, μ.parts.count y * y = k := by
          simpa [smul_eq_mul] using
            (Finset.sum_multiset_count_of_subset μ.parts μ.parts.toFinset
              Finset.Subset.rfl).symm.trans μ.parts_sum
        (⟨x, Nat.lt_succ_of_le (μ.le_of_mem_parts hm)⟩,
         ⟨μ.parts.count x, Nat.lt_succ_of_le <| (Nat.le_mul_of_pos_right _ (μ.parts_pos hm)).trans
          ((Finset.single_le_sum (f := fun y => μ.parts.count y * y) (fun _ _ => Nat.zero_le _)
            (Multiset.mem_toFinset.mpr hm)).trans_eq hsum)⟩)
      else (⟨0, Nat.succ_pos k⟩, ⟨0, Nat.succ_pos k⟩)
  have hinj : Function.Injective encode := fun μ₁ μ₂ h => by
    apply Nat.Partition.ext
    ext x
    have hmem (μ : Nat.Partition k) (y : ℕ) :
        μ.parts.count y =
          ∑ i : Fin M, if (encode μ i).1.val = y then (encode μ i).2.val else 0 := by
      let L := μ.parts.toFinset.sort (· ≤ ·)
      have hnodup : L.Nodup := (Finset.sortedLT_sort μ.parts.toFinset).nodup
      have hLle : L.length ≤ M := (Finset.length_sort _).trans_le (card_distinctParts_le_sqrt μ)
      by_cases hy : y ∈ μ.parts
      · obtain ⟨idx, hidx, hget⟩ :=
          List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr (Multiset.mem_toFinset.mpr hy))
        rw [Finset.sum_eq_single ⟨idx, hidx.trans_le hLle⟩ (fun j _ hne => by
            simp only [encode]
            split_ifs with hj heq heq
            · exact False.elim (hne (Fin.ext (hnodup.getElem_inj_iff.mp (heq.trans hget.symm))))
            · rfl
            · exact False.elim (Nat.ne_of_gt (μ.parts_pos hy) heq.symm)
            · rfl) (fun habs => absurd (Finset.mem_univ _) habs)]
        simp only [encode, hidx, ↓reduceDIte, hget, ↓reduceIte]
      · rw [Multiset.count_eq_zero.mpr hy]
        exact (Finset.sum_eq_zero fun i _ => by
          by_cases hi : i.val < L.length
          · simp only [encode, L, hi, ↓reduceDIte]
            split_ifs with heq
            · exact False.elim (hy (Multiset.mem_toFinset.mp
                ((Finset.mem_sort _).mp (heq ▸ List.getElem_mem hi))))
            · rfl
          · simp only [encode, L, hi, ↓reduceDIte, ite_self]).symm
    rw [hmem μ₁ x, hmem μ₂ x, h]
  refine (Fintype.card_le_of_injective encode hinj).trans ?_
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← sq, ← pow_mul]

end Cslib
