/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Completion
public import Mathlib.Data.Fintype.Sum
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Reindex
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum

/-!
# Labeled subcubes with prescribed free sets

A distinct label separates each chosen data subcube from the others. Completing by points
then controls the degree of each variable by how often it was left free.

## Main results

* `exists_labeled` constructs a partition from an arbitrary indexed family of free sets.
* `exists_complementary` pairs complementary dimensions to balance the variable degrees.
* `exists_alternating` realizes the progression of dimensions `r, r + 2, …, 3r - 2` with
  every coordinate free at most once.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset PartialAssignment

/-- Place subcubes with free sets `F i` in distinct label slices. Each coordinate is
absent from exactly the prescribed subcubes, since every remaining cell is a point. -/
theorem exists_labeled {I α : Type*} [Fintype I] [Fintype α] [DecidableEq α] {e : ℕ}
    (h : Fintype.card I ≤ 2 ^ e) (F : I → Finset α) :
    ∃ P : Finset (PartialAssignment (Fin e ⊕ α)), IsPartition P ∧
      P.card + (∑ i, 2 ^ (F i).card) = 2 ^ (e + Fintype.card α) + Fintype.card I ∧
      ∀ j, P.card ≤ degree P j + (univ.filter fun i => j ∈ (F i).image Sum.inr).card := by
  obtain ⟨l⟩ : Nonempty (I ↪ (Fin e → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let f : I → PartialAssignment (Fin e ⊕ α) :=
    fun i => Sum.elim (fun j => some (l i j)) (outside (F i) (fun _ => false))
  have hd : ∀ i k x, (f i).Agrees x → (f k).Agrees x → i = k := by
    intro i k x hi hk
    exact l.injective (funext fun j => (hi (.inl j) _ rfl).symm.trans (hk (.inl j) _ rfl))
  have hfree (i) : (f i).free = (F i).image Sum.inr := by
    ext (j | j)
    · simp [f, mem_image]
    · by_cases hj : j ∈ F i <;> simp [f, outside, hj, mem_image]
  have hcard (i) : (f i).free.card = (F i).card := by
    rw [hfree, card_image_of_injective _ Sum.inr_injective]
  obtain ⟨P, hp, hc, _, hg⟩ := exists_of_disjoint f hd
  refine ⟨P, hp, by simpa [hcard] using hc, fun j => ?_⟩
  simpa only [← hfree, mem_free] using (hg j).le

private theorem card_blocks (r : ℕ) :
    r + Fintype.card ((i : Fin r) × Fin (r + 2 * i.val)) = 2 * r ^ 2 := by
  have hr : r ≤ r * r := by
    cases r with
    | zero => exact le_rfl
    | succ r => exact Nat.le_mul_of_pos_right _ (by omega)
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => r + 2 * i), sum_add_distrib, sum_const, card_range,
    Nat.nsmul_eq_mul, ← mul_sum, Nat.mul_comm 2 (∑ i ∈ range r, i), sum_range_id_mul_two,
    Nat.mul_sub, Nat.mul_one, pow_two]
  omega

/-- Use `r` label bits and disjoint free sets of sizes `r + 2*i`. The total length is
`2 * r ^ 2` and the degree of every bit is at most one below the cell count. -/
theorem exists_alternating (r : ℕ) :
    ∃ P : Finset (PartialAssignment (Fin (2 * r ^ 2))), IsPartition P ∧
      P.card + (∑ i ∈ range r, 2 ^ (r + 2 * i)) = 2 ^ (2 * r ^ 2) + r ∧
      ∀ j, P.card ≤ degree P j + 1 := by
  let A := (i : Fin r) × Fin (r + 2 * i.val)
  let F : Fin r → Finset A := fun i => univ.map (Function.Embedding.sigmaMk i)
  have hc (i : Fin r) : (F i).card = r + 2 * i.val := by simp [F]
  have hf {x : A} {i : Fin r} (h : x ∈ F i) : x.1 = i := by
    obtain ⟨_, _, rfl⟩ := mem_map.mp h
    rfl
  have hmiss (j : Fin r ⊕ A) : (univ.filter fun i => j ∈ (F i).image Sum.inr).card ≤ 1 := by
    refine card_le_one.mpr fun i hi k hk => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_filter.mp hi).2
    obtain ⟨y, hy, he⟩ := mem_image.mp (mem_filter.mp hk).2
    rw [Sum.inr.inj he] at hy
    exact (hf hx).symm.trans (hf hy)
  have ha : r + Fintype.card A = 2 * r ^ 2 := card_blocks r
  have hh : Fintype.card (Fin r) ≤ 2 ^ r := by simpa using r.lt_two_pow_self.le
  obtain ⟨P, hp, he, hg⟩ := exists_labeled hh F
  let e : (Fin r ⊕ A) ≃ Fin (2 * r ^ 2) := Fintype.equivOfCardEq (by simpa using ha)
  refine ⟨reindex e P, hp.reindex e, ?_, fun j => ?_⟩
  · rw [card_reindex, ← Fin.sum_univ_eq_sum_range]
    simpa only [hc, Fintype.card_fin, ha] using he
  · rw [card_reindex, degree, filter_reindex, card_reindex]
    exact (hg (e.symm j)).trans (Nat.add_le_add_left (hmiss _) _)

private theorem paired_volume (r : ℕ) :
    (∑ i : Fin r, 2 ^ (i.val + 1)) + (∑ i : Fin r, 2 ^ (2 * r + 1 - (i.val + 1))) + 2 =
      (2 : ℕ) ^ (2 * r + 1) := by
  have he : (∑ i ∈ range r, 2 ^ (2 * r + 1 - (i + 1))) =
      ∑ i ∈ range r, 2 ^ (r + i + 1) := by
    rw [← sum_range_reflect (fun i => 2 ^ (2 * r + 1 - (i + 1)))]
    refine sum_congr rfl fun i hi => congrArg (fun n => 2 ^ n) ?_
    have := mem_range.mp hi
    omega
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ (i + 1)),
    Fin.sum_univ_eq_sum_range (fun i => 2 ^ (2 * r + 1 - (i + 1))), he]
  have h : (∑ i ∈ range (2 * r + 1), 2 ^ i) + 1 = (2 : ℕ) ^ (2 * r + 1) := by
    simpa using geom_sum_mul_add (1 : ℕ) (2 * r + 1)
  rw [sum_range_succ', pow_zero, two_mul, sum_range_add] at h
  rw [two_mul]
  exact h

/-- Use complementary pairs of free sets of sizes `i` and `2r + 1 - i` for `1 ≤ i ≤ r`.
Each data coordinate is left free in one cell of each pair. -/
theorem exists_complementary {r e : ℕ} (he : 2 * r ≤ 2 ^ e) :
    ∃ P : Finset (PartialAssignment (Fin (2 * r + 1 + e))), IsPartition P ∧
      P.card = 2 ^ (2 * r + 1 + e) - 2 ^ (2 * r + 1) + (2 * r + 1) + 1 ∧
      ∀ j, P.card ≤ degree P j + r := by
  let A : Fin r → Finset (Fin (2 * r + 1)) := fun i =>
    univ.map (Fin.castLEEmb (show i.val + 1 ≤ 2 * r + 1 by omega))
  let F : Fin r ⊕ Fin r → Finset (Fin (2 * r + 1)) := Sum.elim A fun i => (A i)ᶜ
  have hc (i : Fin r) : (A i).card = i.val + 1 := by simp [A]
  have hv : (∑ i, 2 ^ (F i).card) + 2 = (2 : ℕ) ^ (2 * r + 1) := by
    rw [Fintype.sum_sum_type]
    simpa only [F, Sum.elim_inl, Sum.elim_inr, card_compl, Fintype.card_fin, hc]
      using paired_volume r
  have hmiss (j : Fin e ⊕ Fin (2 * r + 1)) :
      (univ.filter fun i => j ∈ (F i).image Sum.inr).card ≤ r := by
    rcases j with j | j
    · simp [mem_image]
    rw [Finset.card_filter, Fintype.sum_sum_type, ← sum_add_distrib]
    apply le_of_eq
    trans ∑ _i : Fin r, (1 : ℕ)
    · refine sum_congr rfl fun i _ => ?_
      by_cases hj : j ∈ A i <;> simp [F, mem_image, hj]
    · simp
  have hl : Fintype.card (Fin r ⊕ Fin r) ≤ 2 ^ e := by simpa [two_mul] using he
  obtain ⟨P, hp, hcard, hg⟩ := exists_labeled hl F
  let u : Fin e ⊕ Fin (2 * r + 1) ≃ Fin (2 * r + 1 + e) :=
    Fintype.equivOfCardEq (by simp [add_comm])
  refine ⟨reindex u P, hp.reindex u, ?_, fun j => ?_⟩
  · rw [card_reindex]
    simp only [Fintype.card_fin, Fintype.card_sum, Nat.add_comm e] at hcard
    have hle : (2 : ℕ) ^ (2 * r + 1) ≤ 2 ^ (2 * r + 1 + e) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · rw [card_reindex, degree, filter_reindex, card_reindex]
    exact (hg (u.symm j)).trans (Nat.add_le_add_left (hmiss _) _)

end Cslib.BitString.SubcubePartition
