/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PairwiseIndependentHash
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Density
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairwise-Independent Hitting Bounds for Arbitrary Target Sets

Generalizes the second-moment hitting bound for pairwise independent hash families from singleton
targets (`y : Y`) to arbitrary nonempty target subsets `G ⊆ Y`: drawing `K` pairwise independent
samples via a family `h : ι → Fin K → Y` misses `G` with probability at most `|Y| / (#G * K)`
by Chebyshev's inequality.

## Main results

* `CslibFrontier.Probability.dens_filter_forall_notMem_le`: for any pairwise independent hash
  family `h : ι → Fin K → Y` (`K > 0`) and nonempty `G ⊆ Y`, the density of seeds whose `K`
  evaluations all miss `G` is at most `(|Y| : ℝ) / (#G * K)`.
-/

public section

namespace CslibFrontier.Probability

open Cslib.Probability Finset

/-- Second-moment Chebyshev hitting bound for an arbitrary nonempty target set `G ⊆ Y`: for any
pairwise independent hash family `h : ι → Fin K → Y` with `K > 0`, the fraction of seeds `s : ι`
for which none of `h s 0, ..., h s (K - 1)` lands in `G` is at most `|Y| / (#G * K)`. -/
theorem dens_filter_forall_notMem_le {ι Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]
    [Nonempty ι] [Nonempty Y] {K : ℕ} (hK : 0 < K)
    {h : ι → Fin K → Y} (hh : IsPairwiseIndependentHash h)
    (G : Finset Y) (hG : G.Nonempty) :
    ((Finset.dens (Finset.univ.filter fun s : ι ↦ ∀ i : Fin K, h s i ∉ G) : ℚ≥0) : ℝ) ≤
      (Fintype.card Y : ℝ) / ((G.card : ℝ) * (K : ℝ)) := by
  have hY_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hι_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hG_pos : (0 : ℝ) < G.card := Nat.cast_pos.mpr hG.card_pos
  set α : ℝ := (G.card : ℝ) / (Fintype.card Y : ℝ)
  have hα_pos : 0 < α := div_pos hG_pos hY_pos
  have hdens_eq : ∀ (P : ι → Prop) [DecidablePred P],
      ((Finset.dens (Finset.univ.filter P) : ℚ≥0) : ℝ) =
        ((Finset.univ.filter P).card : ℝ) / (Fintype.card ι : ℝ) := by
    intro P _
    rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast]
  have hmarg : ∀ i : Fin K,
      (∑ s : ι, if h s i ∈ G then (1 : ℝ) else 0) = (Fintype.card ι : ℝ) * α := by
    intro i
    have hswap : (∑ s : ι, if h s i ∈ G then (1 : ℝ) else 0) =
        ∑ r ∈ G, ((Finset.univ.filter fun s : ι ↦ h s i = r).card : ℝ) := by
      have h1 : ∀ s : ι, (if h s i ∈ G then (1 : ℝ) else 0) =
          ∑ r ∈ G, if h s i = r then (1 : ℝ) else 0 := fun s ↦ by
        rw [Finset.sum_boole]
        by_cases hm : h s i ∈ G
        · have : (G.filter fun r ↦ h s i = r) = {h s i} := by
            ext r; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h ↦ h.2.symm, by rintro rfl; exact ⟨hm, rfl⟩⟩
          simp [hm, this]
        · have : (G.filter fun r ↦ h s i = r) = ∅ := by
            ext r; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hr heq; exact hm (heq ▸ hr)
          simp [hm, this]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_boole]
    rw [hswap]
    have hterm : ∀ r ∈ G, ((Finset.univ.filter fun s : ι ↦ h s i = r).card : ℝ) =
        (Fintype.card ι : ℝ) / (Fintype.card Y : ℝ) := by
      intro r _
      have hd := congrArg (fun q : ℚ≥0 ↦ (q : ℝ)) (hh.dens_filter_apply_eq i r)
      rw [hdens_eq] at hd
      simp only [NNRat.cast_inv, NNRat.cast_natCast] at hd
      rw [div_eq_iff hι_pos.ne'] at hd
      rw [hd, div_eq_mul_inv, mul_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    unfold α
    ring
  have hpair : ∀ i₁ i₂ : Fin K, i₁ ≠ i₂ →
      (∑ s : ι, (if h s i₁ ∈ G then (1 : ℝ) else 0) * (if h s i₂ ∈ G then (1 : ℝ) else 0)) =
        (Fintype.card ι : ℝ) * α ^ 2 := by
    intro i₁ i₂ hne
    have hswap : (∑ s : ι, (if h s i₁ ∈ G then (1 : ℝ) else 0) *
          (if h s i₂ ∈ G then (1 : ℝ) else 0)) =
        ∑ r₁ ∈ G, ∑ r₂ ∈ G,
          ((Finset.univ.filter fun s : ι ↦ h s i₁ = r₁ ∧ h s i₂ = r₂).card : ℝ) := by
      have h1 : ∀ s : ι, (if h s i₁ ∈ G then (1 : ℝ) else 0) *
            (if h s i₂ ∈ G then (1 : ℝ) else 0) =
          ∑ r₁ ∈ G, ∑ r₂ ∈ G, if h s i₁ = r₁ ∧ h s i₂ = r₂ then (1 : ℝ) else 0 := fun s ↦ by
        have hsing : ∀ (x : Y), (if x ∈ G then (1 : ℝ) else 0) =
            ∑ r ∈ G, if x = r then (1 : ℝ) else 0 := fun x ↦ by
          rw [Finset.sum_boole]
          by_cases hm : x ∈ G
          · have : (G.filter fun r ↦ x = r) = {x} := by
              ext r; simp only [Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun h ↦ h.2.symm, by rintro rfl; exact ⟨hm, rfl⟩⟩
            simp [hm, this]
          · have : (G.filter fun r ↦ x = r) = ∅ := by
              ext r; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro hr heq; exact hm (heq ▸ hr)
            simp [hm, this]
        rw [hsing (h s i₁), hsing (h s i₂), Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
        by_cases h1 : h s i₁ = r₁ <;> by_cases h2 : h s i₂ = r₂ <;> simp [h1, h2]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      rw [Finset.sum_boole]
    rw [hswap]
    have hterm : ∀ r₁ ∈ G, ∀ r₂ ∈ G,
        ((Finset.univ.filter fun s : ι ↦ h s i₁ = r₁ ∧ h s i₂ = r₂).card : ℝ) =
          (Fintype.card ι : ℝ) / (Fintype.card Y : ℝ) ^ 2 := by
      intro r₁ _ r₂ _
      have hd := congrArg (fun q : ℚ≥0 ↦ (q : ℝ))
        (hh.dens_filter_apply_eq_and_apply_eq hne r₁ r₂)
      rw [hdens_eq] at hd
      simp only [NNRat.cast_inv, sq, NNRat.cast_mul, NNRat.cast_natCast] at hd
      rw [div_eq_iff hι_pos.ne'] at hd
      rw [hd, div_eq_mul_inv, mul_comm, sq]
    have hsum2 : ∑ r₁ ∈ G, ∑ r₂ ∈ G,
        ((Finset.univ.filter fun s : ι ↦ h s i₁ = r₁ ∧ h s i₂ = r₂).card : ℝ) =
        (G.card : ℝ) * ((G.card : ℝ) * ((Fintype.card ι : ℝ) / (Fintype.card Y : ℝ) ^ 2)) := by
      calc _ = ∑ r₁ ∈ G, ∑ _r₂ ∈ G, ((Fintype.card ι : ℝ) / (Fintype.card Y : ℝ) ^ 2) :=
            Finset.sum_congr rfl fun r₁ hr₁ ↦ Finset.sum_congr rfl fun r₂ hr₂ ↦ hterm r₁ hr₁ r₂ hr₂
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum2]
    unfold α
    field_simp [hY_pos.ne']
  let N : ι → ℝ := fun s ↦ ∑ i : Fin K, if h s i ∈ G then (1 : ℝ) else 0
  have hsum_N : ∑ s : ι, N s = (Fintype.card ι : ℝ) * ((K : ℝ) * α) := by
    simp only [N]
    rw [Finset.sum_comm]
    simp_rw [hmarg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsum_N2 : ∑ s : ι, (N s) ^ 2 =
      (Fintype.card ι : ℝ) * ((K : ℝ) * α + ((K : ℝ) ^ 2 - (K : ℝ)) * α ^ 2) := by
    have hexp : ∀ s : ι, (N s) ^ 2 =
        ∑ i₁ : Fin K, ∑ i₂ : Fin K,
          (if h s i₁ ∈ G then (1 : ℝ) else 0) * (if h s i₂ ∈ G then (1 : ℝ) else 0) := fun s ↦ by
      simp only [N, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ i₁ : Fin K,
        (∑ s : ι, ∑ i₂ : Fin K,
          (if h s i₁ ∈ G then (1 : ℝ) else 0) * (if h s i₂ ∈ G then (1 : ℝ) else 0)) =
        (Fintype.card ι : ℝ) * α + ((K : ℝ) - 1) * ((Fintype.card ι : ℝ) * α ^ 2) := by
      intro i₁
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
      have hdiag : (∑ s : ι, (if h s i₁ ∈ G then (1 : ℝ) else 0) *
            (if h s i₁ ∈ G then (1 : ℝ) else 0)) = (Fintype.card ι : ℝ) * α := by
        have hsq : ∀ s : ι, (if h s i₁ ∈ G then (1 : ℝ) else 0) *
            (if h s i₁ ∈ G then (1 : ℝ) else 0) = if h s i₁ ∈ G then (1 : ℝ) else 0 := fun s ↦ by
          by_cases hm : h s i₁ ∈ G <;> simp [hm]
        simp_rw [hsq]; exact hmarg i₁
      have hoff : (∑ i₂ ∈ Finset.univ.erase i₁, ∑ s : ι,
            (if h s i₁ ∈ G then (1 : ℝ) else 0) * (if h s i₂ ∈ G then (1 : ℝ) else 0)) =
          ((K : ℝ) - 1) * ((Fintype.card ι : ℝ) * α ^ 2) := by
        have hterm : ∀ i₂ ∈ Finset.univ.erase i₁,
            (∑ s : ι, (if h s i₁ ∈ G then (1 : ℝ) else 0) *
              (if h s i₂ ∈ G then (1 : ℝ) else 0)) = (Fintype.card ι : ℝ) * α ^ 2 :=
          fun i₂ hi₂ ↦ hpair i₁ i₂ (Finset.mem_erase.mp hi₂).1.symm
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
      rw [hdiag, hoff]
    rw [Finset.sum_congr rfl fun i₁ _ ↦ hinner i₁, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hvar : ∑ s : ι, (N s - (K : ℝ) * α) ^ 2 ≤ (Fintype.card ι : ℝ) * ((K : ℝ) * α) := by
    have hexp : ∑ s : ι, (N s - (K : ℝ) * α) ^ 2 =
        (∑ s : ι, (N s) ^ 2) - 2 * ((K : ℝ) * α) * (∑ s : ι, N s) +
          (Fintype.card ι : ℝ) * ((K : ℝ) * α) ^ 2 := by
      have : ∀ s : ι, (N s - (K : ℝ) * α) ^ 2 =
          (N s) ^ 2 - 2 * ((K : ℝ) * α) * N s + ((K : ℝ) * α) ^ 2 := fun _ ↦ by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hexp, hsum_N2, hsum_N]
    have hnonneg : 0 ≤ (Fintype.card ι : ℝ) * (K : ℝ) * α ^ 2 := by positivity
    linarith
  let miss : Finset ι := Finset.univ.filter fun s : ι ↦ ∀ i : Fin K, h s i ∉ G
  have hmiss_le : (miss.card : ℝ) * ((K : ℝ) * α) ^ 2 ≤ ∑ s : ι, (N s - (K : ℝ) * α) ^ 2 := by
    calc (miss.card : ℝ) * ((K : ℝ) * α) ^ 2
        = ∑ _s ∈ miss, ((K : ℝ) * α) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ s ∈ miss, (N s - (K : ℝ) * α) ^ 2 := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hN0 : N s = 0 := by
            simp only [N]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            simp [(Finset.mem_filter.mp hs).2 i]
          rw [hN0]; ring
      _ ≤ ∑ s : ι, (N s - (K : ℝ) * α) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  rw [hdens_eq]
  have hrhs : (Fintype.card Y : ℝ) / ((G.card : ℝ) * (K : ℝ)) = 1 / (α * (K : ℝ)) := by
    unfold α
    field_simp [hY_pos.ne', hG_pos.ne', hK_pos.ne']
  rw [hrhs, div_le_div_iff₀ hι_pos (mul_pos hα_pos hK_pos)]
  have htot := hmiss_le.trans hvar
  nlinarith

end CslibFrontier.Probability

end
