/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Primitives.CoverFreeFamily
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for cover-free families and the Kautz–Singleton construction

Executable `decide` checks, small-`r` boundary witnesses, and the `ZMod 5` Kautz–Singleton
Reed–Solomon parameterization exercising `Cslib.Crypto.Primitives.CoverFreeFamily`.
-/

public section

namespace CslibFrontierTests.Crypto.CoverFreeFamily

open Finset
open Cslib.Crypto.Primitives.CoverFreeFamily

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Test evaluation line over `ZMod 5`. -/
@[expose] def rsLine5 (a b x : ZMod 5) : ZMod 5 := a * x + b

/-- Full `25`-word Reed–Solomon code of degree `< 2` over `ZMod 5`. -/
@[expose] def rsCode5 : Finset (ZMod 5 → ZMod 5) :=
  (univ ×ˢ univ).image fun ab => match ab with | (a, b) => rsLine5 a b

/-- Six-block subfamily of the `ZMod 5` Kautz–Singleton graph family for `decide` decoding. -/
@[expose] def rs5Small : Finset (Finset (ZMod 5 × ZMod 5)) :=
  {reedSolomonGraph (rsLine5 0 1), reedSolomonGraph (rsLine5 1 0),
    reedSolomonGraph (rsLine5 2 3), reedSolomonGraph (rsLine5 3 4),
    reedSolomonGraph (rsLine5 4 0), reedSolomonGraph (rsLine5 0 0)}

/-- Four-block defective subfamily over `ZMod 5`. -/
@[expose] def rs5Defectives : Finset (Finset (ZMod 5 × ZMod 5)) :=
  {reedSolomonGraph (rsLine5 0 1), reedSolomonGraph (rsLine5 1 0),
    reedSolomonGraph (rsLine5 2 3), reedSolomonGraph (rsLine5 3 4)}

/-- Five-block covering witness refuting `5`-cover-freeness over `ZMod 5`. -/
@[expose] def rs5CoverWitness : Finset (Finset (ZMod 5 × ZMod 5)) :=
  {reedSolomonGraph (rsLine5 1 0), reedSolomonGraph (rsLine5 1 4),
    reedSolomonGraph (rsLine5 1 3), reedSolomonGraph (rsLine5 1 2),
    reedSolomonGraph (rsLine5 1 1)}

/-- Two-block incomparable family over `ZMod 3`. -/
@[expose] def smallAntichain : Finset (Finset (ZMod 3)) := { {0, 1}, {1, 2} }

/-- Two-block nested chain over `ZMod 3` failing `1`-cover-freeness. -/
@[expose] def smallChain : Finset (Finset (ZMod 3)) := { {0}, {0, 1} }

/-- Family containing `∅`, failing `0`-cover-freeness. -/
@[expose] def smallWithEmpty : Finset (Finset (ZMod 3)) := {∅, {0}}

/-- Singleton `{∅}`: a `⊆`-antichain that still fails `1`-cover-freeness. -/
@[expose] def singletonEmpty : Finset (Finset (ZMod 3)) := {∅}

/-- Four-block weight-`3`, intersection-`1` family on `Fin 6` (`2`-CF, not `3`-CF). -/
@[expose] def dualK4Family : Finset (Finset (Fin 6)) :=
  { {0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5} }

private theorem linear_eval_mem_reedSolomon {F : Type*} [Field F] (a b : F) :
    (fun x => a * x + b) ∈ Cslib.Code.reedSolomon (id : F → F) 2 := by
  have hdeg : (Polynomial.C b + Polynomial.C a * Polynomial.X).degree < ((2 : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide))
    · exact (Polynomial.degree_C_mul_X_le a).trans_lt (WithBot.coe_lt_coe.mpr (by decide))
  simpa [add_comm] using Cslib.Code.eval_mem_reedSolomon id hdeg

private theorem rsLine5_mem_rsCode5 (a b : ZMod 5) : rsLine5 a b ∈ rsCode5 :=
  mem_image.mpr ⟨(a, b), mem_product.mpr ⟨mem_univ a, mem_univ b⟩, rfl⟩

private theorem rsCode5_coverFree : IsCoverFree 4 (reedSolomonGraphFamily rsCode5) := by
  refine isCoverFree_reedSolomonGraphFamily Function.injective_id (k := 2) ?_ (by decide)
  intro c hc
  obtain ⟨⟨a, b⟩, -, rfl⟩ := mem_image.mp hc
  exact linear_eval_mem_reedSolomon a b

private theorem rs5Small_coverFree : IsCoverFree 4 rs5Small := by
  refine rsCode5_coverFree.subset ?_
  intro B hB
  simp only [rs5Small, mem_insert, mem_singleton] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_image_of_mem _ (rsLine5_mem_rsCode5 0 1)
  · exact mem_image_of_mem _ (rsLine5_mem_rsCode5 1 0)
  · exact mem_image_of_mem _ (rsLine5_mem_rsCode5 2 3)
  · exact mem_image_of_mem _ (rsLine5_mem_rsCode5 3 4)
  · exact mem_image_of_mem _ (rsLine5_mem_rsCode5 4 0)
  · exact mem_image_of_mem _ (rsLine5_mem_rsCode5 0 0)

theorem small_characterizations_and_counting :
    IsCoverFree 0 smallAntichain ∧ IsCoverFree 1 smallAntichain ∧
      ¬ IsCoverFree 1 smallChain ∧ ¬ IsCoverFree 0 smallWithEmpty ∧
      ¬ IsCoverFree 1 smallWithEmpty ∧
      IsAntichain (· ⊆ ·) (singletonEmpty : Set (Finset (ZMod 3))) ∧
      ¬ IsCoverFree 1 singletonEmpty ∧
      IsCoverFree 2 dualK4Family ∧ ¬ IsCoverFree 3 dualK4Family := by
  have h0 : IsCoverFree 0 smallAntichain := isCoverFree_zero_iff.mpr (by decide)
  have h1 : IsCoverFree 1 smallAntichain := by
    refine isCoverFree_one_iff_antichain.mpr ⟨by decide, ?_⟩
    change ∀ a ∈ smallAntichain, ∀ b ∈ smallAntichain, a ≠ b → ¬ a ⊆ b
    decide
  have hChain : ¬ IsCoverFree 1 smallChain := by
    rw [isCoverFree_one_iff_antichain]
    intro ⟨_, hant⟩
    exact hant (by decide : {0} ∈ smallChain) (by decide : {0, 1} ∈ smallChain)
      (by decide) (by decide)
  have hEmpty0 : ¬ IsCoverFree 0 smallWithEmpty := by
    rw [isCoverFree_zero_iff]
    decide
  have hEmpty1 : ¬ IsCoverFree 1 smallWithEmpty :=
    fun h => hEmpty0 (h.anti_left (Nat.zero_le 1))
  have hSingAnt : IsAntichain (· ⊆ ·) (singletonEmpty : Set (Finset (ZMod 3))) := by
    simp [singletonEmpty, IsAntichain, Set.Pairwise]
  have hSingCF : ¬ IsCoverFree 1 singletonEmpty := by
    rw [isCoverFree_one_iff_antichain]
    intro ⟨hnot, _⟩
    exact hnot (by decide)
  have hK4 : IsCoverFree 2 dualK4Family :=
    isCoverFree_of_card_inter_le (w := 3) (t := 1) (by decide) (by decide) (by decide)
  have hK4Fail : ¬ IsCoverFree 3 dualK4Family :=
    not_isCoverFree_of_subset_biUnion (B := {0, 1, 2})
      (S := { {0, 3, 4}, {1, 3, 5}, {2, 4, 5} })
      (by decide) (by decide) (by decide) (by decide)
  exact ⟨h0, h1, hChain, hEmpty0, hEmpty1, hSingAnt, hSingCF, hK4, hK4Fail⟩

theorem rs5_kautzSingleton_decode_and_sharpness :
    IsCoverFree 4 (reedSolomonGraphFamily rsCode5) ∧
      (∀ S ⊆ rs5Small, S.card ≤ 4 → decode rs5Small (S.biUnion id) = S) ∧
      decode rs5Small (rs5Defectives.biUnion id) = rs5Defectives ∧
      ¬ IsCoverFree 5 (reedSolomonGraphFamily rsCode5) := by
  have hdecAll : ∀ S ⊆ rs5Small, S.card ≤ 4 → decode rs5Small (S.biUnion id) = S :=
    isCoverFree_iff_decode_biUnion_eq.mp rs5Small_coverFree
  have hdecComp : decode rs5Small (rs5Defectives.biUnion id) = rs5Defectives := by
    decide
  have hBmem : reedSolomonGraph (rsLine5 0 0) ∈ reedSolomonGraphFamily rsCode5 :=
    mem_image_of_mem _ (rsLine5_mem_rsCode5 0 0)
  have hCoverSub : rs5CoverWitness ⊆ (reedSolomonGraphFamily rsCode5).erase
      (reedSolomonGraph (rsLine5 0 0)) := by
    intro B hB
    refine mem_erase.mpr ⟨?_, ?_⟩
    · simp only [rs5CoverWitness, mem_insert, mem_singleton] at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
    · simp only [rs5CoverWitness, mem_insert, mem_singleton] at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl
      · exact mem_image_of_mem _ (rsLine5_mem_rsCode5 1 0)
      · exact mem_image_of_mem _ (rsLine5_mem_rsCode5 1 4)
      · exact mem_image_of_mem _ (rsLine5_mem_rsCode5 1 3)
      · exact mem_image_of_mem _ (rsLine5_mem_rsCode5 1 2)
      · exact mem_image_of_mem _ (rsLine5_mem_rsCode5 1 1)
  have hFail5 : ¬ IsCoverFree 5 (reedSolomonGraphFamily rsCode5) :=
    not_isCoverFree_of_subset_biUnion hBmem hCoverSub (by decide) (by decide)
  exact ⟨rsCode5_coverFree, hdecAll, hdecComp, hFail5⟩

theorem union_properties_and_boundaries :
    (∃ x ∈ reedSolomonGraph (rsLine5 0 1),
        ∀ A ∈ rs5Defectives.erase (reedSolomonGraph (rsLine5 0 1)), x ∉ A) ∧
      rs5Defectives.biUnion id ≠ ({reedSolomonGraph (rsLine5 0 1)} :
        Finset (Finset (ZMod 5 × ZMod 5))).biUnion id ∧
      ¬ (rs5Small.biUnion id ⊆ rs5Defectives.biUnion id) ∧
      reedSolomonGraph (rsLine5 1 0) ≠ reedSolomonGraph (rsLine5 2 3) ∧
      (0, 1) ∉ reedSolomonGraph (rsLine5 0 0) ∧
      (reedSolomonGraph (rsLine5 1 0) ∩ reedSolomonGraph (rsLine5 2 3)).card +
        hammingDist (rsLine5 1 0) (rsLine5 2 3) = 5 ∧
      (reedSolomonGraph (rsLine5 1 0) ∩ reedSolomonGraph (rsLine5 2 3)).card ≤ 1 ∧
      IsCoverFree 5 (reedSolomonGraphFamily ({fun _ : ZMod 5 => (0 : ZMod 5)})) ∧
      IsCoverFree 0 (reedSolomonGraphFamily ({fun _ : ZMod 5 => (0 : ZMod 5)})) := by
  have hPriv : ∃ x ∈ reedSolomonGraph (rsLine5 0 1), ∀ A ∈ rs5Defectives.erase
      (reedSolomonGraph (rsLine5 0 1)), x ∉ A :=
    rs5Small_coverFree.exists_private_mem (by decide)
      (erase_subset_erase _ (by decide)) (by decide)
  have hInjNe : rs5Defectives.biUnion id ≠ ({reedSolomonGraph (rsLine5 0 1)} :
      Finset (Finset (ZMod 5 × ZMod 5))).biUnion id := fun heq =>
    (by decide : rs5Defectives ≠ {reedSolomonGraph (rsLine5 0 1)})
      (biUnion_injOn rs5Small_coverFree (by decide) (by decide) (by decide) (by decide) heq)
  have hNotSub : ¬ (rs5Small.biUnion id ⊆ rs5Defectives.biUnion id) := fun hsub =>
    (by decide : ¬ (rs5Small ⊆ rs5Defectives))
      ((subset_iff_biUnion_subset rs5Small_coverFree subset_rfl (by decide) (by decide)).mpr hsub)
  have hne : reedSolomonGraph (rsLine5 1 0) ≠ reedSolomonGraph (rsLine5 2 3) :=
    fun h => (by decide : rsLine5 1 0 ≠ rsLine5 2 3) (reedSolomonGraph_injective h)
  have hNotMem : (0, 1) ∉ reedSolomonGraph (rsLine5 0 0) := by
    rw [mem_reedSolomonGraph]
    decide
  have hSum : (reedSolomonGraph (rsLine5 1 0) ∩ reedSolomonGraph (rsLine5 2 3)).card +
      hammingDist (rsLine5 1 0) (rsLine5 2 3) = 5 := by
    simpa [ZMod.card 5] using
      card_reedSolomonGraph_inter_add_hammingDist (rsLine5 1 0) (rsLine5 2 3)
  have hInterLe : (reedSolomonGraph (rsLine5 1 0) ∩ reedSolomonGraph (rsLine5 2 3)).card ≤ 1 :=
    card_reedSolomonGraph_inter_le_of_mem_reedSolomon Function.injective_id
      (linear_eval_mem_reedSolomon 1 0) (linear_eval_mem_reedSolomon 2 3) (by decide)
  have hk0 : IsCoverFree 5 (reedSolomonGraphFamily ({fun _ : ZMod 5 => (0 : ZMod 5)})) := by
    refine isCoverFree_reedSolomonGraphFamily Function.injective_id (k := 0) ?_ (by decide)
    intro c hc
    rw [mem_singleton.mp hc]
    exact (Cslib.Code.reedSolomon (id : ZMod 5 → ZMod 5) 0).zero_mem
  have hr0 : IsCoverFree 0 (reedSolomonGraphFamily ({fun _ : ZMod 5 => (0 : ZMod 5)})) :=
    hk0.anti_left (Nat.zero_le 5)
  exact ⟨hPriv, hInjNe, hNotSub, hne, hNotMem, hSum, hInterLe, hk0, hr0⟩

end CslibFrontierTests.Crypto.CoverFreeFamily
