/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs
public import Mathlib.LinearAlgebra.Pi

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Polymatroid List Recovery and Higher-Dimensional Barriers

This module proves the exact weighted `ℓ`-list-recovery bound in dimension `d = 2` and establishes
two sharp higher-dimensional barriers (`d ≥ 2`) showing that coordinate hyperplanes and coordinate
axes force strictly super-unit factors `d / (d - 1)` and `d` respectively.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.polymatroid_list_recovery_dim2`: exact weighted
  `ℓ`-list-recovery bound `∑ α ∈ D, c α * posSub (C α).card ℓ ≤ (P.card + ℓ^2 - 2 * ℓ) * M` in
  dimension `d = 2`.
* `Cslib.Code.FoldedRSProximityGaps.polymatroid_list_recovery_barrier_hyperplanes`:
  coordinate-hyperplane `ℓ`-list-recovery barrier with factor `d / (d - 1)`.
* `Cslib.Code.FoldedRSProximityGaps.polymatroid_list_recovery_barrier_lines`:
  coordinate-axis `ℓ`-list-recovery barrier with exact factor `d`.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators
open Finset

/-- Theorem 8: Exact weighted `ℓ`-list-recovery bound in dimension `d = 2`. -/
theorem polymatroid_list_recovery_dim2 {F V ι : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V]
    (hdim : Module.finrank F V = 2) (D : Finset ι) (K : ι → Submodule F V) (c : ι → ℝ)
    (M : ℝ) (hb : IsHereditarilyBounded D K c M) (P : Finset V) (hP : P.Nonempty)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (C : ι → Finset V) (hCP : ∀ α ∈ D, C α ⊆ P)
    (hcov : ∀ α ∈ D, ∃ xs : Fin ℓ → V, ∀ y ∈ C α, ∃ j, y - xs j ∈ K α) :
    ∑ α ∈ D, c α * posSub (C α).card ℓ ≤ ((P.card : ℝ) + (ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ)) * M := by
  classical
  obtain ⟨hc_nn, hM_nn, hbound⟩ := hb
  let covSet (L : Submodule F V) : Finset ℕ :=
    (Finset.range (P.card + 1)).filter
      (fun k => ∃ xs : Fin ℓ → V, (P.filter (fun y => ∃ j, y - xs j ∈ L)).card = k)
  have hcovSet_mem : ∀ (L : Submodule F V) (xs : Fin ℓ → V),
      (P.filter (fun y => ∃ j, y - xs j ∈ L)).card ∈ covSet L := fun L xs =>
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))),
       ⟨xs, rfl⟩⟩
  have hcovSet_ne : ∀ L : Submodule F V, (covSet L).Nonempty := by
    intro L
    obtain ⟨p0, _⟩ := hP
    exact ⟨_, hcovSet_mem L (fun _ => p0)⟩
  let mCov (L : Submodule F V) : ℕ := (covSet L).max' (hcovSet_ne L)
  have hmCov_ge_one : ∀ L : Submodule F V, 1 ≤ mCov L := by
    intro L
    obtain ⟨p0, hp0⟩ := hP
    let xs : Fin ℓ → V := fun _ => p0
    have hpos : 1 ≤ (P.filter (fun y => ∃ j, y - xs j ∈ L)).card :=
      Finset.card_pos.mpr ⟨p0, Finset.mem_filter.mpr
        ⟨hp0, ⟨⟨0, by omega⟩, by simp only [xs, sub_self, Submodule.zero_mem]⟩⟩⟩
    exact hpos.trans (Finset.le_max' _ _ (hcovSet_mem L xs))
  have hmCov_le_P : ∀ L : Submodule F V, mCov L ≤ P.card := by
    intro L
    have hmem := Finset.max'_mem (covSet L) (hcovSet_ne L)
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmem).left)
  have hmCov_spec : ∀ L : Submodule F V,
      ∃ xs : Fin ℓ → V, (P.filter (fun y => ∃ j, y - xs j ∈ L)).card = mCov L := fun L =>
    (Finset.mem_filter.mp (Finset.max'_mem (covSet L) (hcovSet_ne L))).right
  have hmCov_ge : ∀ (L : Submodule F V) (xs : Fin ℓ → V),
      (P.filter (fun y => ∃ j, y - xs j ∈ L)).card ≤ mCov L := fun L xs =>
    Finset.le_max' _ _ (hcovSet_mem L xs)
  have hlines_inf : ∀ A B : Submodule F V,
      Module.finrank F A = 1 → Module.finrank F B = 1 → A ≠ B → A ⊓ B = ⊥ := by
    intro A B hA hB hne_AB
    by_contra hne
    have hpos : 0 < Module.finrank F (A ⊓ B : Submodule F V) := by
      by_contra h0; push Not at h0
      exact hne (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0))
    have hle1 : Module.finrank F (A ⊓ B : Submodule F V) ≤ Module.finrank F A :=
      Submodule.finrank_mono inf_le_left
    have heq1 : A ⊓ B = A := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
    have hle2 : A ≤ B := by rw [← heq1]; exact inf_le_right
    exact hne_AB (Submodule.eq_of_le_of_finrank_eq hle2 (by omega))
  have hex2lines : ∃ L1 L2 : Submodule F V, Module.finrank F L1 = 1 ∧
      Module.finrank F L2 = 1 ∧ L1 ≠ L2 := by
    let B : Module.Basis (Fin 2) F V := (Module.finBasis F V).reindex (finCongr hdim)
    refine ⟨F ∙ B 0, F ∙ B 1, finrank_span_singleton (B.ne_zero 0),
      finrank_span_singleton (B.ne_zero 1), ?_⟩
    intro heq
    have hmem : B 1 ∈ F ∙ B 0 := by rw [heq]; exact Submodule.mem_span_singleton_self _
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have hli := (Fintype.linearIndependent_iff.mp B.linearIndependent) ![a, -1] (by
      rw [Fin.sum_univ_two]; simp [ha])
    have h1 := hli 1
    simp at h1
  let vals1 : Finset ℕ := (Finset.range (P.card + 1)).filter
    (fun k => ∃ L : Submodule F V, Module.finrank F L = 1 ∧ mCov L = k)
  have hvals1_ne : vals1.Nonempty := by
    obtain ⟨L1, _, hL1, _, _⟩ := hex2lines
    exact ⟨mCov L1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hmCov_le_P L1)), ⟨L1, hL1, rfl⟩⟩⟩
  let m1 := vals1.max' hvals1_ne
  obtain ⟨L1, hL1_dim, hm1_eq⟩ := (Finset.mem_filter.mp (Finset.max'_mem vals1 hvals1_ne)).right
  let vals2 : Finset ℕ := (Finset.range (P.card + 1)).filter
    (fun k => ∃ L : Submodule F V, Module.finrank F L = 1 ∧ L ≠ L1 ∧ mCov L = k)
  have hvals2_ne : vals2.Nonempty := by
    obtain ⟨La, Lb, hLa, hLb, hne⟩ := hex2lines
    by_cases h1 : La ≠ L1
    · exact ⟨mCov La, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hmCov_le_P La)), ⟨La, hLa, h1, rfl⟩⟩⟩
    · push Not at h1
      have h2 : Lb ≠ L1 := by rw [← h1]; exact hne.symm
      exact ⟨mCov Lb, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hmCov_le_P Lb)), ⟨Lb, hLb, h2, rfl⟩⟩⟩
  let m2 := vals2.max' hvals2_ne
  obtain ⟨L2, hL2_dim, hL2_ne, hm2_eq⟩ :=
    (Finset.mem_filter.mp (Finset.max'_mem vals2 hvals2_ne)).right
  have hm1_le_P : m1 ≤ P.card := by
    change vals1.max' hvals1_ne ≤ P.card; rw [← hm1_eq]; exact hmCov_le_P L1
  have hm2_le_P : m2 ≤ P.card := by
    change vals2.max' hvals2_ne ≤ P.card; rw [← hm2_eq]; exact hmCov_le_P L2
  have hm2_ge_1 : 1 ≤ m2 := by
    change 1 ≤ vals2.max' hvals2_ne; rw [← hm2_eq]; exact hmCov_ge_one L2
  have hm2_le_m1 : m2 ≤ m1 :=
    Finset.le_max' vals1 m2 (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm2_le_P), ⟨L2, hL2_dim, hm2_eq⟩⟩)
  have hmCov_le_m2 : ∀ L : Submodule F V, Module.finrank F L = 1 → L ≠ L1 → mCov L ≤ m2 := by
    intro L hL hne
    exact Finset.le_max' vals2 (mCov L) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hmCov_le_P L)), ⟨L, hL, hne, rfl⟩⟩)
  have hsum_m : m1 + m2 ≤ P.card + ℓ ^ 2 := by
    obtain ⟨xs1, hxs1⟩ := hmCov_spec L1
    obtain ⟨xs2, hxs2⟩ := hmCov_spec L2
    let A1 := P.filter (fun y => ∃ i, y - xs1 i ∈ L1)
    let A2 := P.filter (fun y => ∃ j, y - xs2 j ∈ L2)
    have hL12_inf : L1 ⊓ L2 = ⊥ := hlines_inf L1 L2 hL1_dim hL2_dim hL2_ne.symm
    have hinter_le : (A1 ∩ A2).card ≤ ℓ ^ 2 := by
      have hcard_prod : (Finset.univ : Finset (Fin ℓ × Fin ℓ)).card = ℓ ^ 2 := by simp [sq]
      rw [← hcard_prod]
      have hpair : ∀ y ∈ A1 ∩ A2,
          ∃ p : Fin ℓ × Fin ℓ, y - xs1 p.fst ∈ L1 ∧ y - xs2 p.snd ∈ L2 := by
        intro y hy
        rw [Finset.mem_inter] at hy
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hy.left).right
        obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hy.right).right
        exact ⟨(i, j), hi, hj⟩
      let φ : V → Fin ℓ × Fin ℓ := fun y =>
        if h : y ∈ A1 ∩ A2 then Classical.choose (hpair y h)
        else (⟨0, by omega⟩, ⟨0, by omega⟩)
      have hφ_inj : Set.InjOn φ (A1 ∩ A2 : Finset V) := by
        intro y1 hy1 y2 hy2 heq
        have hy1' : y1 ∈ A1 ∩ A2 := Finset.mem_coe.mp hy1
        have hy2' : y2 ∈ A1 ∩ A2 := Finset.mem_coe.mp hy2
        simp only [φ, hy1', hy2', ↓reduceDIte] at heq
        have hs1 := Classical.choose_spec (hpair y1 hy1')
        have hs2 := Classical.choose_spec (hpair y2 hy2')
        rw [← heq] at hs2
        have hd1 : y1 - y2 ∈ L1 := by
          have := L1.sub_mem hs1.left hs2.left
          convert this using 1; abel
        have hd2 : y1 - y2 ∈ L2 := by
          have := L2.sub_mem hs1.right hs2.right
          convert this using 1; abel
        have hd : y1 - y2 ∈ L1 ⊓ L2 := ⟨hd1, hd2⟩
        rw [hL12_inf, Submodule.mem_bot] at hd
        exact sub_eq_zero.mp hd
      calc (A1 ∩ A2).card
          = ((A1 ∩ A2).image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
        _ ≤ (Finset.univ : Finset (Fin ℓ × Fin ℓ)).card :=
            Finset.card_le_card (Finset.subset_univ _)
    have hunion_le : (A1 ∪ A2).card ≤ P.card :=
      Finset.card_le_card
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hcu := Finset.card_union_add_card_inter A1 A2
    have hA1_eq : A1.card = m1 := hxs1.trans hm1_eq
    have hA2_eq : A2.card = m2 := hxs2.trans hm2_eq
    omega
  let y1 : ℝ := (m1 : ℝ) - (m2 : ℝ)
  let yV : ℝ := ((P.card : ℝ) + (ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ) - y1) / 2
  have hy1_nn : 0 ≤ y1 := by
    have : (m2 : ℝ) ≤ m1 := Nat.cast_le.mpr hm2_le_m1
    linarith
  have hyV_nn : 0 ≤ yV := by
    have h1 : (m1 : ℝ) ≤ P.card := Nat.cast_le.mpr hm1_le_P
    have h2 : (1 : ℝ) ≤ m2 := by exact_mod_cast hm2_ge_1
    have hsq : (0 : ℝ) ≤ ((ℓ : ℝ) - 1) ^ 2 := sq_nonneg _
    unfold yV y1
    nlinarith
  have hsum_mR : (m1 : ℝ) + (m2 : ℝ) ≤ (P.card : ℝ) + (ℓ : ℝ) ^ 2 := by exact_mod_cast hsum_m
  have hpt : ∀ α ∈ D, posSub (C α).card ℓ ≤
      yV * (Module.finrank F (K α) : ℝ) +
        y1 * (Module.finrank F (K α ⊓ L1 : Submodule F V) : ℝ) := by
    intro α hα
    by_cases hle : (C α).card ≤ ℓ
    · rw [posSub_eq_zero_of_le hle]
      positivity
    · push Not at hle
      rw [posSub_eq_sub_of_ge (le_of_lt hle)]
      have hK_ne_bot : K α ≠ ⊥ := by
        intro hbot
        obtain ⟨xs, hxs⟩ := hcov α hα
        have hsub : C α ⊆ Finset.univ.image xs := by
          intro y hy
          obtain ⟨j, hj⟩ := hxs y hy
          rw [hbot, Submodule.mem_bot] at hj
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, (sub_eq_zero.mp hj).symm⟩
        have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
        simp only [Finset.card_univ, Fintype.card_fin] at hcard
        omega
      have hK_dim_le : Module.finrank F (K α) ≤ 2 := by
        have := Submodule.finrank_le (K α); omega
      have hK_dim_pos : 1 ≤ Module.finrank F (K α) := by
        by_contra h0; push Not at h0
        exact hK_ne_bot (Submodule.finrank_eq_zero.mp (by omega))
      obtain ⟨xs, hxs⟩ := hcov α hα
      have hC_le_cov : (C α).card ≤ mCov (K α) := by
        have hsub : C α ⊆ P.filter (fun y => ∃ j, y - xs j ∈ K α) := fun y hy =>
          Finset.mem_filter.mpr ⟨hCP α hα hy, hxs y hy⟩
        exact (Finset.card_le_card hsub).trans (hmCov_ge (K α) xs)
      by_cases hK1 : Module.finrank F (K α) = 1
      · by_cases hKL1 : K α = L1
        · rw [hK1, hKL1, inf_idem, hL1_dim]
          simp only [Nat.cast_one, mul_one]
          have hC_le_m1 : ((C α).card : ℝ) ≤ m1 := by
            change ((C α).card : ℝ) ≤ (vals1.max' hvals1_ne : ℝ)
            rw [← hm1_eq, ← hKL1]; exact Nat.cast_le.mpr hC_le_cov
          unfold yV y1; linarith
        · have hinf0 : K α ⊓ L1 = ⊥ := hlines_inf (K α) L1 hK1 hL1_dim hKL1
          rw [hK1, hinf0, finrank_bot]
          simp only [Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, add_zero]
          have hC_le_m2 : ((C α).card : ℝ) ≤ m2 :=
            Nat.cast_le.mpr (hC_le_cov.trans (hmCov_le_m2 (K α) hK1 hKL1))
          unfold yV y1; linarith
      · have hK2 : Module.finrank F (K α) = 2 := by omega
        have hKtop : K α = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
        rw [hK2, hKtop, top_inf_eq, hL1_dim]
        have hC_le_P : ((C α).card : ℝ) ≤ P.card :=
          Nat.cast_le.mpr (Finset.card_le_card (hCP α hα))
        have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
        unfold yV y1
        nlinarith
  calc ∑ α ∈ D, c α * posSub (C α).card ℓ
      ≤ ∑ α ∈ D, c α * (yV * (Module.finrank F (K α) : ℝ) +
          y1 * (Module.finrank F (K α ⊓ L1 : Submodule F V) : ℝ)) :=
        Finset.sum_le_sum (fun α hα => mul_le_mul_of_nonneg_left (hpt α hα) (hc_nn α hα))
    _ = yV * (∑ α ∈ D, c α * (Module.finrank F (K α ⊓ ⊤ : Submodule F V) : ℝ)) +
        y1 * (∑ α ∈ D, c α * (Module.finrank F (K α ⊓ L1 : Submodule F V) : ℝ)) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl; intro α _; rw [inf_top_eq]; ring
        · apply Finset.sum_congr rfl; intro α _; ring
    _ ≤ yV * (M * (Module.finrank F (⊤ : Submodule F V) : ℝ)) +
        y1 * (M * (Module.finrank F L1 : ℝ)) := by
        have htop := hbound ⊤
        have hL1b := hbound L1
        nlinarith
    _ = ((P.card : ℝ) + (ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ)) * M := by
        rw [finrank_top, hdim, hL1_dim]
        unfold yV y1
        push_cast
        ring

/-- Theorem 9a: Coordinate-hyperplane `ℓ`-list-recovery barrier (`L = m^d` at agreement `1`). -/
theorem polymatroid_list_recovery_barrier_hyperplanes {F : Type*} [Field F]
    {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (S : Finset F) (hS : S.card = m)
    {M : ℝ} (hM : 0 ≤ M) :
    let P : Finset (Fin d → F) := Fintype.piFinset (fun _ => S)
    let K : Fin d → Submodule F (Fin d → F) := fun i => LinearMap.ker (LinearMap.proj i)
    let c : Fin d → ℝ := fun _ => M / ((d : ℝ) - 1)
    IsHereditarilyBounded Finset.univ K c M ∧
      (∀ i, ∃ xs : Fin m → (Fin d → F), ∀ y ∈ P, ∃ j, y - xs j ∈ K i) ∧
      ∑ i : Fin d, c i * posSub P.card m =
        ((d : ℝ) / ((d : ℝ) - 1)) * ((m : ℝ) ^ d - (m : ℝ)) * M := by
  intro P K c
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hP_card : P.card = m ^ d := by
    simp [P, Fintype.card_piFinset, hS]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ _ => div_nonneg hM (le_of_lt hd1_pos), hM, fun U => ?_⟩
    have hproj_rn : ∀ i : Fin d,
        Module.finrank F (LinearMap.range ((LinearMap.proj (R := F) i).comp U.subtype)) +
        Module.finrank F (K i ⊓ U : Submodule F (Fin d → F)) = Module.finrank F U := by
      intro i
      have hrn :=
        LinearMap.finrank_range_add_finrank_ker ((LinearMap.proj (R := F) i).comp U.subtype)
      have hker : (LinearMap.ker ((LinearMap.proj (R := F) i).comp U.subtype)).map U.subtype =
          K i ⊓ U := by
        ext v
        simp [K, Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_inf]
      have hker_dim :
          Module.finrank F (LinearMap.ker ((LinearMap.proj (R := F) i).comp U.subtype)) =
          Module.finrank F (K i ⊓ U : Submodule F (Fin d → F)) := by
        rw [← Submodule.finrank_map_subtype_eq U, hker]
      rw [hker_dim] at hrn
      exact hrn
    let Φ : U →ₗ[F]
        ((i : Fin d) → LinearMap.range ((LinearMap.proj (R := F) i).comp U.subtype)) :=
      LinearMap.pi (fun i => ((LinearMap.proj (R := F) i).comp U.subtype).rangeRestrict)
    have hΦ_inj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      apply Subtype.ext
      funext i
      have hi := congr_fun (LinearMap.mem_ker.mp hu) i
      exact congr_arg Subtype.val hi
    have hU_le_sum : Module.finrank F U ≤
        ∑ i : Fin d,
          Module.finrank F (LinearMap.range ((LinearMap.proj (R := F) i).comp U.subtype)) := by
      have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
      rwa [Module.finrank_pi_fintype] at hle
    have hsum_K : ∑ i : Fin d, Module.finrank F (K i ⊓ U : Submodule F (Fin d → F)) ≤
        (d - 1) * Module.finrank F U := by
      have htot : (∑ i : Fin d,
            Module.finrank F (LinearMap.range ((LinearMap.proj (R := F) i).comp U.subtype))) +
          (∑ i : Fin d, Module.finrank F (K i ⊓ U : Submodule F (Fin d → F))) =
          d * Module.finrank F U := by
        rw [← Finset.sum_add_distrib]
        simp_rw [hproj_rn]
        simp
      have hd1_mul :
          (d - 1) * Module.finrank F U + Module.finrank F U = d * Module.finrank F U := by
        have : (d - 1) + 1 = d := by omega
        calc (d - 1) * Module.finrank F U + Module.finrank F U
            = ((d - 1) + 1) * Module.finrank F U := by ring
          _ = d * Module.finrank F U := by rw [this]
      omega
    have hsum_KR : (∑ i : Fin d, (Module.finrank F (K i ⊓ U : Submodule F (Fin d → F)) : ℝ)) ≤
        ((d : ℝ) - 1) * (Module.finrank F U : ℝ) := by
      have h1 : (∑ i : Fin d, (Module.finrank F (K i ⊓ U : Submodule F (Fin d → F)) : ℝ)) ≤
          (((d - 1) * Module.finrank F U : ℕ) : ℝ) := by exact_mod_cast hsum_K
      have hd1' : 1 ≤ d := by omega
      push_cast [Nat.cast_sub hd1'] at h1
      exact h1
    simp only [c, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hsum_KR (div_nonneg hM (le_of_lt hd1_pos))
    have heq : M / ((d : ℝ) - 1) * (((d : ℝ) - 1) * (Module.finrank F U : ℝ)) =
        M * (Module.finrank F U : ℝ) := by
      field_simp [ne_of_gt hd1_pos]
    linarith
  · intro i
    let e : Fin m ≃ S := (S.equivFin.trans (finCongr hS)).symm
    refine ⟨fun j => Pi.single i (e j : F), ?_⟩
    intro y hy
    have hyi : y i ∈ S := (Fintype.mem_piFinset.mp hy) i
    refine ⟨e.symm ⟨y i, hyi⟩, ?_⟩
    simp [K, LinearMap.mem_ker, Pi.single_eq_same]
  · have hmd : m ≤ m ^ d := by
      calc m = m ^ 1 := (pow_one m).symm
        _ ≤ m ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hP_card, posSub_eq_sub_of_ge hmd]
    simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    field_simp [ne_of_gt hd1_pos]

/-- Theorem 9b: Coordinate-axis `ℓ`-list-recovery barrier (exact factor `d`). -/
theorem polymatroid_list_recovery_barrier_lines {F : Type*} [Field F]
    {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (S : Finset F) (hS : S.card = m)
    {M : ℝ} (hM : 0 ≤ M) :
    let P : Finset (Fin d → F) := Fintype.piFinset (fun _ => S)
    let K : Fin d → Submodule F (Fin d → F) := fun i => Submodule.span F {Pi.single i (1 : F)}
    let c : Fin d → ℝ := fun _ => M
    IsHereditarilyBounded Finset.univ K c M ∧
      (∀ i, ∃ xs : Fin (m ^ (d - 1)) → (Fin d → F), ∀ y ∈ P, ∃ j, y - xs j ∈ K i) ∧
      ∑ i : Fin d, c i * posSub P.card (m ^ (d - 1)) =
        (d : ℝ) * ((m : ℝ) ^ d - (m : ℝ) ^ (d - 1)) * M := by
  intro P K c
  have hP_card : P.card = m ^ d := by
    simp [P, Fintype.card_piFinset, hS]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ _ => hM, hM, fun U => ?_⟩
    let Ψ : ((i : Fin d) → (K i ⊓ U : Submodule F (Fin d → F))) →ₗ[F] U :=
      { toFun := fun f => ∑ i : Fin d, ⟨(f i).val, (f i).property.right⟩
        map_add' := fun f g => by
          apply Subtype.ext; simp [Finset.sum_add_distrib]
        map_smul' := fun a f => by
          apply Subtype.ext; simp [Finset.smul_sum] }
    have hΨ_inj : Function.Injective Ψ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro f hf
      have hsum0 : ∑ i : Fin d, (f i).val = 0 := by
        simpa [Ψ] using congr_arg Subtype.val (LinearMap.mem_ker.mp hf)
      funext j
      apply Subtype.ext
      have hcoord : ∀ i : Fin d, ∀ k : Fin d, k ≠ i → (f i).val k = 0 := by
        intro i k hki
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (f i).property.left
        rw [← ha, Pi.smul_apply, Pi.single_eq_of_ne hki, smul_zero]
      funext k
      by_cases hkj : k = j
      · subst hkj
        have h0 := congr_fun hsum0 k
        rw [Finset.sum_apply, Pi.zero_apply] at h0
        rw [Finset.sum_eq_single k] at h0
        · exact h0
        · intro i _ hik; exact hcoord i k (Ne.symm hik)
        · intro h; exact absurd (Finset.mem_univ k) h
      · exact hcoord j k hkj
    have hsum_le : ∑ i : Fin d, Module.finrank F (K i ⊓ U : Submodule F (Fin d → F)) ≤
        Module.finrank F U := by
      have hle := LinearMap.finrank_le_finrank_of_injective hΨ_inj
      rwa [Module.finrank_pi_fintype] at hle
    have hsum_leR : (∑ i : Fin d, (Module.finrank F (K i ⊓ U : Submodule F (Fin d → F)) : ℝ)) ≤
        (Module.finrank F U : ℝ) := by exact_mod_cast hsum_le
    simp only [c, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum_leR hM
  · intro i
    let Other := {j : Fin d // j ≠ i}
    have hcard_other_sub : Fintype.card Other = d - 1 := by
      have h1 : Fintype.card Other = (Finset.univ.erase i).card := by
        rw [Fintype.card_subtype]
        congr 1; ext j; simp
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hcard_other : Fintype.card (Other → S) = m ^ (d - 1) := by
      rw [Fintype.card_fun, Fintype.card_coe, hS, hcard_other_sub]
    obtain ⟨e'⟩ : Nonempty (Fin (m ^ (d - 1)) ≃ (Other → S)) :=
      ⟨(Fintype.equivFinOfCardEq hcard_other).symm⟩
    refine ⟨fun idx k => if hk : k = i then 0 else (e' idx ⟨k, hk⟩ : F), ?_⟩
    intro y hy
    let g : Other → S := fun k => ⟨y k.val, (Fintype.mem_piFinset.mp hy) k.val⟩
    refine ⟨e'.symm g, ?_⟩
    have hsub : y - (fun k => if hk : k = i then 0 else (e' (e'.symm g) ⟨k, hk⟩ : F)) =
        y i • Pi.single i (1 : F) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp [Pi.single_eq_same]
      · simp [hk, g]
    rw [hsub]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · have hmd : m ^ (d - 1) ≤ m ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hP_card, posSub_eq_sub_of_ge hmd]
    simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    ring

end Cslib.Code.FoldedRSProximityGaps
