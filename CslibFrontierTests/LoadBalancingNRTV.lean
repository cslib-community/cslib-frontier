/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.GameTheory.LoadBalancing.Basic
import CslibFrontier.GameTheory.LoadBalancing.MixedNash
import CslibFrontier.GameTheory.LoadBalancing.MixedPoA
import CslibFrontier.GameTheory.LoadBalancing.PureNash
import CslibFrontier.GameTheory.LoadBalancing.PurePoA
import CslibFrontier.GameTheory.LoadBalancing.RelatedMixedLower
import CslibFrontier.GameTheory.LoadBalancing.RelatedMixedPoA
import CslibFrontier.GameTheory.LoadBalancing.RelatedPureLower
import CslibFrontier.GameTheory.LoadBalancing.UtilitarianAndFMNE
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Selfish load-balancing games: boundary and counterexample witnesses

Consolidates genuine boundary and counterexample checks across identical and uniformly related
load-balancing games:
* `twoUnitRelated` existence threshold (`s = 1` vs `s = 1/2, 2`).
* Empty job set (`Fin 0`), mixed zero/positive weights (strictly improving zero-weight move with
  unchanged loads), and zero-weight degenerate `optMakespan = 0` mixed-PoA boundaries.
* Non-uniqueness of totally mixed NE for `1` job on `2` machines (`card ι ≠ 1` necessity).
* Non-equilibrium counterexamples (both jobs on machine 0; non-bijection on `unitIdenticalGame 3`).
* Distinct-speed non-identical witnesses (`relatedPureLower 2`, `relatedMixedLower 2 5`) and
  Exercise 20.6(b) small-weight mixed NE witness (`m = 4, n = 8`).
-/

namespace CslibFrontierTests.LoadBalancingNRTV

open Cslib.GameTheory
open Cslib.GameTheory.LoadBalancingGame

/-! ### Existence and non-uniqueness boundaries -/

example :
    (∃ p, (twoUnitRelated 1 zero_lt_one).toCostGame.IsTotallyMixedNash p) ∧
    (¬ ∃ p, (twoUnitRelated (1 / 2) (by norm_num)).toCostGame.IsTotallyMixedNash p) ∧
    (¬ ∃ p, (twoUnitRelated 2 (by norm_num)).toCostGame.IsTotallyMixedNash p) :=
  ⟨(exists_isTotallyMixedNash_twoUnitRelated_iff zero_lt_one).mpr (by norm_num),
   by rw [exists_isTotallyMixedNash_twoUnitRelated_iff]; norm_num,
   by rw [exists_isTotallyMixedNash_twoUnitRelated_iff]; norm_num⟩

/-- Empty job set (`Fin 0` jobs on `Fin 3` machines): trivial pure NE with `optMakespan = 0`. -/
def emptyJobsGame : LoadBalancingGame (Fin 0) (Fin 3) :=
  LoadBalancingGame.identical Fin.elim0 (fun i => i.elim0)

example : emptyJobsGame.toCostGame.HasFIP ∧
    emptyJobsGame.toCostGame.IsPureNash Fin.elim0 ∧
    emptyJobsGame.optMakespan = 0 := by
  refine ⟨emptyJobsGame.hasFIP, fun i => i.elim0, ?_⟩
  refine le_antisymm ?_ emptyJobsGame.optMakespan_nonneg
  exact (emptyJobsGame.optMakespan_le Fin.elim0).trans
    ((emptyJobsGame.makespan_le_iff Fin.elim0).mpr fun j => by
      simp [emptyJobsGame, load, UnrelatedLoadBalancingGame.load])

/-- Moving a zero-weight job off a loaded machine strictly improves its cost without changing
loads. -/
def zeroAndPosGame : LoadBalancingGame (Fin 2) (Fin 2) :=
  LoadBalancingGame.identical ![0, 2] (fun i => by fin_cases i <;> norm_num)

example : zeroAndPosGame.toCostGame.Improves ![1, 0] ![0, 0] ∧
    zeroAndPosGame.load ![1, 0] = zeroAndPosGame.load ![0, 0] := by
  have hload0 : ∀ j : Fin 2, zeroAndPosGame.load ![0, 0] j = if j = 0 then 2 else 0 := fun j => by
    rw [LoadBalancingGame.load_eq_sum_div, Finset.sum_filter, Fin.sum_univ_two]
    fin_cases j <;> simp [zeroAndPosGame, identical]
  have hload1 : ∀ j : Fin 2, zeroAndPosGame.load ![1, 0] j = if j = 0 then 2 else 0 := fun j => by
    rw [LoadBalancingGame.load_eq_sum_div, Finset.sum_filter, Fin.sum_univ_two]
    fin_cases j <;> simp [zeroAndPosGame, identical]
  refine ⟨⟨0, 1, ?_, ?_⟩, funext fun j => by rw [hload1 j, hload0 j]⟩
  · ext i; fin_cases i <;> rfl
  · change zeroAndPosGame.load ![1, 0] 1 < zeroAndPosGame.load ![0, 0] 0
    rw [hload1 1, hload0 0]; norm_num

/-- Necessity of `Fintype.card ι ≠ 1` in `eq_of_isTotallyMixedNash`: `1` job on `2` machines has
distinct totally mixed Nash equilibria. -/
def singleJobTwoMachines : LoadBalancingGame (Fin 1) (Fin 2) :=
  LoadBalancingGame.identical (fun _ => 1) (fun _ => zero_le_one)

example : ∃ p q, p ≠ q ∧
    singleJobTwoMachines.toCostGame.IsTotallyMixedNash p ∧
    singleJobTwoMachines.toCostGame.IsTotallyMixedNash q := by
  let p : Fin 1 → Fin 2 → ℝ := fun _ => ![1 / 2, 1 / 2]
  let q : Fin 1 → Fin 2 → ℝ := fun _ => ![1 / 3, 2 / 3]
  have hp : singleJobTwoMachines.toCostGame.IsTotallyMixedNash p := by
    rw [CostGame.isTotallyMixedNash_iff]
    refine ⟨fun _ j => by fin_cases j <;> norm_num [p],
      fun _ => by simp [Fin.sum_univ_two, p]; norm_num, fun i a b => ?_⟩
    have hp1 : ∀ k, ∑ m, p k m = 1 := fun _ => by simp [Fin.sum_univ_two, p]; norm_num
    rw [singleJobTwoMachines.deviationCost_toCostGame hp1 i a,
      singleJobTwoMachines.deviationCost_toCostGame hp1 i b]
    fin_cases i; fin_cases a <;> fin_cases b <;>
      simp [expectedLoad, singleJobTwoMachines, identical, p]
  have hq : singleJobTwoMachines.toCostGame.IsTotallyMixedNash q := by
    rw [CostGame.isTotallyMixedNash_iff]
    refine ⟨fun _ j => by fin_cases j <;> norm_num [q],
      fun _ => by simp [Fin.sum_univ_two, q]; norm_num, fun i a b => ?_⟩
    have hq1 : ∀ k, ∑ m, q k m = 1 := fun _ => by simp [Fin.sum_univ_two, q]; norm_num
    rw [singleJobTwoMachines.deviationCost_toCostGame hq1 i a,
      singleJobTwoMachines.deviationCost_toCostGame hq1 i b]
    fin_cases i; fin_cases a <;> fin_cases b <;>
      simp [expectedLoad, singleJobTwoMachines, identical, q]
  refine ⟨p, q, ?_, hp, hq⟩
  intro h
  have h0 : p 0 0 = q 0 0 := congrFun (congrFun h 0) 0
  norm_num [p, q] at h0

/-! ### Non-equilibrium counterexamples and non-identical / zero-weight boundaries -/

example :
    ¬ kpTwoUnit.toCostGame.IsPureNash (fun _ => 0) ∧
    ¬ (unitIdenticalGame 3).toCostGame.IsPureNash (fun _ => 0) ∧
    (unitIdenticalGame 3).toCostGame.socialCost (fun _ => 0) ≠ 3 := by
  have hnotbij : ¬ Function.Bijective (fun _ : Fin 3 => (0 : Fin 3)) := fun h => by
    have := h.1 (a₁ := 0) (a₂ := 1) rfl; contradiction
  refine ⟨fun h => ?_,
    fun h => hnotbij ((isPureNash_unitIdenticalGame_iff_bijective _).mp h),
    fun h => hnotbij ((socialCost_unitIdenticalGame_eq_iff_bijective _).mp (by simpa using h))⟩
  have h0 := (kpTwoUnit.isPureNash_iff _).mp h 0 1 (by decide)
  have hl0 : kpTwoUnit.load (fun _ => 0) 0 = 2 := by
    rw [LoadBalancingGame.load_eq_sum_div, Finset.sum_filter, Fin.sum_univ_two]
    norm_num [kpTwoUnit, identical]
  have hl1 : kpTwoUnit.load (fun _ => 0) 1 = 0 := by
    rw [LoadBalancingGame.load_eq_sum_div, Finset.sum_filter, Fin.sum_univ_two]
    norm_num [kpTwoUnit, identical]
  rw [hl0, hl1] at h0; norm_num [kpTwoUnit, identical] at h0

-- Distinct-speed non-identical witnesses for `relatedPureLower 2` and `relatedMixedLower 2 5`.
example : ¬ (relatedPureLower 2).IsIdentical ∧ ¬ (relatedMixedLower 2 5).IsIdentical := by
  refine ⟨fun hId => ?_, fun hId => ?_⟩
  · have h := hId ⟨⟨1, by omega⟩, ⟨0, by norm_num [relatedPureLowerTierCount, Nat.factorial]⟩⟩
    norm_num [relatedPureLower_speed] at h
  · have h := hId ⟨⟨1, by omega⟩, ⟨0, by norm_num [relatedPureLowerTierCount, Nat.factorial]⟩, 0⟩
    norm_num [relatedMixedLower] at h

-- Zero-weight (`optMakespan = 0`) boundary for identical and non-identical mixed PoA.
example :
    let G : LoadBalancingGame (Fin 2) (Fin 16) :=
      { weight := fun _ => 0
        speed := fun j => (j.val : ℝ) + 1
        weight_nonneg := fun _ => le_rfl
        speed_pos := fun _ => by positivity }
    let p : Fin 2 → Fin 16 → ℝ := fun _ _ => 1 / 16
    G.toCostGame.IsMixedNash p ∧
    ¬ G.IsIdentical ∧
    G.expectedMakespan p ≤
      (120 * Real.log 16 / Real.log (Real.log (Real.log 16))) * G.optMakespan := by
  intro G p
  have hp : G.toCostGame.IsMixedNash p := by
    rw [G.isMixedNash_iff]
    refine ⟨fun _ => isMixedStrategy_iff.mpr ⟨fun _ => by norm_num [p], ?_⟩, fun i j _ k => ?_⟩
    · simp only [p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    · simp [expectedLoad, G]
  refine ⟨hp, fun hId => by have h := hId 1; norm_num [G] at h, ?_⟩
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    G.expectedMakespan_le_log_div_log_log_log (by decide) hp

-- Exercise 20.6(b) non-vacuity witness: `m = 4` identical machines, `8` jobs of weight `1 / 2`.
example :
    let G : LoadBalancingGame (Fin 8) (Fin 4) :=
      LoadBalancingGame.identical (fun _ => 1 / 2) (fun _ => by norm_num)
    let p : Fin 8 → Fin 4 → ℝ := fun _ _ => 1 / 4
    G.toCostGame.IsMixedNash p ∧
    G.optMakespan = 1 ∧
    G.expectedMakespan p ≤ 7 * G.optMakespan := by
  intro G p
  have hId : G.IsIdentical := fun _ => rfl
  have hp : G.toCostGame.IsMixedNash p := by
    rw [G.isMixedNash_iff]
    refine ⟨fun _ => isMixedStrategy_iff.mpr ⟨fun _ => by norm_num [p], ?_⟩, fun i j _ k => ?_⟩
    · simp only [Fin.sum_univ_four, p]; norm_num
    · simp [expectedLoad, G, identical, p]
  have hopt : G.optMakespan = 1 := by
    refine le_antisymm ?_ ?_
    · let A : Fin 8 → Fin 4 := fun i => ⟨i.val % 4, Nat.mod_lt _ (by omega)⟩
      refine (G.optMakespan_le A).trans ((G.makespan_le_iff A).mpr fun j => ?_)
      rw [G.load_eq_sum_div, hId j, div_one, Finset.sum_filter]
      fin_cases j <;> simp [Fin.sum_univ_eight, G, identical, A] <;> norm_num
    · have hvol := hId.sum_weight_le_card_mul_optMakespan
      have hsum : ∑ i : Fin 8, G.weight i = 4 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, G, identical]
        norm_num
      rw [hsum, Fintype.card_fin] at hvol; norm_num at hvol; linarith
  have hw : ∀ i : Fin 8, G.weight i ≤ G.optMakespan / Real.log (Fintype.card (Fin 4)) := by
    intro _
    rw [hopt, Fintype.card_fin, Nat.cast_ofNat]
    have hlog4_pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    have hlog4_lt2 : Real.log (4 : ℝ) ≤ 2 := by
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith
    simp only [G, identical]; rw [le_div_iff₀ hlog4_pos]; linarith
  exact ⟨hp, hopt, hId.expectedMakespan_le_seven_mul_optMakespan_of_weight_le (by decide) hp hw⟩

end CslibFrontierTests.LoadBalancingNRTV
