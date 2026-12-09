/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Geometry.MetricCones.SchoenbergExponentsAndHypermetricStaircase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Module-Client Tests for Schoenberg Exponents, Hypermetric Staircase, and `K_7 - C_5`

Ordinary `module` client verifying:
1. Concrete finite evaluations of `distRpow`, `kBipDist`, `kBipCritDist`, `k7MinusC5Dist`, and
   `oddCycleDist`.
2. Non-vacuity and concrete finite witness checks for `isNegTypeKernel_diamTwo_rpow_iff`,
   `kBipDist_negType_iff`, `kBipDist_balanced_three_cone_iff`,
   `kBipDist_nearBalanced_cut_vs_neg`, `kBipCritDist_mem_neg_and_hypPrev_not_hypNext`,
   `k7MinusC5Dist_three_cone_iff`, `oddCycleDist_negType_iff_fourier`, and
   `oddCycleDist_cut_and_schoenberg_gap` (including all four strict cone regimes on `K_7 - C_5`).
3. Standard-axiom (`[propext, Classical.choice, Quot.sound]`) verification on every public
   headline theorem.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Geometry.MetricCones

open Finset
open scoped BigOperators
open Cslib.Geometry.MetricCones

/-! ### 1. Concrete Kernel Evaluations -/

/-- Concrete off-diagonal evaluation of `kBipDist 2 3` and `kBipCritDist 2`. -/
theorem kBip_concrete_eval :
    kBipDist 2 3 (.inl 0) (.inl 1) = 2 ∧
    kBipDist 2 3 (.inl 0) (.inr 0) = 1 ∧
    kBipCritDist 2 (.inl 0) (.inl 1) = 12 / 7 ∧
    kBipCritDist 2 (.inl 0) (.inr 0) = 1 := by
  refine ⟨by simp [kBipDist], rfl, ?_, rfl⟩
  simp only [kBipCritDist]
  norm_num

/-- Concrete evaluations of `k7MinusC5Dist` and `oddCycleDist 2`. -/
theorem k7_and_c5_concrete_eval :
    k7MinusC5Dist 0 1 = 2 ∧
    k7MinusC5Dist 0 2 = 1 ∧
    k7MinusC5Dist 0 5 = 1 ∧
    k7MinusC5Dist 5 6 = 1 ∧
    oddCycleDist 2 0 1 = 1 ∧
    oddCycleDist 2 0 2 = 2 ∧
    distRpow (oddCycleDist 2) 1 0 2 = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [k7MinusC5Dist]
  · simp [k7MinusC5Dist]
  · simp [k7MinusC5Dist]
  · simp [k7MinusC5Dist]
  · simp only [oddCycleDist]; norm_num
  · simp only [oddCycleDist]; norm_num
  · simp only [distRpow, oddCycleDist]; norm_num

/-! ### 2. Concrete Non-Vacuity Witnesses for Every Headline Theorem -/

/-- Concrete `K_{2, 3}` separation witness via `kBipDist_negType_iff` and
`kBipDist_nearBalanced_cut_vs_neg`: at `p = log₂(11/7)`, `d^p` lies in `NEG \ HYP`. -/
theorem kBip23_strict_neg_minus_hyp :
    let p := Real.logb 2 (11 / 7)
    ¬ MemFinsetCutCone (distRpow (kBipDist 2 3) p) ∧
    ¬ IsGraphHypermetric (distRpow (kBipDist 2 3) p) ∧
    IsNegTypeKernel (distRpow (kBipDist 2 3) p) ∧
    ¬ IsNegTypeKernel (distRpow (kBipDist 2 3) 1) := by
  intro p
  have hp : 0 < p := Real.logb_pos (by norm_num) (by norm_num)
  have h2p : (2 : ℝ) ^ p = 11 / 7 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hnb := kBipDist_nearBalanced_cut_vs_neg (s := 2) (by omega) hp
  have hneg1 := kBipDist_negType_iff (s := 2) (t := 3) (by omega) (by omega) (by omega)
    (by norm_num : (0 : ℝ) < 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnb.left, h2p]; norm_num
  · rw [hnb.right.left, h2p]; norm_num
  · rw [hnb.right.right, h2p]; norm_num
  · rw [hneg1]; norm_num

/-- Concrete `K_{3, 3}` three-cone coincidence witness via `kBipDist_balanced_three_cone_iff`. -/
theorem kBip33_balanced_witness :
    let p := Real.logb 2 (3 / 2)
    MemFinsetCutCone (distRpow (kBipDist 3 3) p) ∧
    IsGraphHypermetric (distRpow (kBipDist 3 3) p) ∧
    IsNegTypeKernel (distRpow (kBipDist 3 3) p) ∧
    ¬ IsNegTypeKernel (distRpow (kBipDist 3 3) 1) := by
  intro p
  have hp : 0 < p := Real.logb_pos (by norm_num) (by norm_num)
  have h2p : (2 : ℝ) ^ p = 3 / 2 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hb := kBipDist_balanced_three_cone_iff (t := 3) (by omega) hp
  have hb1 := kBipDist_balanced_three_cone_iff (t := 3) (by omega) (by norm_num : (0 : ℝ) < 1)
  refine ⟨hb.left.mpr (by rw [h2p]; norm_num),
    hb.right.left.mpr (by rw [h2p]; norm_num),
    hb.right.right.mpr (by rw [h2p]; norm_num), ?_⟩
  rw [hb1.right.right]; norm_num

/-- Concrete staircase witnesses at `s = 2` (`HYP_3 \ HYP_5`) and `s = 3` (`HYP_5 \ HYP_7`). -/
theorem kBipCrit_staircase_s2_s3 :
    (IsNegTypeKernel (kBipCritDist 2) ∧
      IsGraphHypermetricAt 3 (kBipCritDist 2) ∧
      ¬ IsGraphHypermetricAt 5 (kBipCritDist 2)) ∧
    (IsNegTypeKernel (kBipCritDist 3) ∧
      IsGraphHypermetricAt 5 (kBipCritDist 3) ∧
      ¬ IsGraphHypermetricAt 7 (kBipCritDist 3)) := by
  have h2 := kBipCritDist_mem_neg_and_hypPrev_not_hypNext (s := 2) (by omega)
  have h3 := kBipCritDist_mem_neg_and_hypPrev_not_hypNext (s := 3) (by omega)
  exact ⟨⟨h2.right.left, h2.right.right.left, h2.right.right.right⟩,
    ⟨h3.right.left, h3.right.right.left, h3.right.right.right⟩⟩

/-- Concrete four-regime witness on `K_7 - C_5` via `k7MinusC5Dist_three_cone_iff`:
Regime I (`p = log₂(9/5)` in `CUT`), Regime II (`p = 1` in `HYP \ CUT`),
Regime III (`p = log₂(5/2)` in `NEG \ HYP`), Regime IV (`p = 2` outside `NEG`). -/
theorem k7MinusC5_four_regimes :
    MemFinsetCutCone (distRpow k7MinusC5Dist (Real.logb 2 (9 / 5))) ∧
    (¬ MemFinsetCutCone (distRpow k7MinusC5Dist 1) ∧
      IsGraphHypermetric (distRpow k7MinusC5Dist 1)) ∧
    (¬ IsGraphHypermetric (distRpow k7MinusC5Dist (Real.logb 2 (5 / 2))) ∧
      IsNegTypeKernel (distRpow k7MinusC5Dist (Real.logb 2 (5 / 2)))) ∧
    ¬ IsNegTypeKernel (distRpow k7MinusC5Dist 2) := by
  have hp1 : 0 < Real.logb 2 (9 / 5) := Real.logb_pos (by norm_num) (by norm_num)
  have h2p1 : (2 : ℝ) ^ Real.logb 2 (9 / 5) = 9 / 5 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hp3 : 0 < Real.logb 2 (5 / 2) := Real.logb_pos (by norm_num) (by norm_num)
  have h2p3 : (2 : ℝ) ^ Real.logb 2 (5 / 2) = 5 / 2 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hr2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr_gt2 : (2 : ℝ) < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hr_lt3 : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  have hR1 := k7MinusC5Dist_three_cone_iff hp1
  have hR2 := k7MinusC5Dist_three_cone_iff (by norm_num : (0 : ℝ) < 1)
  have hR3 := k7MinusC5Dist_three_cone_iff hp3
  have hR4 := k7MinusC5Dist_three_cone_iff (by norm_num : (0 : ℝ) < 2)
  refine ⟨hR1.left.mpr (by rw [h2p1]), ⟨?_, hR2.right.left.mpr le_rfl⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hR2.left]; norm_num
  · rw [hR3.right.left]
    intro hle
    have h2le : (2 : ℝ) ^ Real.logb 2 (5 / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    rw [h2p3, Real.rpow_one] at h2le
    norm_num at h2le
  · rw [hR3.right.right, h2p3]
    linarith
  · rw [hR4.right.right]
    norm_num
    linarith

/-- Adjacency relation of the `3`-vertex path `P_3` (`0 - 1 - 2`) on `Fin 3`. -/
def p3Adj (i j : Fin 3) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)

instance : DecidableRel p3Adj := fun i j => by unfold p3Adj; infer_instance

/-- Concrete master diameter-`2` witness via `isNegTypeKernel_diamTwo_rpow_iff` on the `3`-vertex
path `P_3` (`0 - 1 - 2`, where `τ = 4 / 3` and `p* = log₂(4) = 2`). -/
theorem diamTwo_p3_master_witness :
    IsNegTypeKernel
      (distRpow (fun x y => if x = y then 0 else if p3Adj x y then 1 else 2) 2) := by
  have hiff := isNegTypeKernel_diamTwo_rpow_iff p3Adj
    (fun x => by fin_cases x <;> simp [p3Adj])
    (fun x y h => by unfold p3Adj at h ⊢; tauto)
    (τ := 4 / 3) (p := 2) (by norm_num) (by norm_num)
    (fun c hc => by
      have hsum : c 0 + c 1 + c 2 = 0 := by simpa [Fin.sum_univ_three] using hc
      simp only [Fin.sum_univ_three, p3Adj]
      norm_num [Fin.ext_iff]
      have hsq : 2 * (c 0 ^ 2 + c 2 ^ 2) = (c 0 + c 2) ^ 2 + (c 0 - c 2) ^ 2 := by ring
      have hc1 : c 0 + c 2 = -c 1 := by linarith
      rw [hc1] at hsq
      nlinarith [sq_nonneg (c 0 - c 2)])
    ⟨fun i => if i = 1 then 2 else -1,
      by simp only [Fin.sum_univ_three]; norm_num [Fin.ext_iff],
      ⟨1, by norm_num⟩,
      by simp only [Fin.sum_univ_three, p3Adj]; norm_num [Fin.ext_iff]⟩
  rw [hiff]
  have h4 : ((4 / 3 : ℝ) / (4 / 3 - 1)) = 4 := by norm_num
  rw [h4]
  have hlog : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hlog]

/-- Concrete odd-cycle witness via `oddCycleDist_negType_iff_fourier` and
`oddCycleDist_cut_and_schoenberg_gap` on `C_5` (`m = 2`) and `C_7` (`m = 3`). -/
theorem oddCycle_c5_c7_witness :
    MemFinsetCutCone (distRpow (oddCycleDist 2) 1) ∧
    IsNegTypeKernel (distRpow (oddCycleDist 2) (Real.logb 2 (5 / 2))) ∧
    ¬ IsNegTypeKernel (distRpow (oddCycleDist 2) 2) ∧
    IsNegTypeKernel (distRpow (oddCycleDist 3) (1 + Real.logb 3 (1 + 1 / (8 * (3 : ℝ) ^ 2)))) ∧
    ¬ IsNegTypeKernel (distRpow (oddCycleDist 3) 2) ∧
    (∀ k ∈ Finset.Icc (1 : ℕ) 2,
      (∑ j ∈ Finset.Icc (1 : ℕ) 2,
        (j : ℝ) ^ (1 : ℝ) * Real.cos (2 * Real.pi * k * j / (2 * (2 : ℕ) + 1))) ≤ 0) := by
  have h2 := oddCycleDist_cut_and_schoenberg_gap (m := 2) (by omega)
  have h3 := oddCycleDist_cut_and_schoenberg_gap (m := 3) (by omega)
  have hp : 0 < Real.logb 2 (5 / 2) := Real.logb_pos (by norm_num) (by norm_num)
  have h2p : (2 : ℝ) ^ Real.logb 2 (5 / 2) = 5 / 2 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hr_gt2 : (2 : ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hneg1 : IsNegTypeKernel (distRpow (oddCycleDist 2) 1) :=
    (h2.right.right.right 1 (by norm_num)).mpr (by rw [Real.rpow_one]; linarith)
  exact ⟨(h2.left 1 (by norm_num)).mpr le_rfl,
    (h2.right.right.right _ hp).mpr (by rw [h2p]; linarith),
    h2.right.right.left,
    h3.right.left,
    h3.right.right.left,
    (oddCycleDist_negType_iff_fourier (m := 2) (by omega) (by norm_num)).mp hneg1⟩

/-- Concrete evaluations of `subsetCutMetric`, `subsetCutNat`, and `memFinsetCutCone_iff_inCutCone`
from `CslibFrontier.Foundations.Geometry.MetricCones.Basic`. -/
theorem basic_cut_and_cone_bridge_witness :
    subsetCutNat ({0, 2} : Finset (Fin 4)) 0 1 = 1 ∧
    subsetCutNat ({0, 2} : Finset (Fin 4)) 0 2 = 0 ∧
    subsetCutMetric ({0, 2} : Finset (Fin 4)) 0 1 = 1 ∧
    InCutCone (distRpow (oddCycleDist 2) 1) ∧
    HasNegativeType (distRpow (oddCycleDist 2) (Real.logb 2 (5 / 2))) := by
  have h := oddCycle_c5_c7_witness
  exact ⟨by decide, by decide, by simp [subsetCutMetric],
    (memFinsetCutCone_iff_inCutCone _).mp h.left, h.right.left.right.right⟩

/-! ### 3. Standard-Axiom Verification on Every Public Headline Theorem -/

/--
info: 'Cslib.Geometry.MetricCones.isNegTypeKernel_diamTwo_rpow_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isNegTypeKernel_diamTwo_rpow_iff

/--
info: 'Cslib.Geometry.MetricCones.kBipDist_negType_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kBipDist_negType_iff

/--
info: 'Cslib.Geometry.MetricCones.kBipDist_balanced_three_cone_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kBipDist_balanced_three_cone_iff

/--
info: 'Cslib.Geometry.MetricCones.kBipDist_nearBalanced_cut_vs_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kBipDist_nearBalanced_cut_vs_neg

/--
info: 'Cslib.Geometry.MetricCones.kBipCritDist_mem_neg_and_hypPrev_not_hypNext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kBipCritDist_mem_neg_and_hypPrev_not_hypNext

/--
info: 'Cslib.Geometry.MetricCones.k7MinusC5Dist_three_cone_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms k7MinusC5Dist_three_cone_iff

/--
info: 'Cslib.Geometry.MetricCones.oddCycleDist_negType_iff_fourier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oddCycleDist_negType_iff_fourier

/--
info: 'Cslib.Geometry.MetricCones.oddCycleDist_cut_and_schoenberg_gap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oddCycleDist_cut_and_schoenberg_gap

end CslibFrontierTests.Foundations.Geometry.MetricCones
