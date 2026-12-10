/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.BooleanAnalysis.BiasedGlobalHypercontractivity
import CslibFrontier.Foundations.BooleanAnalysis.BiasedMultilinearHypercontractivity
import Mathlib.Tactic.NormNum

/-!
# Tests for `p`-biased bilinear and multilinear global hypercontractivity

Concrete numerical instances, small-cube evaluations, and axiom audits for
`CslibFrontier.Foundations.BooleanAnalysis.BiasedGlobalHypercontractivity` and
`CslibFrontier.Foundations.BooleanAnalysis.BiasedMultilinearHypercontractivity`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.BooleanAnalysis.BiasedGlobalHypercontractivity

open Cslib.BitString Finset

/-- At `p = 1 / 5`, `λ_p = -3 / 2` and `M_p = 2`. -/
example : biasedSkew (1 / 5 : ℝ) = -(3 / 2) ∧ biasedMaxAbs (1 / 5 : ℝ) = 2 := by
  constructor
  · unfold biasedSkew
    have h : √((1 / 5 : ℝ) * (1 - 1 / 5)) = 2 / 5 := by
      rw [show (1 / 5 : ℝ) * (1 - 1 / 5) = (2 / 5 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h]; norm_num
  · unfold biasedMaxAbs
    have hmin : min (1 / 5 : ℝ) (1 - 1 / 5) = 1 / 5 := min_eq_left (by norm_num)
    rw [hmin, show (1 - (1 / 5 : ℝ)) / (1 / 5) = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]

/-- At `p = 1 / 10` and `ρ = 1 / 2`, `zeroSlackBeta = 67 / 48` and `optBilinearBeta = 57 / 1600`. -/
example :
    zeroSlackBeta (1 / 10 : ℝ) (1 / 2) = 67 / 48 ∧
      optBilinearBeta (1 / 10 : ℝ) (1 / 2) = 57 / 1600 := by
  constructor
  · unfold zeroSlackBeta biasedSkew
    have h : √((1 / 10 : ℝ) * (1 - 1 / 10)) = 3 / 10 := by
      rw [show (1 / 10 : ℝ) * (1 - 1 / 10) = (3 / 10 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h]; norm_num
  · unfold optBilinearBeta
    rw [show (1 / 2 : ℝ) ^ 4 * (1 - (1 / 2) ^ 2) / (1 - 3 * (1 / 2) ^ 2) * (1 - 2 * (1 / 10)) ^ 2 -
        (1 - (1 / 2) ^ 4) * (1 / 10 * (1 - 1 / 10)) = 57 / 1600 by norm_num]
    exact max_eq_right (by norm_num)

/-- At `p = 1 / 2` and `ρ = 1 / 2`, `optBilinearBeta = 0` (the classical uniform regime). -/
example : optBilinearBeta (1 / 2 : ℝ) (1 / 2) = 0 := by
  unfold optBilinearBeta
  rw [show (1 / 2 : ℝ) ^ 4 * (1 - (1 / 2) ^ 2) / (1 - 3 * (1 / 2) ^ 2) * (1 - 2 * (1 / 2)) ^ 2 -
      (1 - (1 / 2) ^ 4) * (1 / 2 * (1 - 1 / 2)) = -(15 / 64) by norm_num]
  exact max_eq_left (by norm_num)

/-- Concrete multilinear multiplicity weights at `m = 2, p = 1 / 5`. -/
example :
    multilinearWeight 2 (1 / 5 : ℝ) 0 = 1 ∧
      multilinearWeight 2 (1 / 5 : ℝ) 1 = 16 / 3 ∧
      multilinearWeight 2 (1 / 5 : ℝ) 2 = 512 / 9 := by
  have hM : biasedMaxAbs (1 / 5 : ℝ) = 2 := by
    unfold biasedMaxAbs
    rw [min_eq_left (by norm_num : (1 / 5 : ℝ) ≤ 1 - 1 / 5),
      show (1 - (1 / 5 : ℝ)) / (1 / 5) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by simp [multilinearWeight], ?_, ?_⟩
  · unfold multilinearWeight; norm_num
  · unfold multilinearWeight; rw [ite_eq_right (by norm_num), hM]; norm_num

/-- Concrete `iteratedDiff` evaluation on a 2-variable AND indicator `x 0 && x 1`. -/
private def andInd (x : Fin 2 → Bool) : ℝ :=
  if x 0 && x 1 then 1 else 0

example (x : Fin 2 → Bool) : iteratedDiff ({0, 1} : Finset (Fin 2)) andInd x = 1 := by
  rw [iteratedDiff_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
    iteratedDiff_singleton, iteratedDiff_singleton, iteratedDiff_singleton]
  simp [andInd]

/-- Non-constant 1-coordinate indicator `x 0` on `Fin 1 → Bool`. -/
private def coord0Ind (x : Fin 1 → Bool) : ℝ :=
  if x 0 then 1 else 0

private theorem bernoulliAverage_coord0Ind_sq :
    bernoulliAverage (1 / 4 : ℝ) (fun x => coord0Ind x ^ 2) = 1 / 4 := by
  have huniv : (univ : Finset (Fin 1 → Bool)) = {fun _ => false, fun _ => true} := by
    ext x
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    cases h : x 0
    · exact Or.inl (funext fun i => by rw [Fin.eq_zero i]; exact h)
    · exact Or.inr (funext fun i => by rw [Fin.eq_zero i]; exact h)
  have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := fun h => by
    have := congrFun h 0; exact Bool.false_ne_true this
  rw [bernoulliAverage, huniv, sum_pair hne]
  simp [bernoulliWeight, coord0Ind]

/-- Concrete non-constant `2`-global witness at `p = 1 / 4`:
`𝔼_{1/4}[coord0Ind²] = 1 / 4` and `𝔼_{1/4}[(Δ_{0} coord0Ind)²] = 1 = 2² · (1 / 4)`. -/
private theorem isGlobal_coord0Ind : IsGlobal (1 / 4 : ℝ) 2 coord0Ind := by
  intro S
  have hcases : S = ∅ ∨ S = {0} := by
    by_cases h0 : (0 : Fin 1) ∈ S
    · right; ext i; rw [Fin.eq_zero i]; simp [h0]
    · left; ext i; rw [Fin.eq_zero i]; simp [h0]
  rcases hcases with rfl | rfl
  · simp
  · have hdiff (x : Fin 1 → Bool) : iteratedDiff ({0} : Finset (Fin 1)) coord0Ind x ^ 2 = 1 := by
      rw [iteratedDiff_singleton]; simp [coord0Ind]
    simp_rw [hdiff]
    rw [bernoulliAverage_const, bernoulliAverage_coord0Ind_sq]
    norm_num

/-- Non-constant witness check: `coord0Ind` takes distinct values `0` and `1` and has nonzero
`L²` energy `1 / 4` at `p = 1 / 4`. -/
example :
    coord0Ind (fun _ => false) ≠ coord0Ind (fun _ => true) ∧
      bernoulliAverage (1 / 4 : ℝ) (fun x => coord0Ind x ^ 2) = 1 / 4 :=
  ⟨by norm_num [coord0Ind], bernoulliAverage_coord0Ind_sq⟩

/-- Concrete non-constant `2`-to-`4` global hypercontractivity at `ρ = 1 / (√r + √3)` and
`ρ = 1 / (√r + √2)` on `coord0Ind` (`p = 1 / 4`, `r = 2`). -/
example :
    biasedLpNorm (1 / 4 : ℝ) 4
        (biasedNoiseOp (1 / 4 : ℝ) (1 / (√(2 : ℝ) + √3)) coord0Ind) ≤
      biasedLpNorm (1 / 4 : ℝ) 2 coord0Ind ∧
    biasedLpNorm (1 / 4 : ℝ) 4
        (biasedNoiseOp (1 / 4 : ℝ) (1 / (√(2 : ℝ) + √2)) coord0Ind) ≤
      biasedLpNorm (1 / 4 : ℝ) 2 coord0Ind :=
  ⟨global_two_to_four_inv_add_sqrt_three (by norm_num) (by norm_num) (by norm_num)
      isGlobal_coord0Ind,
    global_two_to_four_inv_add_sqrt_two (by norm_num) (by norm_num) (by norm_num)
      isGlobal_coord0Ind⟩

/-- Concrete non-constant `2`-to-`2m` global hypercontractivity at the logarithmic rate
on `coord0Ind` (`m = 2`, `p = 1 / 4`, `r = 2`). -/
example :
    biasedLpNorm (1 / 4 : ℝ) (2 * 2)
        (biasedNoiseOp (1 / 4 : ℝ) (√(3 * Real.log (2 * (2 : ℝ) ^ 2) / 8) / (2 * 2))
          coord0Ind) ≤
      biasedLpNorm (1 / 4 : ℝ) 2 coord0Ind :=
  global_two_to_2m_log_rate (m := 2) le_rfl (by norm_num) (by norm_num) (by norm_num)
    isGlobal_coord0Ind

/-- Concrete non-constant `2`-to-`2m` global hypercontractivity at the power rate
on `coord0Ind` (`m = 2`, `p = 1 / 4`, `r = 2`). -/
example :
    biasedLpNorm (1 / 4 : ℝ) (2 * 2)
        (biasedNoiseOp (1 / 4 : ℝ) (√(3 / (8 * (2 : ℝ))) * (2 : ℝ) ^ (-(1 - 1 / (2 : ℝ))))
          coord0Ind) ≤
      biasedLpNorm (1 / 4 : ℝ) 2 coord0Ind := by
  have hr : (2 : ℝ) ^ ((2 : ℝ) / 2) ≤ (2 : ℝ) := by norm_num
  exact global_two_to_2m_power_rate (m := 2) le_rfl (by norm_num) (by norm_num) hr
    isGlobal_coord0Ind

/-- Every constant function is `r`-global for all `r : ℝ`. -/
private theorem isGlobal_const {ι : Type*} [Fintype ι] [DecidableEq ι] (p r c : ℝ) :
    IsGlobal p r (fun _ : ι → Bool => c) := by
  intro S
  by_cases hS : S = ∅
  · subst hS; simp
  · obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.1 hS
    have hdiff (x : ι → Bool) : iteratedDiff S (fun _ : ι → Bool => c) x = 0 := by
      rw [← Finset.insert_erase hi, iteratedDiff_insert (Finset.notMem_erase i S)]
      have h0 : iteratedDiff {i} (fun _ : ι → Bool => c) = fun _ => 0 := by
        funext y; simp [iteratedDiff_singleton]
      rw [h0]; simp [iteratedDiff]
    simp_rw [hdiff, zero_pow two_ne_zero]
    rw [bernoulliAverage_const, bernoulliAverage_const]
    have hnn : 0 ≤ r ^ (2 * S.card) := by rw [pow_mul]; positivity
    exact mul_nonneg hnn (sq_nonneg c)

/-- Concrete `2`-to-`4` global hypercontractivity instantiation at `ρ = 1 / (√r + √2)`. -/
example :
    biasedLpNorm (1 / 5 : ℝ) 4
        (biasedNoiseOp (1 / 5 : ℝ) (1 / (√(1 : ℝ) + √2)) (fun _ : Fin 2 → Bool => (3 : ℝ))) ≤
      biasedLpNorm (1 / 5 : ℝ) 2 (fun _ : Fin 2 → Bool => (3 : ℝ)) :=
  global_two_to_four_inv_add_sqrt_two (by norm_num) (by norm_num) le_rfl
    (isGlobal_const (1 / 5 : ℝ) 1 3)

/-- Concrete `2`-to-`2m` global hypercontractivity instantiation at the logarithmic rate. -/
example :
    biasedLpNorm (1 / 5 : ℝ) (2 * 3)
        (biasedNoiseOp (1 / 5 : ℝ) (√(3 * Real.log (3 * (1 : ℝ) ^ 2) / 8) / (3 * 1))
          (fun _ : Fin 2 → Bool => (3 : ℝ))) ≤
      biasedLpNorm (1 / 5 : ℝ) 2 (fun _ : Fin 2 → Bool => (3 : ℝ)) :=
  global_two_to_2m_log_rate (m := 3) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (isGlobal_const (1 / 5 : ℝ) 1 3)

/-- Concrete `2`-to-`2m` global hypercontractivity instantiation at the power rate. -/
example :
    biasedLpNorm (1 / 5 : ℝ) (2 * 2)
        (biasedNoiseOp (1 / 5 : ℝ) (√(3 / (8 * (2 : ℝ))) * (2 : ℝ) ^ (-(1 - 1 / (2 : ℝ))))
          (fun _ : Fin 2 → Bool => (3 : ℝ))) ≤
      biasedLpNorm (1 / 5 : ℝ) 2 (fun _ : Fin 2 → Bool => (3 : ℝ)) := by
  have hr : (2 : ℝ) ^ ((2 : ℝ) / 2) ≤ (2 : ℝ) := by norm_num
  exact global_two_to_2m_power_rate (m := 2) (by norm_num) (by norm_num) (by norm_num) hr
    (isGlobal_const (1 / 5 : ℝ) 2 3)

/-- Concrete equality check for `zero_slack_bilinear_eq_extremizer` on `Fin 2`. -/
example :
    bernoulliAverage (1 / 10 : ℝ)
        (fun x : Fin 2 → Bool =>
          biasedNoiseOp (1 / 10 : ℝ) (1 / 2) (biasedExtremizer (1 / 10 : ℝ) (1 / 2)) x ^ 4) =
      ∑ U : Finset (Fin 2), ∑ V : Finset (Fin 2),
        zeroSlackBeta (1 / 10 : ℝ) (1 / 2) ^ (U ∩ V).card *
          biasedFourierCoeff (1 / 10 : ℝ) (biasedExtremizer (1 / 10 : ℝ) (1 / 2)) U ^ 2 *
          biasedFourierCoeff (1 / 10 : ℝ) (biasedExtremizer (1 / 10 : ℝ) (1 / 2)) V ^ 2 :=
  zero_slack_bilinear_eq_extremizer (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

-- Axiom audits for all headline theorems (standard three axioms only).

/-- info: 'Cslib.BitString.two_param_bilinear_two_to_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.two_param_bilinear_two_to_four

/-- info: 'Cslib.BitString.zero_slack_bilinear_two_to_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.zero_slack_bilinear_two_to_four

/-- info: 'Cslib.BitString.zero_slack_bilinear_eq_extremizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.zero_slack_bilinear_eq_extremizer

/-- info: 'Cslib.BitString.optBilinear_two_to_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.optBilinear_two_to_four

/-- info: 'Cslib.BitString.optBilinearBeta_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.optBilinearBeta_minimal

/-- info: 'Cslib.BitString.global_two_to_four_of_quartic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.global_two_to_four_of_quartic

/-- info: 'Cslib.BitString.global_two_to_four_inv_add_sqrt_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.global_two_to_four_inv_add_sqrt_three

/-- info: 'Cslib.BitString.global_two_to_four_inv_add_sqrt_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.global_two_to_four_inv_add_sqrt_two

/-- info: 'Cslib.BitString.multilinear_two_to_2m' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.multilinear_two_to_2m

/-- info: 'Cslib.BitString.global_two_to_2m_of_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.global_two_to_2m_of_criterion

/-- info: 'Cslib.BitString.global_two_to_2m_log_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.global_two_to_2m_log_rate

/-- info: 'Cslib.BitString.global_two_to_2m_power_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.global_two_to_2m_power_rate

end CslibFrontierTests.Foundations.BooleanAnalysis.BiasedGlobalHypercontractivity
