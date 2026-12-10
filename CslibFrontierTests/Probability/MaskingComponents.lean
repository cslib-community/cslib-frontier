/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.MaskingComponents

/-!
# A masked bit as two leakage components

A bit `x` is masked into the shares `(r, x - r)` over `ZMod 2`; each share is one component, whose
view is its value, leaking that value in one sample. The single-component marginals are uniform for
both secrets, so `pairwiseClose_pi_gaussianMixture_components` applies with `A = 1/2` for both
components; with two components the only subset of at least two is the pair.
-/

set_option linter.privateModule false

namespace Cslib.Probability.MaskingComponentsTests

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

/-- An element of `ZMod 2` is `0` or `1`. -/
theorem zmod_two_cases (r : ZMod 2) : r = 0 ∨ r = 1 := by
  revert r; decide

/-- The views `(r, x - r)` of the two shares. -/
def shares (x r : ZMod 2) : Fin 2 → ZMod 2 := ![r, x - r]

/-- The law of the share views of secret `x`: the mask `r` is uniform. -/
noncomputable def viewLaw (x : ZMod 2) : Measure (Fin 2 → ZMod 2) :=
  (2⁻¹ : ENNReal) • (Measure.dirac (shares x 0) + Measure.dirac (shares x 1))

instance (x : ZMod 2) : IsProbabilityMeasure (viewLaw x) :=
  ⟨by simp [viewLaw, ← two_mul, ENNReal.mul_inv_cancel]⟩

/-- Every single share is uniform, whatever the secret. -/
theorem viewLaw_marginal (x : ZMod 2) (i : Fin 2) (h : ZMod 2 → ℝ) :
    ∑ v, (viewLaw x).real {v} * h (v i) = ∑ u : ZMod 2, (fun _ _ => (1 / 2 : ℝ)) i u * h u := by
  classical
  have hd (a v : Fin 2 → ZMod 2) : ((Measure.dirac a) {v}).toReal = if v = a then 1 else 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton v)]
    by_cases h : v = a
    · subst h; simp
    · simp [h, Ne.symm h]
  have hreal (v : Fin 2 → ZMod 2) : (viewLaw x).real {v} =
      2⁻¹ * ((if v = shares x 0 then 1 else 0) + (if v = shares x 1 then 1 else 0)) := by
    rw [measureReal_def, viewLaw, smul_apply, add_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hd, hd]
    simp
  simp only [hreal, mul_add, add_mul, ite_mul, zero_mul, mul_ite, mul_one, mul_zero,
    sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl]
  fin_cases i <;> rcases zmod_two_cases x with rfl | rfl <;>
    simp [shares, show (0 : ZMod 2) - 1 = 1 from rfl, add_comm]

/-- Each share leaks its value in one sample. -/
def leak {N : ℕ} (_ : Fin N) (_ : Fin 2) (u : ZMod 2) : Fin 1 → ℝ :=
  fun _ => if u = 0 then 0 else 1

/-- Each leakage is within `1/2` of the mean `1/2`. -/
theorem leak_dev {N : ℕ} (j : Fin N) (i : Fin 2) (u : ZMod 2) :
    ∑ k, (leak j i u k - ∑ u' : ZMod 2, (fun _ _ => (1 / 2 : ℝ)) i u' * leak j i u' k) ^ 2 ≤
      (1 / 2) ^ 2 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod_two_cases u with rfl | rfl <;> norm_num [leak, h10]

/-- **The masked bit is pairwise close** under the component bound. -/
theorem masked_bit_pairwiseClose {N : ℕ} {v : ℝ≥0} (hv : (100 : ℝ) ≤ v) {δ : ℝ} (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose
      (fun x => Measure.pi fun j : Fin N =>
        gaussianMixture (viewLaw x) (fun y => ∑ i, leak j i (y i)) v)
      (N * (4 * (pairsUp (Fin 2)).card * ∑ T ∈ pairsUp (Fin 2),
        ∏ i : Fin 2, (if i ∈ T then 4 * (Real.exp ((1 + 1 : ℕ) * (fun _ => (1 / 2 : ℝ)) i ^ 2 /
          (2 * 100)) * (Real.exp ((1 + 1 : ℕ) * (fun _ => (1 / 2 : ℝ)) i ^ 2 / 100) - 1))
        else Real.exp ((1 + 1 : ℕ) * (fun _ => (1 / 2 : ℝ)) i ^ 2 / (2 * 100)) *
          Real.exp ((1 + 1 : ℕ) * (fun _ => (1 / 2 : ℝ)) i ^ 2 / 100))) + Real.log (1 / δ))
      (ENNReal.ofReal δ) := by
  have : ∀ x, IsProbabilityMeasure (viewLaw x) := fun x => inferInstance
  exact pairwiseClose_pi_gaussianMixture_components (n := 1) viewLaw (fun _ _ => 1 / 2)
    (fun x i h => viewLaw_marginal x i h) (by norm_num) hv leak_dev hδ

/-- With two components the only subset of at least two is the pair. -/
theorem pairsUp_two : pairsUp (Fin 2) = {Finset.univ} := by decide

end Cslib.Probability.MaskingComponentsTests
