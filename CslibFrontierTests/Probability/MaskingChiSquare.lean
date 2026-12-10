/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.MaskingChiSquare

/-!
# A masked bit: the Rényi order-2 cost per trace

A bit is masked over `ZMod 2`; each share leaks its value (`0` or `1`) in one sample, both shares in
the same sample, with noise of variance `100`. The leakages are within `A = 1/2` of their mean, so
`pairwiseClose_pi_gaussianMixture_mask` gives `(N c + log (1 / δ), δ)`-pairwise closeness with
`c = 4 β²`, `β = exp (1/400) (exp (1/200) - 1)`, and `c ≤ 1/9000`. An unmasked bit leaking at
distance `1` costs `1/100` per trace (`Cslib.Privacy.pairwiseClose_pi_gaussianReal`).
-/

set_option linter.privateModule false

namespace Cslib.Probability.MaskingChiSquareTests

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- The uniform law of the mask. -/
noncomputable def maskLaw : Measure (ZMod 2) :=
  (2⁻¹ : ENNReal) • (Measure.dirac 0 + Measure.dirac 1)

instance : IsProbabilityMeasure maskLaw :=
  ⟨by simp [maskLaw, ← two_mul, ENNReal.mul_inv_cancel]⟩

/-- An element of `ZMod 2` is `0` or `1`. -/
theorem zmod_two_cases (r : ZMod 2) : r = 0 ∨ r = 1 := by
  revert r; decide

/-- Each mask value has probability `1/2`. -/
theorem maskLaw_real (r : ZMod 2) : maskLaw.real {r} = (Fintype.card (ZMod 2) : ℝ)⁻¹ := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases zmod_two_cases r with rfl | rfl <;>
    simp [maskLaw, measureReal_def, Set.indicator, h01, h01.symm]

/-- The leakage of a share in a one-sample trace: its value. -/
def shareLeak {N : ℕ} (_ : Fin N) (b : ZMod 2) : Fin 1 → ℝ := fun _ => if b = 0 then 0 else 1

/-- Each leakage is within `1/2` of the mean leakage `1/2`. -/
theorem shareLeak_dev {N : ℕ} (j : Fin N) (r : ZMod 2) :
    ∑ k, (shareLeak j r k - (Fintype.card (ZMod 2) : ℝ)⁻¹ * ∑ s, shareLeak j s k) ^ 2 ≤
      (1 / 2) ^ 2 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod_two_cases r with rfl | rfl <;> norm_num [shareLeak, h10]

/-- **The masked bit is pairwise close**, with cost `c` per trace. -/
theorem masked_pairwiseClose {N : ℕ} {v : ℝ≥0} (hv : (100 : ℝ) ≤ v) {δ : ℝ} (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose (fun x : ZMod 2 => Measure.pi fun j : Fin N =>
        gaussianMixture maskLaw (fun r => shareLeak j r + shareLeak j (x - r)) v)
      (N * (4 * (exp ((1 / 2) ^ 2 / 100) * (exp (2 * (1 / 2) ^ 2 / 100) - 1)) *
        (exp ((1 / 2) ^ 2 / 100) * (exp (2 * (1 / 2) ^ 2 / 100) - 1))) + log (1 / δ))
      (ENNReal.ofReal δ) :=
  pairwiseClose_pi_gaussianMixture_mask maskLaw maskLaw_real (by norm_num) hv shareLeak_dev
    shareLeak_dev hδ

/-- **The cost per trace is below `1/9000`**, against `1/100` without the mask. -/
theorem masked_cost_le :
    4 * (exp ((1 / 2) ^ 2 / 100) * (exp (2 * (1 / 2) ^ 2 / 100) - 1)) *
        (exp ((1 / 2) ^ 2 / 100) * (exp (2 * (1 / 2) ^ 2 / 100) - 1)) ≤ (1 : ℝ) / 9000 := by
  have h1 : exp ((1 / 2) ^ 2 / 100) ≤ 1 / (1 - (1 / 2) ^ 2 / 100) :=
    exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  have h2 : exp (2 * (1 / 2) ^ 2 / 100) ≤ 1 / (1 - 2 * (1 / 2) ^ 2 / 100) :=
    exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  norm_num at h1 h2 ⊢
  have h1' := one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 400)
  have h2' := one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 200)
  have hb : exp (1 / 400) * (exp (1 / 200) - 1) ≤ 400 / 399 * (1 / 199) :=
    mul_le_mul h1 (by linarith) (by linarith) (by norm_num)
  have hb0 : 0 ≤ exp (1 / 400) * (exp (1 / 200) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_le_mul hb hb hb0 (by norm_num : (0 : ℝ) ≤ 400 / 399 * (1 / 199))]

/-! ### A masked byte with Hamming-weight leakage -/

/-- The Hamming weight of a byte, as a real number. -/
noncomputable def hw (r : Fin 8 → ZMod 2) : ℝ := ∑ i, ((r i).val : ℝ)

/-- Flipping every bit maps the Hamming weight `h` to `8 - h`. -/
theorem hw_add_one (r : Fin 8 → ZMod 2) : hw (r + 1) = 8 - hw r := by
  have hb (b : ZMod 2) : ((b + 1).val : ℝ) = 1 - b.val := by
    rcases zmod_two_cases b with rfl | rfl
    · rw [show ((0 : ZMod 2) + 1).val = 1 from rfl, show (0 : ZMod 2).val = 0 from rfl]; norm_num
    · rw [show ((1 : ZMod 2) + 1).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl]; norm_num
  simp only [hw, Pi.add_apply, Pi.one_apply, hb, Finset.sum_sub_distrib]
  simp

/-- The Hamming weight of a uniform byte has mean `4`. -/
theorem mean_hw : (Fintype.card (Fin 8 → ZMod 2) : ℝ)⁻¹ * ∑ r, hw r = 4 := by
  have hsum : ∑ r, hw r = ∑ r, (8 - hw r) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun r => by
      simp only [Equiv.coe_addRight, hw_add_one]; ring
  have hc : (Fintype.card (Fin 8 → ZMod 2) : ℝ) = 256 := by simp
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc] at hsum
  rw [hc]; linarith

/-- The Hamming weight of a byte is between `0` and `8`. -/
theorem hw_mem (r : Fin 8 → ZMod 2) : 0 ≤ hw r ∧ hw r ≤ 8 := by
  have hb (b : ZMod 2) : 0 ≤ (b.val : ℝ) ∧ (b.val : ℝ) ≤ 1 := by
    rcases zmod_two_cases b with rfl | rfl <;> norm_num [show (1 : ZMod 2).val = 1 from rfl]
  refine ⟨Finset.sum_nonneg fun i _ => (hb _).1, ?_⟩
  calc hw r ≤ ∑ _i : Fin 8, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hb _).2
    _ = 8 := by simp

/-- Each share of a byte leaks its Hamming weight in one sample. -/
noncomputable def byteLeak {N : ℕ} (_ : Fin N) (r : Fin 8 → ZMod 2) : Fin 1 → ℝ := fun _ => hw r

/-- Each Hamming-weight leakage is within `4` of the mean `4`. -/
theorem byteLeak_dev {N : ℕ} (j : Fin N) (r : Fin 8 → ZMod 2) :
    ∑ k, (byteLeak j r k - (Fintype.card (Fin 8 → ZMod 2) : ℝ)⁻¹ * ∑ s, byteLeak j s k) ^ 2 ≤
      4 ^ 2 := by
  simp only [byteLeak, Finset.univ_unique, Finset.sum_singleton, mean_hw]
  obtain ⟨h0, h8⟩ := hw_mem r
  nlinarith

/-- **A masked byte is pairwise close**, with noise of variance at least `1600`, whatever the
mask law's support size (`256`): the cost per trace is that of `A = 4`, `A² / σsq = 1/100`. -/
theorem masked_byte_pairwiseClose (μ : Measure (Fin 8 → ZMod 2)) [IsProbabilityMeasure μ]
    (hμ : ∀ r, μ.real {r} = (Fintype.card (Fin 8 → ZMod 2) : ℝ)⁻¹) {N : ℕ} {v : ℝ≥0}
    (hv : (1600 : ℝ) ≤ v) {δ : ℝ} (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose (fun x : Fin 8 → ZMod 2 => Measure.pi fun j : Fin N =>
        gaussianMixture μ (fun r => byteLeak j r + byteLeak j (x - r)) v)
      (N * (4 * (exp (4 ^ 2 / 1600) * (exp (2 * 4 ^ 2 / 1600) - 1)) *
        (exp (4 ^ 2 / 1600) * (exp (2 * 4 ^ 2 / 1600) - 1))) + log (1 / δ))
      (ENNReal.ofReal δ) :=
  pairwiseClose_pi_gaussianMixture_mask μ hμ (by norm_num) hv byteLeak_dev byteLeak_dev hδ

/-- **The byte's cost per trace is below `1/500`**; unmasked, two keys whose Hamming weights differ
by `8` cost `8² / 1600 = 1/25` per trace. -/
theorem masked_byte_cost_le :
    4 * (exp (4 ^ 2 / 1600) * (exp (2 * 4 ^ 2 / 1600) - 1)) *
        (exp (4 ^ 2 / 1600) * (exp (2 * 4 ^ 2 / 1600) - 1)) ≤ (1 : ℝ) / 500 := by
  have h1 : exp (4 ^ 2 / 1600) ≤ 1 / (1 - 4 ^ 2 / 1600) :=
    exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  have h2 : exp (2 * 4 ^ 2 / 1600) ≤ 1 / (1 - 2 * 4 ^ 2 / 1600) :=
    exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  norm_num at h1 h2 ⊢
  have h1' := one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 100)
  have h2' := one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 50)
  have hb : exp (1 / 100) * (exp (1 / 50) - 1) ≤ 100 / 99 * (1 / 49) :=
    mul_le_mul h1 (by linarith) (by linarith) (by norm_num)
  have hb0 : 0 ≤ exp (1 / 100) * (exp (1 / 50) - 1) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_le_mul hb hb hb0 (by norm_num : (0 : ℝ) ≤ 100 / 99 * (1 / 49))]

end Cslib.Probability.MaskingChiSquareTests
