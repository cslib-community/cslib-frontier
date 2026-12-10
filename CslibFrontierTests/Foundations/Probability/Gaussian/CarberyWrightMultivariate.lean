/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Probability.Gaussian.CarberyWrightMultivariate
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Multivariate Carbery–Wright and all-degree CDF invariance: concrete tests

- Sharp degree-1 Gaussian anticoncentration for `X 0` (`≤ 1 / 2 < 1` at `ε = 1 / 2`).
- Degree-2 multivariate Carbery–Wright (vector, scalar `L²`, shift-invariant variance, and
  multilinear forms) for `X 0 * X 1` (`≤ 13 / 25 < 1` at `ε = 1 / 10000`).
- Degree-2 O'Donnell Theorem 11.71 on disjoint-pair quadratic forms `∑ j : Fin m, χ_{(j,0),(j,1)}`
  exercising non-unit variance `Var[f] = m` (`≤ 91 / 256 < 1` at `m = 2 ^ 90`), general
  multilinear CDF invariance (`abs_measureReal_multilinearEval_le_sub_gaussian_le`), and
  zero-variance exact CDF equality.
-/

public section

namespace CslibFrontierTests.Foundations.Probability.Gaussian.CarberyWrightMultivariate

open MeasureTheory ProbabilityTheory Real Finset Cslib.BitString
open scoped BigOperators

/-! ### Degree-1 sharp Gaussian anticoncentration (`X 0`) -/

private theorem totalDegree_X0 :
    (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree_X]

private theorem mean_X0 :
    ∫ y, MvPolynomial.eval y (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ)
      ∂Measure.pi (fun _ : Fin 1 => gaussianReal 0 1) = 0 := by
  simp only [MvPolynomial.eval_X]
  have hL : ∫ y : Fin 1 → ℝ, y 0 ∂Measure.pi (fun _ : Fin 1 => gaussianReal 0 1) =
      ∫ t : ℝ, t ∂((Measure.pi fun _ : Fin 1 => gaussianReal 0 1).map (fun y => y 0)) := by
    rw [integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)]
  rw [hL, (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).map_eq,
    integral_id_gaussianReal]

private theorem var_X0 :
    ∫ x, (MvPolynomial.eval x (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) -
      ∫ y, MvPolynomial.eval y (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ)
        ∂Measure.pi fun _ : Fin 1 => gaussianReal 0 1) ^ 2
      ∂Measure.pi (fun _ : Fin 1 => gaussianReal 0 1) = 1 := by
  rw [mean_X0]
  simp only [MvPolynomial.eval_X, sub_zero]
  have hL : ∫ x : Fin 1 → ℝ, x 0 ^ 2 ∂Measure.pi (fun _ : Fin 1 => gaussianReal 0 1) =
      ∫ t : ℝ, t ^ 2 ∂((Measure.pi fun _ : Fin 1 => gaussianReal 0 1).map (fun x => x 0)) := by
    rw [integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)]
  rw [hL, (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).map_eq,
    integral_sq_gaussianReal]

/-- Non-vacuous sharp degree-1 witness (`< 1`): for `ε = 1 / 2`, `Pr[|X₀ - t| ≤ 1/2] ≤ 1/2`. -/
theorem carberyWright_deg_one_X0_witness (t : ℝ) :
    (Measure.pi fun _ : Fin 1 => gaussianReal 0 1).real
        {x | |MvPolynomial.eval x (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) - t| ≤
          1 / 2} ≤ 1 / 2 := by
  have h := carberyWright_gaussian_anticoncentration_deg_one
    (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) totalDegree_X0
    (by rw [var_X0]; norm_num) t (ε := 1 / 2) (by norm_num)
  rw [var_X0, Real.sqrt_one, mul_one] at h
  have hsqrt : √(2 / π) ≤ 1 := by
    rw [Real.sqrt_le_one]
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  exact h.trans (by linarith)

/-! ### Degree-2 multivariate Carbery–Wright (`X 0 * X 1`) -/

private noncomputable def prodPoly : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 * MvPolynomial.X 1

private theorem totalDegree_prodPoly : prodPoly.totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_mul _ _).trans
    (by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X])

private theorem mean_prodPoly :
    ∫ y, MvPolynomial.eval y prodPoly ∂Measure.pi (fun _ : Fin 2 => gaussianReal 0 1) = 0 := by
  have hpt (y : Fin 2 → ℝ) : MvPolynomial.eval y prodPoly = ∏ i : Fin 2, y i := by
    simp [prodPoly, Fin.prod_univ_two]
  simp_rw [hpt]
  rw [integral_fintype_prod_eq_prod fun (_ : Fin 2) (t : ℝ) => t]
  simp [integral_id_gaussianReal]

private theorem secondMoment_prodPoly :
    ∫ x, (MvPolynomial.eval x prodPoly) ^ 2
      ∂Measure.pi (fun _ : Fin 2 => gaussianReal 0 1) = 1 := by
  have hpt (x : Fin 2 → ℝ) : (MvPolynomial.eval x prodPoly) ^ 2 = ∏ i : Fin 2, x i ^ 2 := by
    simp [prodPoly, Fin.prod_univ_two, mul_pow]
  simp_rw [hpt]
  rw [integral_fintype_prod_eq_prod fun (_ : Fin 2) (t : ℝ) => t ^ 2]
  simp [integral_sq_gaussianReal]

/-- Non-vacuous degree-2 shift-invariant Carbery–Wright witness (`< 1`): at `ε = 1 / 10000`,
`Pr[|X₀ X₁ - t| ≤ 1 / 10000] ≤ 13 / 25`. -/
example (t : ℝ) :
    (Measure.pi fun _ : Fin 2 => gaussianReal 0 1).real
        {x | |MvPolynomial.eval x prodPoly - t| ≤ 1 / 10000} ≤ 13 / 25 := by
  have hvar :
      ∫ x, (MvPolynomial.eval x prodPoly -
        ∫ y, MvPolynomial.eval y prodPoly ∂Measure.pi fun _ : Fin 2 => gaussianReal 0 1) ^ 2
        ∂Measure.pi (fun _ : Fin 2 => gaussianReal 0 1) = 1 := by
    rw [mean_prodPoly]; simp only [sub_zero]; exact secondMoment_prodPoly
  have h := carberyWright_gaussian_anticoncentration (d := 2) (by norm_num) prodPoly
    totalDegree_prodPoly (by rw [hvar]; norm_num) t (ε := 1 / 10000) (by norm_num)
  rw [hvar, Real.sqrt_one, mul_one] at h
  have hrpow : (1 / 10000 : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) = 1 / 100 := by
    rw [show (1 / 10000 : ℝ) = (1 / 100 : ℝ) ^ (2 : ℕ) by norm_num,
      show (1 : ℝ) / ((2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
  rw [hrpow] at h
  exact h.trans (by norm_num)

/-- Non-vacuous degree-2 vector & scalar `L²` Carbery–Wright witness (`< 1`). -/
example :
    (Measure.pi fun _ : Fin 2 => gaussianReal 0 1).real
        {x | |MvPolynomial.eval x prodPoly| ≤ 1 / 10000} ≤ 13 / 25 := by
  have h := measureReal_pi_gaussianReal_abs_eval_le (d := 2) (by norm_num) prodPoly
    totalDegree_prodPoly (by rw [secondMoment_prodPoly]; norm_num) (ε := 1 / 10000) (by norm_num)
  rw [secondMoment_prodPoly, Real.sqrt_one, mul_one] at h
  have hrpow : (1 / 10000 : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) = 1 / 100 := by
    rw [show (1 / 10000 : ℝ) = (1 / 100 : ℝ) ^ (2 : ℕ) by norm_num,
      show (1 : ℝ) / ((2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
  rw [hrpow] at h
  exact h.trans (by norm_num)

example :
    (Measure.pi fun _ : Fin 2 => gaussianReal 0 1).real
        {x | √(∑ j : Fin 1, (MvPolynomial.eval x ((fun _ : Fin 1 => prodPoly) j)) ^ 2) ≤
          1 / 10000} ≤ 13 / 25 := by
  have hM : ∫ x, ∑ j : Fin 1, (MvPolynomial.eval x ((fun _ : Fin 1 => prodPoly) j)) ^ 2
      ∂Measure.pi (fun _ : Fin 2 => gaussianReal 0 1) = 1 := by
    simpa using secondMoment_prodPoly
  have h := measureReal_pi_gaussianReal_vec_norm_le (d := 2) (by norm_num)
    (fun _ : Fin 1 => prodPoly) (fun _ => totalDegree_prodPoly) (by rw [hM]; norm_num)
    (ε := 1 / 10000) (by norm_num)
  rw [hM, Real.sqrt_one, mul_one] at h
  have hrpow : (1 / 10000 : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) = 1 / 100 := by
    rw [show (1 / 10000 : ℝ) = (1 / 100 : ℝ) ^ (2 : ℕ) by norm_num,
      show (1 : ℝ) / ((2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
  rw [hrpow] at h
  exact h.trans (by norm_num)

/-! ### Degree-2 O'Donnell Theorem 11.71 on disjoint pairs -/

/-- The `j`-th disjoint pair `{(j, 0), (j, 1)}` inside `Fin m × Fin 2`. -/
private def pairSet {m : ℕ} (j : Fin m) : Finset (Fin m × Fin 2) :=
  {(j, 0), (j, 1)}

private theorem card_pairSet {m : ℕ} (j : Fin m) : #(pairSet j) = 2 := by
  simp [pairSet]

private theorem pairSet_ne_empty {m : ℕ} (j : Fin m) : pairSet j ≠ ∅ := by
  simp [pairSet]

private theorem pairSet_injective {m : ℕ} : Function.Injective (@pairSet m) := by
  intro j₁ j₂ h
  have hmem : (j₁, (0 : Fin 2)) ∈ pairSet j₂ := by
    rw [← h]; simp [pairSet]
  simp only [pairSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1

/-- Indicator Fourier weights of the `m` disjoint pairs (unnormalized: variance `m`,
influences `1`). -/
private noncomputable def pairCoeff (m : ℕ) (S : Finset (Fin m × Fin 2)) : ℝ :=
  if S ∈ univ.image (@pairSet m) then 1 else 0

/-- Unnormalized disjoint-pair quadratic form `∑ j : Fin m, χ_{(j,0),(j,1)}` on `Fin m × Fin 2`. -/
private noncomputable def pairForm (m : ℕ) (x : Fin m × Fin 2 → Bool) : ℝ :=
  ∑ S, pairCoeff m S * chi ℝ S x

private theorem fourierCoeff_pairForm (m : ℕ) : fourierCoeff (pairForm m) = pairCoeff m :=
  funext fun T => fourierCoeff_sum_mul_chi (pairCoeff m) T

private theorem totalDegree_pairForm (m : ℕ) : totalDegree (pairForm m) ≤ 2 :=
  totalDegree_le_iff_fourierCoeff_eq_zero.2 fun S hS => by
    rw [fourierCoeff_pairForm]
    dsimp only [pairCoeff]
    split_ifs with hmem
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hmem
      rw [card_pairSet] at hS
      omega
    · rfl

private theorem var_pairForm (m : ℕ) :
    𝔼 x, (pairForm m x - 𝔼 y, pairForm m y) ^ 2 = (m : ℝ) := by
  rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq, fourierCoeff_pairForm]
  have hsub : univ.image (@pairSet m) ⊆ univ.filter (fun S : Finset (Fin m × Fin 2) => S ≠ ∅) := by
    intro S hS
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hS
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, pairSet_ne_empty j⟩
  rw [← Finset.sum_subset hsub fun S _ hnot => by simp [pairCoeff, hnot]]
  rw [Finset.sum_image (fun a _ b _ h => pairSet_injective h)]
  have hterm (j : Fin m) : pairCoeff m (pairSet j) ^ 2 = 1 := by
    simp [pairCoeff, Finset.mem_image]
  simp [hterm]

private theorem influence_pairForm (m : ℕ) (i : Fin m × Fin 2) :
    influence i (pairForm m) = 1 := by
  rw [influence_eq_sum_fourierCoeff_sq, fourierCoeff_pairForm, Finset.sum_eq_single (pairSet i.1)]
  · simp [pairCoeff, Finset.mem_image]
  · intro S hS hSne
    dsimp only [pairCoeff]
    split_ifs with hmem
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hmem
      have hi : i ∈ pairSet j := (Finset.mem_filter.1 hS).2
      have hji : j = i.1 := by
        simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with h0 | h1
        · exact (congrArg Prod.fst h0).symm
        · exact (congrArg Prod.fst h1).symm
      exact absurd (by rw [hji]) hSne
    · simp
  · intro hnot
    refine absurd ?_ hnot
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases i with ⟨j, b⟩
    fin_cases b <;> simp [pairSet]

/-- Non-vacuous degree-2 O'Donnell Theorem 11.71 witness (`< 1`) with non-unit variance
`Var[f] = 2 ^ 90`: `|Pr[f(x) ≤ u] - Pr[f(G) ≤ u]| ≤ 91 / 256`. -/
example (u : ℝ) :
    |(dens {x | pairForm (2 ^ 90) x ≤ u} : ℝ) -
        (Measure.pi fun _ : Fin (2 ^ 90) × Fin 2 => gaussianReal 0 1).real
          {y | multilinearEval (fourierCoeff (pairForm (2 ^ 90))) y ≤ u}| ≤ 91 / 256 := by
  have h := abs_dens_le_sub_measureReal_multilinearEval_le (k := 2) (by norm_num)
    (totalDegree_pairForm (2 ^ 90)) (by rw [var_pairForm]; positivity)
    (ε := 1) (fun i => (influence_pairForm (2 ^ 90) i).le) u
  rw [var_pairForm] at h
  have hpow : (1 / ((2 ^ 90 : ℕ) : ℝ)) ^ (1 / (4 * ((2 : ℕ) : ℝ) + 1)) = 1 / 1024 := by
    rw [show (1 / ((2 ^ 90 : ℕ) : ℝ)) = (1 / 1024 : ℝ) ^ (9 : ℕ) by norm_num,
      show (1 : ℝ) / (4 * ((2 : ℕ) : ℝ) + 1) = ((9 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
  rw [hpow] at h
  exact h.trans (by norm_num)

/-- Non-vacuous degree-2 multilinear Carbery–Wright witness (`< 1`). -/
example (t : ℝ) :
    (Measure.pi fun _ : Fin 1 × Fin 2 => gaussianReal 0 1).real
        {y | |multilinearEval (pairCoeff 1) y - t| ≤ 1 / 10000} ≤ 13 / 25 := by
  have hvar : ∑ S with S ≠ ∅, pairCoeff 1 S ^ 2 = 1 := by
    have h := var_pairForm 1
    rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq, fourierCoeff_pairForm] at h
    simpa using h
  have hc : ∀ S, 2 < #S → pairCoeff 1 S = 0 := by
    have h := totalDegree_le_iff_fourierCoeff_eq_zero.1 (totalDegree_pairForm 1)
    simpa [fourierCoeff_pairForm] using h
  have h := measureReal_pi_gaussianReal_abs_multilinearEval_sub_le (k := 2) (by norm_num) hc
    (by rw [hvar]; norm_num) t (ε := 1 / 10000) (by norm_num)
  rw [hvar, Real.sqrt_one, mul_one] at h
  have hrpow : (1 / 10000 : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) = 1 / 100 := by
    rw [show (1 / 10000 : ℝ) = (1 / 100 : ℝ) ^ (2 : ℕ) by norm_num,
      show (1 : ℝ) / ((2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
  rw [hrpow] at h
  exact h.trans (by norm_num)

/-- Zero-variance exact CDF equality witness for a constant function on `Fin 2 → Bool`. -/
example (u : ℝ) :
    (dens {x : Fin 2 → Bool | (fun _ : Fin 2 → Bool => (3 : ℝ)) x ≤ u} : ℝ) =
      (Measure.pi fun _ : Fin 2 => gaussianReal 0 1).real
        {y | multilinearEval (fourierCoeff (fun _ : Fin 2 → Bool => (3 : ℝ))) y ≤ u} :=
  abs_dens_le_sub_measureReal_multilinearEval_le_of_var_eq_zero
    (f := fun _ : Fin 2 → Bool => (3 : ℝ)) (by simp [expect_const]) u

/-- Normalized disjoint-pair quadratic form (variance `1`, influences `1 / m`). -/
private noncomputable def normPairForm (m : ℕ) (x : Fin m × Fin 2 → Bool) : ℝ :=
  (√(m : ℝ))⁻¹ * pairForm m x

private theorem fourierCoeff_normPairForm (m : ℕ) (S : Finset (Fin m × Fin 2)) :
    fourierCoeff (normPairForm m) S = (√(m : ℝ))⁻¹ * pairCoeff m S := by
  have hlin : normPairForm m = fun x => ∑ T, ((√(m : ℝ))⁻¹ * pairCoeff m T) * chi ℝ T x := by
    ext x
    simp only [normPairForm, pairForm, Finset.mul_sum, mul_assoc]
  rw [hlin, fourierCoeff_sum_mul_chi]

private theorem totalDegree_normPairForm (m : ℕ) : totalDegree (normPairForm m) ≤ 2 :=
  totalDegree_le_iff_fourierCoeff_eq_zero.2 fun S hS => by
    rw [fourierCoeff_normPairForm]
    have h0 := totalDegree_le_iff_fourierCoeff_eq_zero.1 (totalDegree_pairForm m) S hS
    rw [fourierCoeff_pairForm] at h0
    simp [h0]

private theorem var_normPairForm {m : ℕ} (hm : 0 < m) :
    𝔼 x, (normPairForm m x - 𝔼 y, normPairForm m y) ^ 2 = 1 := by
  rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq]
  have hpt (S : Finset (Fin m × Fin 2)) :
      fourierCoeff (normPairForm m) S ^ 2 = (m : ℝ)⁻¹ * pairCoeff m S ^ 2 := by
    rw [fourierCoeff_normPairForm, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  simp_rw [hpt, ← Finset.mul_sum]
  have hv := var_pairForm m
  rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq, fourierCoeff_pairForm] at hv
  rw [hv]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  exact inv_mul_cancel₀ hm0

private theorem influence_normPairForm (m : ℕ) (i : Fin m × Fin 2) :
    influence i (normPairForm m) = (m : ℝ)⁻¹ := by
  rw [influence_eq_sum_fourierCoeff_sq]
  have hpt (S : Finset (Fin m × Fin 2)) :
      fourierCoeff (normPairForm m) S ^ 2 = (m : ℝ)⁻¹ * pairCoeff m S ^ 2 := by
    rw [fourierCoeff_normPairForm, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  simp_rw [hpt, ← Finset.mul_sum]
  have hi := influence_pairForm m i
  rw [influence_eq_sum_fourierCoeff_sq, fourierCoeff_pairForm] at hi
  rw [hi, mul_one]

/-- Non-vacuous general multilinear CDF invariance witness (`< 1`) for Rademacher product law. -/
example (u : ℝ) :
    |(Measure.pi fun _ : Fin (2 ^ 90) × Fin 2 => rademacher).real
          {z | multilinearEval (fourierCoeff (normPairForm (2 ^ 90))) z ≤ u} -
        (Measure.pi fun _ : Fin (2 ^ 90) × Fin 2 => gaussianReal 0 1).real
          {z | multilinearEval (fourierCoeff (normPairForm (2 ^ 90))) z ≤ u}| ≤ 91 / 256 := by
  have hvar : ∑ S with S ≠ ∅, fourierCoeff (normPairForm (2 ^ 90)) S ^ 2 = 1 := by
    rw [← expect_sub_expect_sq_eq_sum_fourierCoeff_sq]
    exact var_normPairForm (by positivity)
  have h := abs_measureReal_multilinearEval_le_sub_gaussian_le
    (fun _ : Fin (2 ^ 90) × Fin 2 => rademacher) (fun _ => hasInvarianceMoments_rademacher)
    (k := 2) (by norm_num)
    (totalDegree_le_iff_fourierCoeff_eq_zero.1 (totalDegree_normPairForm (2 ^ 90)))
    hvar (ε := ((2 ^ 90 : ℕ) : ℝ)⁻¹)
    (fun i => by rw [multilinearInfluence_fourierCoeff, influence_normPairForm]) u
  have hpow : (((2 ^ 90 : ℕ) : ℝ)⁻¹) ^ (1 / (4 * ((2 : ℕ) : ℝ) + 1)) = 1 / 1024 := by
    rw [show (((2 ^ 90 : ℕ) : ℝ)⁻¹) = (1 / 1024 : ℝ) ^ (9 : ℕ) by norm_num,
      show (1 : ℝ) / (4 * ((2 : ℕ) : ℝ) + 1) = ((9 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
  rw [hpow] at h
  exact h.trans (by norm_num)

end CslibFrontierTests.Foundations.Probability.Gaussian.CarberyWrightMultivariate
