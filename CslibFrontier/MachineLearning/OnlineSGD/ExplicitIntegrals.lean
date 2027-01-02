/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.OnlineSGD.Drift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Probability.CDF
import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Correlated
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Gaussian Local-Field Integrals for One-Pass SGD

Third layer of the Online SGD order-parameter ODE limit stack tracked in #25617 (building on
`CslibFrontier.MachineLearning.OnlineSGD.Model` and `Drift`), crediting [SaadSolla1995] and
[GoldtAdvaniSaxeKrzakalaZdeborova2019] for the local-field integral reductions and closed-form
activations (no specific theorem number or locator claimed).

The macroscopic generalization error `genErrorOP` and ODE drift `driftField` reduce to low-
dimensional centered Gaussian expectations `gaussI2`, `gaussJ2`, `gaussI3`, and `gaussI4` over
principal submatrices of `opCov m`. We prove exact closed forms for sign, Heaviside, and
sigmoidal `erf` activations:

* **Sign and Heaviside (`signAct`, `heavisideAct`):** `gaussI2_signAct` and `gaussJ2_heavisideAct`
  via Sheppard's formula (`CslibFrontier.Foundations.Probability.Gaussian.Correlated`).
* **Sigmoidal erf (`erfAct x = 2 Φ(x) - 1`):** `gaussI2_erfAct`, `genErrorOP_erfAct`, and
  `driftV_erfAct` on the entire PSD cone via the probabilistic representation
  `erfAct x = 𝔼[signAct (x - G)]` and Sheppard's formula on `C + 1`.

## Main definitions and results

* `gaussI2`, `gaussJ2`, `gaussI3`, `gaussI4` and marginal reductions `integral_eq_gaussI2`,
  `integral_eq_gaussI3`, `integral_eq_gaussI4`, `genErrorOP_eq_sum_gaussI2`,
  `driftV_eq_sum_gaussI2`.
* `signAct`, `heavisideAct`, `erfAct`, `erfI2`, and closed-form theorems `gaussI2_signAct`,
  `gaussJ2_heavisideAct`, `gaussI2_erfAct`, `genErrorOP_erfAct`, `driftV_erfAct`.

## References

* [D. Saad and S. A. Solla, *On-line learning in soft committee machines*][SaadSolla1995],
  Phys. Rev. E 52(4), 4225–4243.
* [S. Goldt, M. S. Advani, A. M. Saxe, F. Krzakala, and L. Zdeborová, *Dynamics of stochastic
  gradient descent for two-layer neural networks in the teacher-student
  setup*][GoldtAdvaniSaxeKrzakalaZdeborova2019], NeurIPS 32, 6979–6989.
-/

public noncomputable section

namespace Cslib.MachineLearning.OnlineSGD

open Matrix MeasureTheory ProbabilityTheory Real Set Filter
open Cslib.ForMathlib.ProbabilityTheory
open scoped BigOperators NNReal Topology

/-! ## 1. Canonical Local-Field Integrals and Marginal Reductions -/

section CanonicalIntegrals

/-- Canonical `2D` local-field integral `I₂(g, C) = 𝔼_{z ∼ 𝒩(0, C)}[g(z₀) g(z₁)]`. -/
def gaussI2 (g : ℝ → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∫ z : Fin 2 → ℝ, g (z 0) * g (z 1) ∂gaussianVec C

/-- Defining equation of `gaussI2`. -/
theorem gaussI2_def (g : ℝ → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ) :
    gaussI2 g C = ∫ z : Fin 2 → ℝ, g (z 0) * g (z 1) ∂gaussianVec C := by rfl

/-- Canonical `2D` derivative-product integral `J₂(g', C) = 𝔼_{z ∼ 𝒩(0, C)}[g'(z₀) g'(z₁)]`. -/
def gaussJ2 (g' : ℝ → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∫ z : Fin 2 → ℝ, g' (z 0) * g' (z 1) ∂gaussianVec C

/-- Defining equation of `gaussJ2`. -/
theorem gaussJ2_def (g' : ℝ → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ) :
    gaussJ2 g' C = ∫ z : Fin 2 → ℝ, g' (z 0) * g' (z 1) ∂gaussianVec C := by rfl

/-- Canonical `3D` local-field integral `I₃(g, g', C) = 𝔼_{z ∼ 𝒩(0, C)}[g'(z₀) z₁ g(z₂)]`. -/
def gaussI3 (g g' : ℝ → ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∫ z : Fin 3 → ℝ, g' (z 0) * z 1 * g (z 2) ∂gaussianVec C

/-- Defining equation of `gaussI3`. -/
theorem gaussI3_def (g g' : ℝ → ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    gaussI3 g g' C = ∫ z : Fin 3 → ℝ, g' (z 0) * z 1 * g (z 2) ∂gaussianVec C := by rfl

/-- Canonical `4D` local-field integral
`I₄(g, g', C) = 𝔼_{z ∼ 𝒩(0, C)}[g'(z₀) g'(z₁) g(z₂) g(z₃)]`. -/
def gaussI4 (g g' : ℝ → ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∫ z : Fin 4 → ℝ, g' (z 0) * g' (z 1) * g (z 2) * g (z 3) ∂gaussianVec C

/-- Defining equation of `gaussI4`. -/
theorem gaussI4_def (g g' : ℝ → ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ) :
    gaussI4 g g' C =
      ∫ z : Fin 4 → ℝ, g' (z 0) * g' (z 1) * g (z 2) * g (z 3) ∂gaussianVec C := by rfl

/-- Marginal reduction of a `2`-coordinate expectation under `gaussianVec C` to `gaussI2`. -/
theorem integral_eq_gaussI2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {g : ℝ → ℝ} (hg : Measurable g) (a b : ι) :
    ∫ z, g (z a) * g (z b) ∂gaussianVec C = gaussI2 g (C.submatrix ![a, b] ![a, b]) := by
  have hcomp : Measurable fun z : ι → ℝ => z ∘ ![a, b] :=
    measurable_pi_iff.mpr fun k => measurable_pi_apply (![a, b] k)
  rw [gaussI2_def, ← gaussianVec_comp hC ![a, b],
    integral_map (f := fun z : Fin 2 → ℝ => g (z 0) * g (z 1)) hcomp.aemeasurable
      ((hg.comp (measurable_pi_apply 0)).mul
        (hg.comp (measurable_pi_apply 1))).aestronglyMeasurable]
  rfl

/-- Marginal reduction of a `3`-coordinate expectation under `gaussianVec C` to `gaussI3`. -/
theorem integral_eq_gaussI3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {g g' : ℝ → ℝ} (hg : Measurable g) (hg' : Measurable g')
    (a b c : ι) :
    ∫ z, g' (z a) * z b * g (z c) ∂gaussianVec C =
      gaussI3 g g' (C.submatrix ![a, b, c] ![a, b, c]) := by
  have hcomp : Measurable fun z : ι → ℝ => z ∘ ![a, b, c] :=
    measurable_pi_iff.mpr fun k => measurable_pi_apply (![a, b, c] k)
  rw [gaussI3_def, ← gaussianVec_comp hC ![a, b, c],
    integral_map (f := fun z : Fin 3 → ℝ => g' (z 0) * z 1 * g (z 2)) hcomp.aemeasurable
      (((hg'.comp (measurable_pi_apply 0)).mul (measurable_pi_apply 1)).mul
        (hg.comp (measurable_pi_apply 2))).aestronglyMeasurable]
  rfl

/-- Marginal reduction of a `4`-coordinate expectation under `gaussianVec C` to `gaussI4`. -/
theorem integral_eq_gaussI4 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {g g' : ℝ → ℝ} (hg : Measurable g) (hg' : Measurable g')
    (a b c d : ι) :
    ∫ z, g' (z a) * g' (z b) * g (z c) * g (z d) ∂gaussianVec C =
      gaussI4 g g' (C.submatrix ![a, b, c, d] ![a, b, c, d]) := by
  have hcomp : Measurable fun z : ι → ℝ => z ∘ ![a, b, c, d] :=
    measurable_pi_iff.mpr fun k => measurable_pi_apply (![a, b, c, d] k)
  rw [gaussI4_def, ← gaussianVec_comp hC ![a, b, c, d],
    integral_map (f := fun z : Fin 4 → ℝ => g' (z 0) * g' (z 1) * g (z 2) * g (z 3))
      hcomp.aemeasurable
      ((((hg'.comp (measurable_pi_apply 0)).mul (hg'.comp (measurable_pi_apply 1))).mul
        (hg.comp (measurable_pi_apply 2))).mul
        (hg.comp (measurable_pi_apply 3))).aestronglyMeasurable]
  rfl

/-- Reduction of `genErrorOP g m` to pairwise `gaussI2` integrals over `2 × 2` submatrices. -/
theorem genErrorOP_eq_sum_gaussI2 {K M : ℕ} {g : ℝ → ℝ} (hg : Measurable g)
    {m : OrderParams K M} (hm : IsValidOP m)
    (hint : ∀ a b : Fin K ⊕ Fin M,
      Integrable (fun z => g (z a) * g (z b)) (gaussianVec (opCov m))) :
    genErrorOP g m =
      (1 / 2 : ℝ) * (∑ i : Fin K, ∑ k : Fin K,
        opV m i * opV m k * gaussI2 g ((opCov m).submatrix ![Sum.inl i, Sum.inl k]
          ![Sum.inl i, Sum.inl k])) +
      (1 / 2 : ℝ) * (∑ n : Fin M, ∑ l : Fin M,
        opVStar m n * opVStar m l * gaussI2 g ((opCov m).submatrix ![Sum.inr n, Sum.inr l]
          ![Sum.inr n, Sum.inr l])) -
      ∑ i : Fin K, ∑ n : Fin M,
        opV m i * opVStar m n * gaussI2 g ((opCov m).submatrix ![Sum.inl i, Sum.inr n]
          ![Sum.inl i, Sum.inr n]) := by
  have hexp : (fun z : Fin K ⊕ Fin M → ℝ => (fieldErr g m z) ^ 2) = fun z =>
      (∑ i : Fin K, ∑ k : Fin K, (opV m i * opV m k) * (g (z (Sum.inl i)) * g (z (Sum.inl k)))) +
      (∑ n : Fin M, ∑ l : Fin M,
        (opVStar m n * opVStar m l) * (g (z (Sum.inr n)) * g (z (Sum.inr l)))) -
      2 * (∑ i : Fin K, ∑ n : Fin M,
        (opV m i * opVStar m n) * (g (z (Sum.inl i)) * g (z (Sum.inr n)))) := by
    ext z
    rw [fieldErr_def, sub_sq]
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin M))]
    simp only [mul_assoc, mul_left_comm, mul_comm]
    ring
  have hi1 := integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun k _ =>
      (hint (Sum.inl i) (Sum.inl k)).const_mul (opV m i * opV m k)
  have hi2 := integrable_finsetSum Finset.univ fun n _ =>
    integrable_finsetSum Finset.univ fun l _ =>
      (hint (Sum.inr n) (Sum.inr l)).const_mul (opVStar m n * opVStar m l)
  have hi3 := integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun n _ =>
      (hint (Sum.inl i) (Sum.inr n)).const_mul (opV m i * opVStar m n)
  have hi12 : Integrable (fun z : Fin K ⊕ Fin M → ℝ =>
      (∑ i : Fin K, ∑ k : Fin K, (opV m i * opV m k) * (g (z (Sum.inl i)) * g (z (Sum.inl k)))) +
      (∑ n : Fin M, ∑ l : Fin M,
        (opVStar m n * opVStar m l) * (g (z (Sum.inr n)) * g (z (Sum.inr l)))))
      (gaussianVec (opCov m)) := hi1.add hi2
  rw [genErrorOP_def, hexp, integral_sub hi12 (hi3.const_mul 2), integral_add hi1 hi2,
    integral_const_mul,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun k _ =>
      (hint (Sum.inl i) (Sum.inl k)).const_mul (opV m i * opV m k)),
    integral_finsetSum _ (fun n _ => integrable_finsetSum _ fun l _ =>
      (hint (Sum.inr n) (Sum.inr l)).const_mul (opVStar m n * opVStar m l)),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun n _ =>
      (hint (Sum.inl i) (Sum.inr n)).const_mul (opV m i * opVStar m n))]
  simp_rw [integral_finsetSum _ (fun _ _ => (hint _ _).const_mul _), integral_const_mul,
    integral_eq_gaussI2 ((isValidOP_iff m).mp hm) hg]
  ring

/-- Reduction of `driftV g p m i` to pairwise `gaussI2` integrals over `2 × 2` submatrices. -/
theorem driftV_eq_sum_gaussI2 {K M : ℕ} {g : ℝ → ℝ} (hg : Measurable g) (p : SgdParams)
    {m : OrderParams K M} (hm : IsValidOP m) (i : Fin K)
    (hint : ∀ a : Fin K ⊕ Fin M,
      Integrable (fun z => g (z a) * g (z (Sum.inl i))) (gaussianVec (opCov m))) :
    driftV g p m i =
      p.ηv * ((∑ n : Fin M, opVStar m n *
          gaussI2 g ((opCov m).submatrix ![Sum.inr n, Sum.inl i] ![Sum.inr n, Sum.inl i])) -
        (∑ j : Fin K, opV m j *
          gaussI2 g ((opCov m).submatrix ![Sum.inl j, Sum.inl i] ![Sum.inl j, Sum.inl i]))) := by
  have hexp : (fun z : Fin K ⊕ Fin M → ℝ => fieldErr g m z * g (z (Sum.inl i))) = fun z =>
      (∑ j : Fin K, opV m j * (g (z (Sum.inl j)) * g (z (Sum.inl i)))) -
        (∑ n : Fin M, opVStar m n * (g (z (Sum.inr n)) * g (z (Sum.inl i)))) := by
    ext z
    simp only [fieldErr_def, sub_mul, Finset.sum_mul, mul_assoc]
  rw [driftV_def]
  dsimp only
  rw [hexp, integral_sub
      (integrable_finsetSum _ fun j _ => (hint (Sum.inl j)).const_mul (opV m j))
      (integrable_finsetSum _ fun n _ => (hint (Sum.inr n)).const_mul (opVStar m n)),
    integral_finsetSum _ (fun j _ => (hint (Sum.inl j)).const_mul (opV m j)),
    integral_finsetSum _ (fun n _ => (hint (Sum.inr n)).const_mul (opVStar m n))]
  simp_rw [integral_const_mul, integral_eq_gaussI2 ((isValidOP_iff m).mp hm) hg]
  ring

end CanonicalIntegrals

/-! ## 2. Sign, Heaviside, and Sigmoidal `erf` Closed Forms -/

section SignHeavisideErf

/-- Sign activation `signAct x = 1` for `x > 0` and `-1` for `x ≤ 0`. -/
def signAct (x : ℝ) : ℝ := if 0 < x then 1 else -1

/-- Defining equation of `signAct`. -/
theorem signAct_def (x : ℝ) : signAct x = if 0 < x then 1 else -1 := by rfl

/-- Heaviside step activation `heavisideAct x = 1` for `x > 0` and `0` for `x ≤ 0`. -/
def heavisideAct (x : ℝ) : ℝ := if 0 < x then 1 else 0

/-- Defining equation of `heavisideAct`. -/
theorem heavisideAct_def (x : ℝ) : heavisideAct x = if 0 < x then 1 else 0 := by rfl

/-- Sigmoidal activation `erfAct x = erf(x / √2) = 2 Φ(x) - 1`, where `Φ` is the standard normal
CDF. -/
def erfAct (x : ℝ) : ℝ := 2 * cdf (gaussianReal 0 1) x - 1

/-- Defining equation of `erfAct`. -/
theorem erfAct_def (x : ℝ) : erfAct x = 2 * cdf (gaussianReal 0 1) x - 1 := by rfl

/-- Closed-form `I₂` for `erfAct`:
`(2 / π) arcsin (C 0 1 / (√(1 + C 0 0) * √(1 + C 1 1)))`. -/
def erfI2 (C : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (2 / π) * arcsin (C 0 1 / (√(1 + C 0 0) * √(1 + C 1 1)))

/-- Defining equation of `erfI2`. -/
theorem erfI2_def (C : Matrix (Fin 2) (Fin 2) ℝ) :
    erfI2 C = (2 / π) * arcsin (C 0 1 / (√(1 + C 0 0) * √(1 + C 1 1))) := by rfl

/-- `|erfAct x| ≤ 1` for all `x : ℝ`. -/
theorem abs_erfAct_le_one (x : ℝ) : |erfAct x| ≤ 1 := by
  rw [erfAct_def, abs_le]
  constructor <;> linarith [cdf_nonneg (gaussianReal 0 1) x, cdf_le_one (gaussianReal 0 1) x]

/-- Probabilistic representation `erfAct x = 𝔼_{g ∼ 𝒩(0, 1)}[signAct (x - g)]`. -/
theorem erfAct_eq_integral_signAct (x : ℝ) :
    erfAct x = ∫ g : ℝ, signAct (x - g) ∂gaussianReal 0 1 := by
  have hpt : (fun g : ℝ => signAct (x - g)) =
      fun g => 2 * (Iio x).indicator (1 : ℝ → ℝ) g - 1 := by
    ext g
    simp only [signAct_def, indicator_apply, Pi.one_apply, mem_Iio, sub_pos]
    split_ifs <;> ring
  have hnull := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hind : Integrable (fun g : ℝ => 2 * (Iio x).indicator (1 : ℝ → ℝ) g) (gaussianReal 0 1) :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iio).const_mul 2
  rw [hpt, integral_sub hind (integrable_const 1), integral_const_mul,
    integral_indicator_one measurableSet_Iio,
    integral_const, probReal_univ, smul_eq_mul, mul_one,
    measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real, erfAct_def]

private lemma gaussianVec_fin2_eq_map_correlatedGaussian {C : Matrix (Fin 2) (Fin 2) ℝ}
    (hC : C.PosSemidef) (h0 : 0 < C 0 0) (h1 : 0 < C 1 1) :
    let ρ : ℝ := C 0 1 / √(C 0 0 * C 1 1)
    |ρ| ≤ 1 ∧ gaussianVec C = (correlatedGaussian ρ).map
      (fun p : ℝ × ℝ => ![√(C 0 0) * p.1, √(C 1 1) * p.2]) := by
  intro ρ
  have h10 : C 1 0 = C 0 1 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hC.isHermitian.eq 0) 1
  have hρ : |ρ| ≤ 1 := by
    have hq := hC.dotProduct_mulVec_nonneg ![-C 0 1, C 0 0]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, h10] at hq
    have hsq : C 0 1 ^ 2 ≤ C 0 0 * C 1 1 := by nlinarith
    have habs : |C 0 1| ≤ √(C 0 0 * C 1 1) := by
      rw [← sqrt_sq_eq_abs]
      exact sqrt_le_sqrt hsq
    rw [abs_div, abs_of_pos (sqrt_pos.mpr (mul_pos h0 h1)),
      div_le_one (sqrt_pos.mpr (mul_pos h0 h1))]
    exact habs
  have hρs : ρ ^ 2 + √(1 - ρ ^ 2) ^ 2 = 1 := by
    rw [sq_sqrt (by nlinarith [abs_le.mp hρ])]
    ring
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![√(C 0 0), 0; √(C 1 1) * ρ, √(C 1 1) * √(1 - ρ ^ 2)]
  have hAA1 : A * 1 * Aᵀ = C := by
    rw [Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [A, Matrix.mul_apply, Fin.sum_univ_two, mul_self_sqrt h0.le]
    · simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, ρ]
      change √(C 0 0) * (√(C 1 1) * (C 0 1 / √(C 0 0 * C 1 1))) + 0 * _ = C 0 1
      rw [zero_mul, add_zero, ← mul_assoc, ← sqrt_mul h0.le]
      exact mul_div_cancel₀ _ (sqrt_pos.mpr (mul_pos h0 h1)).ne'
    · simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, ρ]
      change √(C 1 1) * (C 0 1 / √(C 0 0 * C 1 1)) * √(C 0 0) + _ * 0 = C 1 0
      rw [mul_zero, add_zero, h10, mul_comm (√(C 1 1) * _), ← mul_assoc, ← sqrt_mul h0.le]
      exact mul_div_cancel₀ _ (sqrt_pos.mpr (mul_pos h0 h1)).ne'
    · simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      change √(C 1 1) * ρ * (√(C 1 1) * ρ) +
        √(C 1 1) * √(1 - ρ ^ 2) * (√(C 1 1) * √(1 - ρ ^ 2)) = C 1 1
      calc √(C 1 1) * ρ * (√(C 1 1) * ρ) + √(C 1 1) * √(1 - ρ ^ 2) * (√(C 1 1) * √(1 - ρ ^ 2))
          = √(C 1 1) ^ 2 * (ρ ^ 2 + √(1 - ρ ^ 2) ^ 2) := by ring
        _ = C 1 1 := by rw [hρs, mul_one, sq_sqrt h1.le]
  have h1vec : gaussianVec (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun g : ℝ × ℝ => ![g.1, g.2]) := by
    rw [gaussianVec_one,
      ← (measurePreserving_piFinTwo (fun _ : Fin 2 => gaussianReal 0 1)).symm.map_eq]
    rfl
  have hm_pair : Measurable (fun g : ℝ × ℝ => ![g.1, g.2]) :=
    measurable_pi_iff.mpr fun k => by fin_cases k <;> fun_prop
  have hm_scale : Measurable (fun p : ℝ × ℝ => ![√(C 0 0) * p.1, √(C 1 1) * p.2]) :=
    measurable_pi_iff.mpr fun k => by fin_cases k <;> fun_prop
  refine ⟨hρ, ?_⟩
  calc gaussianVec C
      = gaussianVec (A * 1 * Aᵀ) := by rw [hAA1]
    _ = ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
          ((fun x => A *ᵥ x) ∘ fun g : ℝ × ℝ => ![g.1, g.2]) := by
        rw [← gaussianVec_map Matrix.PosSemidef.one A, h1vec,
          Measure.map_map (by fun_prop) hm_pair]
    _ = (correlatedGaussian ρ).map (fun p : ℝ × ℝ => ![√(C 0 0) * p.1, √(C 1 1) * p.2]) := by
        rw [correlatedGaussian_def, Measure.map_map hm_scale (by fun_prop)]
        congr 1
        funext g
        ext k
        fin_cases k
        · simp [A, dotProduct, Fin.sum_univ_two]
        · simp [A, dotProduct, Fin.sum_univ_two]
          ring

private lemma measurable_signAct : Measurable signAct :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-- **Sheppard's formula for `signAct`:** for PSD `C` with positive diagonal entries,
`I₂(signAct, C) = (2 / π) arcsin (C 0 1 / √(C 0 0 * C 1 1))`. -/
theorem gaussI2_signAct {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.PosSemidef)
    (h0 : 0 < C 0 0) (h1 : 0 < C 1 1) :
    gaussI2 signAct C = (2 / π) * arcsin (C 0 1 / √(C 0 0 * C 1 1)) := by
  obtain ⟨hρ, hlaw⟩ := gaussianVec_fin2_eq_map_correlatedGaussian hC h0 h1
  have hm : Measurable (fun z : Fin 2 → ℝ => signAct (z 0) * signAct (z 1)) :=
    (measurable_signAct.comp (measurable_pi_apply (0 : Fin 2))).mul
      (measurable_signAct.comp (measurable_pi_apply (1 : Fin 2)))
  have hm_scale : Measurable (fun p : ℝ × ℝ => ![√(C 0 0) * p.1, √(C 1 1) * p.2]) :=
    measurable_pi_iff.mpr fun k => by fin_cases k <;> fun_prop
  rw [gaussI2_def, hlaw, integral_map hm_scale.aemeasurable hm.aestronglyMeasurable]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hscale : (fun p : ℝ × ℝ => signAct (√(C 0 0) * p.1) * signAct (√(C 1 1) * p.2)) =
      fun p => (if 0 < p.1 then (1 : ℝ) else -1) * (if 0 < p.2 then 1 else -1) := by
    ext p
    simp only [signAct_def, mul_pos_iff_of_pos_left (sqrt_pos.mpr h0),
      mul_pos_iff_of_pos_left (sqrt_pos.mpr h1)]
  rw [hscale, integral_correlatedGaussian_ite_pos_mul_ite_pos hρ, arccos_eq_pi_div_two_sub_arcsin]
  field_simp [pi_ne_zero]
  ring

/-- **Orthant probability for `heavisideAct`:** for PSD `C` with positive diagonal entries,
`J₂(heavisideAct, C) = 1 / 4 + (1 / (2 π)) arcsin (C 0 1 / √(C 0 0 * C 1 1))`. -/
theorem gaussJ2_heavisideAct {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.PosSemidef)
    (h0 : 0 < C 0 0) (h1 : 0 < C 1 1) :
    gaussJ2 heavisideAct C =
      (1 / 4 : ℝ) + (1 / (2 * π)) * arcsin (C 0 1 / √(C 0 0 * C 1 1)) := by
  obtain ⟨hρ, hlaw⟩ := gaussianVec_fin2_eq_map_correlatedGaussian hC h0 h1
  have hm_scale : Measurable (fun p : ℝ × ℝ => ![√(C 0 0) * p.1, √(C 1 1) * p.2]) :=
    measurable_pi_iff.mpr fun k => by fin_cases k <;> fun_prop
  have hsign0 : ∫ x, signAct x ∂gaussianReal 0 1 = 0 := by
    have h := integral_correlatedGaussian_ite_pos_mul_ite_pos (ρ := 0) (by norm_num)
    simp_rw [← signAct_def] at h
    rw [correlatedGaussian_zero, integral_prod_mul, arccos_zero] at h
    have hsq : (∫ x, signAct x ∂gaussianReal 0 1) ^ 2 = 0 := by
      rw [sq]
      convert h using 1
      field_simp [pi_ne_zero]
      ring
    exact sq_eq_zero_iff.mp hsq
  have hmarg (k : Fin 2) : ∫ z, signAct (z k) ∂gaussianVec C = 0 := by
    have hmk : Measurable (fun z : Fin 2 → ℝ => signAct (z k)) :=
      measurable_signAct.comp (measurable_pi_apply k)
    rw [hlaw, integral_map hm_scale.aemeasurable hmk.aestronglyMeasurable]
    fin_cases k
    · change ∫ p : ℝ × ℝ, signAct (√(C 0 0) * p.1) ∂correlatedGaussian _ = 0
      have hsc : (fun p : ℝ × ℝ => signAct (√(C 0 0) * p.1)) = fun p => signAct p.1 := by
        ext p
        simp only [signAct_def, mul_pos_iff_of_pos_left (sqrt_pos.mpr h0)]
      rw [hsc, ← integral_map measurable_fst.aemeasurable measurable_signAct.aestronglyMeasurable,
        correlatedGaussian_map_fst, hsign0]
    · change ∫ p : ℝ × ℝ, signAct (√(C 1 1) * p.2) ∂correlatedGaussian _ = 0
      have hsc : (fun p : ℝ × ℝ => signAct (√(C 1 1) * p.2)) = fun p => signAct p.2 := by
        ext p
        simp only [signAct_def, mul_pos_iff_of_pos_left (sqrt_pos.mpr h1)]
      rw [hsc, ← integral_map measurable_snd.aemeasurable measurable_signAct.aestronglyMeasurable,
        correlatedGaussian_map_snd hρ, hsign0]
  have hs1 (x : ℝ) : |signAct x| ≤ 1 := by
    rw [signAct_def]
    split_ifs <;> norm_num
  have hi (k : Fin 2) : Integrable (fun z : Fin 2 → ℝ => signAct (z k)) (gaussianVec C) :=
    Integrable.of_bound (measurable_signAct.comp (measurable_pi_apply k)).aestronglyMeasurable 1
      (ae_of_all _ fun z => hs1 (z k))
  have hm01 : Measurable (fun z : Fin 2 → ℝ => signAct (z 0) * signAct (z 1)) :=
    (measurable_signAct.comp (measurable_pi_apply (0 : Fin 2))).mul
      (measurable_signAct.comp (measurable_pi_apply (1 : Fin 2)))
  have hi01 : Integrable (fun z : Fin 2 → ℝ => signAct (z 0) * signAct (z 1)) (gaussianVec C) :=
    Integrable.of_bound hm01.aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hs1 _) (hs1 _) (abs_nonneg _) zero_le_one).trans (by norm_num))
  have hfun : (fun z : Fin 2 → ℝ => heavisideAct (z 0) * heavisideAct (z 1)) = fun z =>
      (1 / 4 : ℝ) * (1 + signAct (z 0) + signAct (z 1) + signAct (z 0) * signAct (z 1)) := by
    ext z
    simp only [heavisideAct_def, signAct_def]
    split_ifs <;> ring
  have hi0' : Integrable (fun z : Fin 2 → ℝ => 1 + signAct (z 0)) (gaussianVec C) :=
    (integrable_const 1).add (hi 0)
  have hi01' : Integrable (fun z : Fin 2 → ℝ => 1 + signAct (z 0) + signAct (z 1))
      (gaussianVec C) := hi0'.add (hi 1)
  rw [gaussJ2_def, hfun, integral_const_mul, integral_add hi01' hi01, integral_add hi0' (hi 1),
    integral_add (integrable_const 1) (hi 0), integral_const, probReal_univ, smul_eq_mul, mul_one,
    hmarg 0, hmarg 1, ← gaussI2_def, gaussI2_signAct hC h0 h1]
  ring

/-- Exact closed form of `I₂` for `erfAct` on every PSD `2 × 2` matrix `C`, via
`erfAct x = 𝔼[signAct (x - G)]` and Sheppard's formula on `C + 1`. -/
theorem gaussI2_erfAct {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.PosSemidef) :
    gaussI2 erfAct C = erfI2 C := by
  have hprod_eval (z : Fin 2 → ℝ) : erfAct (z 0) * erfAct (z 1) =
      ∫ g : Fin 2 → ℝ, signAct (z 0 - g 0) * signAct (z 1 - g 1)
        ∂gaussianVec (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [erfAct_eq_integral_signAct, erfAct_eq_integral_signAct, gaussianVec_one]
    have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin 2 => gaussianReal 0 1)
      (f := fun i x => signAct (z i - x))
    simpa [Fin.prod_univ_two] using h.symm
  have hprod_int : Integrable (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      signAct (p.1 0 - p.2 0) * signAct (p.1 1 - p.2 1))
      ((gaussianVec C).prod (gaussianVec (1 : Matrix (Fin 2) (Fin 2) ℝ))) :=
    Integrable.of_bound
      (((measurable_signAct.comp ((measurable_pi_apply 0).comp measurable_fst |>.sub
          ((measurable_pi_apply 0).comp measurable_snd))).mul
        (measurable_signAct.comp ((measurable_pi_apply 1).comp measurable_fst |>.sub
          ((measurable_pi_apply 1).comp measurable_snd)))).aestronglyMeasurable) 1
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul, signAct_def, signAct_def]
        split_ifs <;> norm_num)
  have hneg1 : (gaussianVec (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (fun g => -g) =
      gaussianVec (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h := gaussianVec_map (S := (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.PosSemidef.one
      (-1 : Matrix (Fin 2) (Fin 2) ℝ)
    simpa [show (fun g : Fin 2 → ℝ => (-1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ g) = fun g => -g by
      funext g
      ext k
      simp [Matrix.neg_mulVec, Matrix.one_mulVec]] using h
  have hsub_law : ((gaussianVec C).prod (gaussianVec (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun p => p.1 - p.2) = gaussianVec (C + 1) := by
    have hprod_neg : ((gaussianVec C).prod (gaussianVec (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
        (Prod.map id Neg.neg) =
        (gaussianVec C).prod (gaussianVec (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [← Measure.map_prod_map _ _ measurable_id measurable_neg, Measure.map_id, hneg1]
    calc ((gaussianVec C).prod (gaussianVec (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
            (fun p => p.1 - p.2)
        = (((gaussianVec C).prod (gaussianVec (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
            (Prod.map id Neg.neg)).map (fun p => p.1 + p.2) := by
          rw [Measure.map_map (by fun_prop) (measurable_id.prodMap measurable_neg)]
          congr 1
      _ = ((gaussianVec C).prod (gaussianVec (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
            (fun p => p.1 + p.2) := by rw [hprod_neg]
      _ = gaussianVec (C + 1) := gaussianVec_add hC Matrix.PosSemidef.one
  have hm01 : Measurable (fun w : Fin 2 → ℝ => signAct (w 0) * signAct (w 1)) :=
    (measurable_signAct.comp (measurable_pi_apply (0 : Fin 2))).mul
      (measurable_signAct.comp (measurable_pi_apply (1 : Fin 2)))
  rw [gaussI2_def, integral_congr_ae (ae_of_all _ hprod_eval), ← integral_prod _ hprod_int]
  change ∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ),
    signAct ((p.1 - p.2) 0) * signAct ((p.1 - p.2) 1) ∂_ = erfI2 C
  rw [← integral_map (f := fun w : Fin 2 → ℝ => signAct (w 0) * signAct (w 1)) (by fun_prop)
      hm01.aestronglyMeasurable,
    hsub_law, ← gaussI2_def,
    gaussI2_signAct (hC.add Matrix.PosSemidef.one)
      (by simpa using add_pos_of_nonneg_of_pos (hC.diag_nonneg (i := 0)) one_pos)
      (by simpa using add_pos_of_nonneg_of_pos (hC.diag_nonneg (i := 1)) one_pos),
    erfI2_def]
  simp only [Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    add_zero, add_comm (C 0 0) 1, add_comm (C 1 1) 1,
    sqrt_mul (by linarith [hC.diag_nonneg (i := 0)] : 0 ≤ 1 + C 0 0)]

private lemma measurable_erfAct : Measurable erfAct :=
  (measurable_const.mul (continuous_cdf_gaussianReal 0 one_ne_zero).measurable).sub
    measurable_const

private lemma integrable_erfAct_mul_gaussianVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (a b : ι) :
    Integrable (fun z : ι → ℝ => erfAct (z a) * erfAct (z b)) (gaussianVec C) :=
  Integrable.of_bound
    ((measurable_erfAct.comp (measurable_pi_apply a)).mul
      (measurable_erfAct.comp (measurable_pi_apply b))).aestronglyMeasurable 1
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (abs_erfAct_le_one _) (abs_erfAct_le_one _)
        (abs_nonneg _) zero_le_one).trans (by norm_num))

/-- Exact closed-form generalization error for `erfAct` on every valid (PSD) order parameter `m`. -/
theorem genErrorOP_erfAct {K M : ℕ} {m : OrderParams K M} (hm : IsValidOP m) :
    genErrorOP erfAct m =
      (1 / π) * (∑ i : Fin K, ∑ k : Fin K, opV m i * opV m k *
          arcsin (opQ m i k / (√(1 + opQ m i i) * √(1 + opQ m k k)))) +
      (1 / π) * (∑ n : Fin M, ∑ l : Fin M, opVStar m n * opVStar m l *
          arcsin (opT m n l / (√(1 + opT m n n) * √(1 + opT m l l)))) -
      (2 / π) * (∑ i : Fin K, ∑ n : Fin M, opV m i * opVStar m n *
          arcsin (opR m i n / (√(1 + opQ m i i) * √(1 + opT m n n)))) := by
  rw [genErrorOP_eq_sum_gaussI2 measurable_erfAct hm
    (fun a b => integrable_erfAct_mul_gaussianVec (opCov m) a b)]
  have h2 (a b : Fin K ⊕ Fin M) :
      gaussI2 erfAct ((opCov m).submatrix ![a, b] ![a, b]) =
        (2 / π) * arcsin (opCov m a b / (√(1 + opCov m a a) * √(1 + opCov m b b))) := by
    rw [gaussI2_erfAct (((isValidOP_iff m).mp hm).submatrix ![a, b]), erfI2_def]
    rfl
  simp_rw [h2]
  simp only [opCov_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₂, Finset.mul_sum]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Exact closed-form second-layer drift `driftV` for `erfAct` on every valid order parameter
`m`. -/
theorem driftV_erfAct {K M : ℕ} (p : SgdParams) {m : OrderParams K M} (hm : IsValidOP m)
    (i : Fin K) :
    driftV erfAct p m i =
      p.ηv * (2 / π) *
        ((∑ n : Fin M, opVStar m n *
            arcsin (opR m i n / (√(1 + opQ m i i) * √(1 + opT m n n)))) -
         (∑ j : Fin K, opV m j *
            arcsin (opQ m i j / (√(1 + opQ m i i) * √(1 + opQ m j j))))) := by
  rw [driftV_eq_sum_gaussI2 measurable_erfAct p hm i
    (fun a => integrable_erfAct_mul_gaussianVec (opCov m) a (Sum.inl i))]
  have h2 (a : Fin K ⊕ Fin M) :
      gaussI2 erfAct ((opCov m).submatrix ![a, Sum.inl i] ![a, Sum.inl i]) =
        (2 / π) * arcsin (opCov m a (Sum.inl i) /
          (√(1 + opCov m a a) * √(1 + opCov m (Sum.inl i) (Sum.inl i)))) := by
    rw [gaussI2_erfAct (((isValidOP_iff m).mp hm).submatrix ![a, Sum.inl i]), erfI2_def]
    rfl
  simp_rw [h2]
  simp only [opCov_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply]
  have hQ : ∑ j : Fin K, opV m j * ((2 / π) *
      arcsin (opQ m j i / (√(1 + opQ m j j) * √(1 + opQ m i i)))) =
      (2 / π) * ∑ j : Fin K, opV m j *
        arcsin (opQ m i j / (√(1 + opQ m i i) * √(1 + opQ m j j))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hm.opQ_symm j i, mul_comm (√(1 + opQ m j j))]
    ring
  have hR : ∑ n : Fin M, opVStar m n * ((2 / π) *
      arcsin (opR m i n / (√(1 + opT m n n) * √(1 + opQ m i i)))) =
      (2 / π) * ∑ n : Fin M, opVStar m n *
        arcsin (opR m i n / (√(1 + opQ m i i) * √(1 + opT m n n))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_comm (√(1 + opT m n n))]
    ring
  rw [hR, hQ]
  ring

/-- Non-vacuity witness: at `K = M = 1` with `m = (0, 1, 1, 1, 1)`, `p = ⟨1, 1, 0⟩`, and `C = I₂`,
the closed-form integrals evaluate concretely to `genErrorOP erfAct m = 1 / 3`,
`driftV erfAct p m 0 = -(1 / 3)`, `gaussI2 signAct 1 = 0`, and
`gaussJ2 heavisideAct 1 = 1 / 4`. -/
private example :
    let m : OrderParams 1 1 := mkOrderParams 0 1 1 (fun _ => 1) (fun _ => 1)
    let p : SgdParams := ⟨1, 1, 0⟩
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    genErrorOP erfAct m = 1 / 3 ∧ driftV erfAct p m 0 = -(1 / 3) ∧
      gaussI2 signAct I2 = 0 ∧ gaussJ2 heavisideAct I2 = 1 / 4 := by
  intro m p I2
  have hm : IsValidOP m := by
    rw [isValidOP_iff, opCov_def, opQ_mk, opR_mk, opT_mk, transpose_zero, Matrix.fromBlocks_one]
    exact Matrix.PosSemidef.one
  have h1 : (I2 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := Matrix.PosSemidef.one
  have harcsin : arcsin (1 / 2) = π / 6 := by
    rw [← sin_pi_div_six, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [genErrorOP_erfAct hm]
    simp only [m, opQ_mk, opR_mk, opT_mk, opV_mk, opVStar_mk, Fin.sum_univ_one, Matrix.zero_apply,
      Matrix.one_apply_eq, one_mul, zero_div, arcsin_zero, mul_zero, sub_zero]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), harcsin]
    field_simp [pi_ne_zero]
    ring
  · rw [driftV_erfAct p hm]
    simp only [m, p, opQ_mk, opR_mk, opT_mk, opV_mk, opVStar_mk, Fin.sum_univ_one,
      Matrix.zero_apply, Matrix.one_apply_eq, one_mul, zero_div, arcsin_zero, mul_zero, zero_sub]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), harcsin]
    field_simp [pi_ne_zero]
    ring
  · rw [gaussI2_signAct h1 (by simp [I2]) (by simp [I2])]
    simp [I2]
  · rw [gaussJ2_heavisideAct h1 (by simp [I2]) (by simp [I2])]
    simp [I2]

end SignHeavisideErf

end Cslib.MachineLearning.OnlineSGD
