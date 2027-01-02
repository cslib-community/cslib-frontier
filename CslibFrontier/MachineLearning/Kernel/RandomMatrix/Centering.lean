/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.Kernel.RandomMatrix.Basic
public import CslibFrontier.Probability.RandomMatrix.StieltjesConcentration
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonlinear Kernel Random Matrices: Centering Stability, `charpolyEsd`, and Unrenormalized RBF

Probabilistic centering-transfer bounds, characteristic-polynomial empirical spectral measures for
(possibly non-symmetric) one- and two-sided centered matrices, and deterministic collapse bounds for
unrenormalized Gaussian RBF kernel matrices, building on
`CslibFrontier.MachineLearning.Kernel.RandomMatrix.Basic` and following [ElKaroui2010] (background
framing only; no specific theorem number or locator claimed):

1. **Probabilistic centering transfer and affine-kernel collapse**: in-probability and almost-sure
   `L²` operator-norm transfer for `centeredMat a b M = H^a M H^b`
   (`l2_opNorm_centeredMat_sub_in_prob`, `l2_opNorm_centeredMat_sub_ae`), plus the algebraic
   annihilation of the rank-one all-ones term in affine-plus-rank-one linearizations under one- or
   two-sided centering (`centeredMat_add_onesMat_add_smul_one`).
2. **Real-root empirical spectral measure (`charpolyEsd`)**: averages Dirac masses over
   `A.charpoly.roots` with algebraic multiplicity, agrees with the eigenvalue Dirac average on real
   symmetric matrices (`charpolyEsd_eq_dirac_sum_eigenvalues`), is invariant across one- and
   two-sided centering (`charpolyEsd_centeredMat_eq`), and bridges directly to
   `Cslib.Probability.RandomMatrix.empiricalStieltjes`
   (`stieltjes_charpolyEsd_eq_empiricalStieltjes`, `stieltjes_charpolyEsd_centeredMat_eq`,
   `norm_stieltjes_charpolyEsd_centeredMat_le`).
3. **Unrenormalized Gaussian RBF kernel matrix**: `unnormRbfKernelMat` (`exp(-‖x_i - x_j‖₂²)`) is
   real symmetric and satisfies the deterministic collapse bound
   `‖unnormRbfKernelMat x - 1‖ ≤ n * exp(-t)` whenever all distinct pairs have squared distance at
   least `t` (`l2_opNorm_unnormRbfKernelMat_sub_one_le`).

## Main definitions

* `Cslib.MachineLearning.Kernel.RandomMatrix.charpolyEsd`: real-root empirical spectral measure
  formed from `A.charpoly.roots`.
* `Cslib.MachineLearning.Kernel.RandomMatrix.unnormRbfKernelMat`: unrenormalized Gaussian RBF
  kernel matrix `M_{ij} = exp(-∑_a (x_i a - x_j a)²)`.

## Main results

* `Cslib.MachineLearning.Kernel.RandomMatrix.l2_opNorm_centeredMat_sub_in_prob`,
  `Cslib.MachineLearning.Kernel.RandomMatrix.l2_opNorm_centeredMat_sub_ae`,
  `Cslib.MachineLearning.Kernel.RandomMatrix.centeredMat_add_onesMat_add_smul_one`: probabilistic
  operator-norm contractivity and rank-one annihilation under centering.
* `Cslib.MachineLearning.Kernel.RandomMatrix.charpolyEsd_eq_dirac_sum_eigenvalues`,
  `Cslib.MachineLearning.Kernel.RandomMatrix.isProbabilityMeasure_charpolyEsd`,
  `Cslib.MachineLearning.Kernel.RandomMatrix.charpolyEsd_centeredMat_eq`,
  `Cslib.MachineLearning.Kernel.RandomMatrix.stieltjes_charpolyEsd_centeredMat_eq`,
  `Cslib.MachineLearning.Kernel.RandomMatrix.norm_stieltjes_charpolyEsd_centeredMat_le`:
  spectral-measure invariance and Stieltjes-transform bridge for centered matrices.
* `Cslib.MachineLearning.Kernel.RandomMatrix.l2_opNorm_unnormRbfKernelMat_sub_one_le`:
  deterministic operator-norm collapse bound for `unnormRbfKernelMat`.

## References

* [N. El Karoui, *The spectrum of kernel random matrices*][ElKaroui2010]
-/

public noncomputable section

namespace Cslib.MachineLearning.Kernel.RandomMatrix

open Filter MeasureTheory Matrix Finset
open scoped BigOperators ENNReal Matrix.Norms.L2Operator NNReal Topology

/-! ### Part 1: Probabilistic centering transfer and affine-kernel collapse -/

section CenteringTransfer

/-- In-probability `L²` operator-norm transfer under one- or two-sided centering: if
`‖M_k - K_k‖ → 0` in probability under a finite measure `P`, then
`‖centeredMat a b (M_k) - centeredMat a b (K_k)‖ → 0` in probability for all `a, b : ℕ`. No
measurability of `M_k, K_k` is assumed, so `P.real` denotes outer measure. -/
theorem l2_opNorm_centeredMat_sub_in_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {d : ℕ → ℕ} (a b : ℕ)
    {M K : ∀ k, Ω → Matrix (Fin (d k)) (Fin (d k)) ℝ}
    (h : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k => P.real {ω | ε ≤ ‖M k ω - K k ω‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k => P.real {ω | ε ≤ ‖centeredMat a b (M k ω) - centeredMat a b (K k ω)‖})
        atTop (𝓝 0) :=
  fun ε hε =>
    squeeze_zero (fun _ => measureReal_nonneg)
      (fun k => measureReal_mono fun ω hω =>
        le_trans hω (l2_opNorm_centeredMat_sub_le a b (M k ω) (K k ω)))
      (h ε hε)

/-- Almost-sure `L²` operator-norm transfer under one- or two-sided centering: if `‖M_k - K_k‖ → 0`
`P`-a.s., then `‖centeredMat a b (M_k) - centeredMat a b (K_k)‖ → 0` `P`-a.s. for all `a, b : ℕ`.
-/
theorem l2_opNorm_centeredMat_sub_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ → ℕ} (a b : ℕ)
    {M K : ∀ k, Ω → Matrix (Fin (d k)) (Fin (d k)) ℝ}
    (h : ∀ᵐ ω ∂P, Tendsto (fun k => ‖M k ω - K k ω‖) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun k => ‖centeredMat a b (M k ω) - centeredMat a b (K k ω)‖) atTop (𝓝 0) := by
  filter_upwards [h] with ω hω
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun k => l2_opNorm_centeredMat_sub_le a b (M k ω) (K k ω)) hω

/-- Centering any affine-plus-rank-one matrix `α • onesMat n + β • G + γ • 1` on either side
(`1 ≤ a ∨ 1 ≤ b`) annihilates the `onesMat n` term and collapses the identity term to
`γ • centeringMat n`. -/
theorem centeredMat_add_onesMat_add_smul_one {n a b : ℕ} (hab : 1 ≤ a ∨ 1 ≤ b)
    (α β γ : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) :
    centeredMat a b (α • onesMat n + β • G + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      β • centeredMat a b G + γ • centeringMat n := by
  have hones : centeringMat n ^ a * onesMat n * centeringMat n ^ b = 0 := by
    rcases hab with ha | hb
    · rw [centeringMat_pow_eq n ha, centeringMat_mul_onesMat, Matrix.zero_mul]
    · rw [centeringMat_pow_eq n hb, Matrix.mul_assoc, onesMat_mul_centeringMat, Matrix.mul_zero]
  have hone : centeringMat n ^ a * (1 : Matrix (Fin n) (Fin n) ℝ) * centeringMat n ^ b =
      centeringMat n := by
    rw [Matrix.mul_one, ← pow_add, centeringMat_pow_eq n (by omega)]
  simp only [centeredMat_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, hones, hone, smul_zero, zero_add]

end CenteringTransfer

/-! ### Part 2: Characteristic-polynomial empirical spectral measure and Stieltjes bridge -/

section CharpolyEsd

/-- Real-root empirical spectral measure of a (possibly non-symmetric) `n × n` real matrix `A`,
formed by averaging Dirac masses over `A.charpoly.roots` counted with algebraic multiplicity.
Intended for `0 < n` and real-splitting `A.charpoly` (where it is a probability measure); at
`n = 0` it returns the zero measure, and when `A.charpoly` has non-real roots it is a
sub-probability measure of total mass `A.charpoly.roots.card / n`. -/
def charpolyEsd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • (A.charpoly.roots.map Measure.dirac).sum

theorem charpolyEsd_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    charpolyEsd A = (n : ℝ≥0∞)⁻¹ • (A.charpoly.roots.map Measure.dirac).sum := by
  rw [charpolyEsd]

private theorem sum_map_dirac_univ (s : Multiset ℝ) :
    (s.map Measure.dirac).sum Set.univ = (s.card : ℝ≥0∞) := by
  induction s using Multiset.induction_on with
  | zero => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, FunLike.coe_add, Pi.add_apply, ih]
    simp [add_comm]

/-- For every real symmetric matrix `A`, `charpolyEsd A` equals the uniform average of Dirac masses
at `hA.eigenvalues`. -/
theorem charpolyEsd_eq_dirac_sum_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    charpolyEsd A = (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac (hA.eigenvalues i) := by
  rw [charpolyEsd_def]
  congr 1
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  simp only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]
  rfl

/-- `charpolyEsd A` is a probability measure whenever `0 < n` and `A.charpoly` has `n` real roots
counted with algebraic multiplicity. -/
theorem isProbabilityMeasure_charpolyEsd {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hcard : A.charpoly.roots.card = n) :
    IsProbabilityMeasure (charpolyEsd A) := by
  refine ⟨?_⟩
  rw [charpolyEsd_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, sum_map_dirac_univ, hcard,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)]

/-- Characteristic-polynomial ESD invariance across one- and two-sided centering: whenever
`1 ≤ a ∨ 1 ≤ b`, `charpolyEsd (centeredMat a b M) = charpolyEsd (centeredMat 1 1 M)` for every
real matrix `M` (without assuming `M` is symmetric). -/
theorem charpolyEsd_centeredMat_eq {n a b : ℕ} (hab : 1 ≤ a ∨ 1 ≤ b)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    charpolyEsd (centeredMat a b M) = charpolyEsd (centeredMat 1 1 M) := by
  simp only [charpolyEsd_def, charpoly_centeredMat_eq hab M]

/-- For `0 < n`, every real symmetric `M`, and all `a, b : ℕ` (including non-symmetric one-sided
centering), `charpolyEsd (centeredMat a b M)` is a probability measure. -/
theorem isProbabilityMeasure_charpolyEsd_centeredMat {n : ℕ} (hn : 0 < n) (a b : ℕ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    IsProbabilityMeasure (charpolyEsd (centeredMat a b M)) :=
  isProbabilityMeasure_charpolyEsd hn (splits_charpoly_centeredMat a b hM).2

/-- Bochner integration against `charpolyEsd A` for a real symmetric matrix `A` is the empirical
average over `hA.eigenvalues`. -/
theorem integral_charpolyEsd_eq_avg_eigenvalues {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (f : ℝ → E) :
    ∫ x, f x ∂(charpolyEsd A) = (n : ℝ)⁻¹ • ∑ i : Fin n, f (hA.eigenvalues i) := by
  rw [charpolyEsd_eq_dirac_sum_eigenvalues hA, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast,
    MeasureTheory.integral_finsetSum_measure fun _ _ => integrable_dirac eNorm_lt_top]
  simp [integral_dirac]

/-- The Cauchy-kernel integral against `charpolyEsd A` of a real symmetric matrix agrees with
`Cslib.Probability.RandomMatrix.empiricalStieltjes hA.eigenvalues`. -/
theorem stieltjes_charpolyEsd_eq_empiricalStieltjes {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (z : ℂ) :
    ∫ x, ((x : ℂ) - z)⁻¹ ∂(charpolyEsd A) =
      Cslib.Probability.RandomMatrix.empiricalStieltjes hA.eigenvalues z := by
  rw [integral_charpolyEsd_eq_avg_eigenvalues hA,
    Cslib.Probability.RandomMatrix.empiricalStieltjes, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast]

/-- For any real symmetric `M` and one- or two-sided centering (`1 ≤ a ∨ 1 ≤ b`), the Stieltjes
integral of `charpolyEsd (centeredMat a b M)` coincides with the empirical Stieltjes transform of
the symmetric double-centered matrix `centeredMat 1 1 M`. -/
theorem stieltjes_charpolyEsd_centeredMat_eq {n a b : ℕ} (hab : 1 ≤ a ∨ 1 ≤ b)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (z : ℂ) :
    ∫ x, ((x : ℂ) - z)⁻¹ ∂(charpolyEsd (centeredMat a b M)) =
      Cslib.Probability.RandomMatrix.empiricalStieltjes
        (isHermitian_centeredMat 1 hM).eigenvalues z := by
  rw [charpolyEsd_centeredMat_eq hab M,
    stieltjes_charpolyEsd_eq_empiricalStieltjes (isHermitian_centeredMat 1 hM) z]

/-- Upper-half-plane Stieltjes bound `‖∫ (x - z)⁻¹ d charpolyEsd(H^a M H^b)‖ ≤ z.im⁻¹` for any
real symmetric `M` and all `a, b : ℕ`. -/
theorem norm_stieltjes_charpolyEsd_centeredMat_le {n : ℕ} (a b : ℕ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    ‖∫ x, ((x : ℂ) - z)⁻¹ ∂(charpolyEsd (centeredMat a b M))‖ ≤ z.im⁻¹ := by
  by_cases hab : 1 ≤ a ∨ 1 ≤ b
  · rw [stieltjes_charpolyEsd_centeredMat_eq hab hM z]
    exact Cslib.Probability.RandomMatrix.norm_empiricalStieltjes_le _ hz
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    rw [centeredMat_zero_zero, stieltjes_charpolyEsd_eq_empiricalStieltjes hM z]
    exact Cslib.Probability.RandomMatrix.norm_empiricalStieltjes_le _ hz

end CharpolyEsd

/-! ### Part 3: Unrenormalized Gaussian RBF kernel matrix -/

section UnnormRbf

/-- Unrenormalized `n × n` Gaussian RBF kernel matrix `M_{ij} = exp(-‖x_i - x_j‖₂²)`. At `p = 0`,
every squared distance is `0` and `unnormRbfKernelMat x = onesMat n`. -/
def unnormRbfKernelMat {n p : ℕ} (x : Fin n → Fin p → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Real.exp (-(∑ a : Fin p, (x i a - x j a) ^ 2))

@[simp]
theorem unnormRbfKernelMat_apply {n p : ℕ} (x : Fin n → Fin p → ℝ) (i j : Fin n) :
    unnormRbfKernelMat x i j = Real.exp (-(∑ a : Fin p, (x i a - x j a) ^ 2)) := by
  rw [unnormRbfKernelMat, Matrix.of_apply]

theorem isHermitian_unnormRbfKernelMat {n p : ℕ} (x : Fin n → Fin p → ℝ) :
    (unnormRbfKernelMat x).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, unnormRbfKernelMat_apply, star_trivial]
  congr 2
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Deterministic `L²` operator-norm collapse bound for `unnormRbfKernelMat x - 1`: if every
distinct pair satisfies `t ≤ ∑ a, (x i a - x j a) ^ 2`, then
`‖unnormRbfKernelMat x - 1‖ ≤ n * exp(-t)`. -/
theorem l2_opNorm_unnormRbfKernelMat_sub_one_le {n p : ℕ} {x : Fin n → Fin p → ℝ} {t : ℝ}
    (ht : ∀ i j : Fin n, i ≠ j → t ≤ ∑ a : Fin p, (x i a - x j a) ^ 2) :
    ‖unnormRbfKernelMat x - 1‖ ≤ (n : ℝ) * Real.exp (-t) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  have h := Matrix.opNorm_toEuclideanCLM_le_of_abs_entry
    (E := unnormRbfKernelMat x - 1) (b := Real.exp (-t)) fun i j => by
      by_cases hij : i = j
      · subst hij
        simp [Real.exp_nonneg]
      · simp only [Matrix.sub_apply, unnormRbfKernelMat_apply, Matrix.one_apply_ne hij,
          sub_zero, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (neg_le_neg (ht i j hij))
  rwa [Fintype.card_fin] at h

end UnnormRbf

/-! ### Non-vacuity witness -/

private example :
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let x : Fin 2 → Fin 2 → ℝ := fun i => Pi.single i 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := unnormRbfKernelMat x
    ¬ (centeredMat 1 0 D).IsHermitian ∧
      IsProbabilityMeasure (charpolyEsd (centeredMat 1 0 D)) ∧
      M.IsHermitian ∧
      ‖M - 1‖ ≤ (2 : ℝ) * Real.exp (-2) := by
  intro D x M
  have hD : D.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D]
  have hnonsym : ¬ (centeredMat 1 0 D).IsHermitian := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp only [centeredMat_def, pow_one, pow_zero, Matrix.mul_one, Matrix.conjTranspose_apply,
      star_trivial, Matrix.mul_apply, centeringMat_def, Matrix.sub_apply, Matrix.smul_apply,
      onesMat_apply, smul_eq_mul, Fin.sum_univ_two, D, Matrix.diagonal_apply] at h01
    norm_num at h01
  have hdist : ∀ i j : Fin 2, i ≠ j → (2 : ℝ) ≤ ∑ a : Fin 2, (x i a - x j a) ^ 2 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x, Fin.sum_univ_two] <;> norm_num
  exact ⟨hnonsym, isProbabilityMeasure_charpolyEsd_centeredMat (by omega) 1 0 hD,
    isHermitian_unnormRbfKernelMat x, l2_opNorm_unnormRbfKernelMat_sub_one_le hdist⟩

end Cslib.MachineLearning.Kernel.RandomMatrix
