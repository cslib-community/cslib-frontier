/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.Kernel.RandomMatrix.DistanceKernel
public import Mathlib.Analysis.Calculus.Deriv.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyInterlacing
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonlinear Kernel Random Matrices: Rough-Kernel First-Order Linearization

Deterministic finite-`(n, p)` first-order linearization, diagonal-removal stability, low-rank
transference, centering cancellation, and Weyl eigenvalue perturbation bounds for rough
(non-smooth) kernel matrices whose entrywise nonlinearity `f` is only locally differentiable at
the concentration center (without `C³` regularity or second derivatives), following [ElKaroui2010]
(background framing only; no specific theorem number or locator claimed).

## Scope

Deterministic layer building on `CslibFrontier.MachineLearning.Kernel.RandomMatrix.Basic` and
`DistanceKernel` (probabilistic concentration tails and limiting ESDs are out of scope):

1. **Definitions**: `kernelMat`, `roughLinearMat`, and `roughAffineMat`.
2. **Diagonal removal & rank-1 transference**: `kernelMat_eq_zeroDiag_add_smul_one`,
   `eigenvalues_kernelMat_sub_shift_le`, `exists_delta_diagonal_removal_of_continuousAt`,
   `rank_roughLinearMat_sub_roughAffineMat_le_one`, and `centeredMat_roughLinearMat_eq`.
3. **First-order Frobenius & centered operator-norm bounds**:
   `trace_sq_kernelMatZeroDiag_sub_roughLinearMat_le`,
   `l2_opNorm_centeredMat_roughKernel_sub_affine_le`, and
   `exists_delta_rough_linearization_of_differentiableAt`.
4. **Rough Euclidean-distance kernel reduction**:
   `rank_roughDistLinear_sub_distBulkMat_le_two`, `centeredMat_distKernelMat_sub_distBulkMat_eq`,
   and `abs_eigenvalues_centeredMat_distKernelMat_sub_distBulkMat_le`.

## References

* [N. El Karoui, *The spectrum of kernel random matrices*][ElKaroui2010]
-/

public noncomputable section

namespace Cslib.MachineLearning.Kernel.RandomMatrix

open Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder

/-! ### Part 1: Full-diagonal kernel matrices and first-order rough linearizers -/

section Definitions

/-- Full-diagonal `n × n` kernel matrix `A_{ij} = F (x i) (x j)`. -/
def kernelMat {α : Type*} {n : ℕ} (F : α → α → ℝ) (x : Fin n → α) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => F (x i) (x j)

/-- Zero-diagonal first-order linearizer of `f ∘ g` around center `a`:
`L_{ij} = f a + deriv f a * (g (x i) (x j) - a)` for `i ≠ j` and `0` on the diagonal. -/
def roughLinearMat {α : Type*} {n : ℕ} (f : ℝ → ℝ) (a : ℝ) (g : α → α → ℝ) (x : Fin n → α) :
    Matrix (Fin n) (Fin n) ℝ :=
  kernelMatZeroDiag (fun u v => f a + deriv f a * (g u v - a)) x

/-- Affine-in-base-kernel target matrix
`B = (a * deriv f a - f a) • I_n + deriv f a • kernelMatZeroDiag g x`. -/
def roughAffineMat {α : Type*} {n : ℕ} (f : ℝ → ℝ) (a : ℝ) (g : α → α → ℝ) (x : Fin n → α) :
    Matrix (Fin n) (Fin n) ℝ :=
  (a * deriv f a - f a) • (1 : Matrix (Fin n) (Fin n) ℝ) +
    deriv f a • kernelMatZeroDiag g x

@[simp]
theorem kernelMat_apply {α : Type*} {n : ℕ} (F : α → α → ℝ) (x : Fin n → α) (i j : Fin n) :
    kernelMat F x i j = F (x i) (x j) := by
  rw [kernelMat, Matrix.of_apply]

@[simp]
theorem roughLinearMat_apply {α : Type*} {n : ℕ} (f : ℝ → ℝ) (a : ℝ) (g : α → α → ℝ)
    (x : Fin n → α) (i j : Fin n) :
    roughLinearMat f a g x i j =
      if i = j then 0 else f a + deriv f a * (g (x i) (x j) - a) := by
  rw [roughLinearMat, kernelMatZeroDiag_apply]

theorem roughAffineMat_def {α : Type*} {n : ℕ} (f : ℝ → ℝ) (a : ℝ) (g : α → α → ℝ)
    (x : Fin n → α) :
    roughAffineMat f a g x =
      (a * deriv f a - f a) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        deriv f a • kernelMatZeroDiag g x := by
  rw [roughAffineMat]

theorem isHermitian_kernelMat {α : Type*} {n : ℕ} {F : α → α → ℝ}
    (hF : ∀ u v, F u v = F v u) (x : Fin n → α) : (kernelMat F x).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, kernelMat_apply, star_trivial]
  exact hF (x j) (x i)

theorem isHermitian_roughLinearMat {α : Type*} {n : ℕ} (f : ℝ → ℝ) (a : ℝ) {g : α → α → ℝ}
    (hgsym : ∀ u v, g u v = g v u) (x : Fin n → α) :
    (roughLinearMat f a g x).IsHermitian :=
  isHermitian_kernelMatZeroDiag (fun u v => by rw [hgsym]) x

theorem isHermitian_roughAffineMat {α : Type*} {n : ℕ} (f : ℝ → ℝ) (a : ℝ) {g : α → α → ℝ}
    (hgsym : ∀ u v, g u v = g v u) (x : Fin n → α) :
    (roughAffineMat f a g x).IsHermitian := by
  rw [roughAffineMat_def]
  exact (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).add
    ((isHermitian_kernelMatZeroDiag hgsym x).smul (IsSelfAdjoint.all _))

end Definitions

/-! ### Part 2: Diagonal removal, rank-one transference, and centering cancellation -/

section DiagonalAndTransference

private theorem eigenvalues_add_smul_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (c : ℝ) (k : Fin n) :
    (hA.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all c))).eigenvalues k =
      hA.eigenvalues k + c := by
  have hB : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    Matrix.isHermitian_one.smul (IsSelfAdjoint.all c)
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm
  have hBeig₀ : ∀ j : Fin (Fintype.card (Fin n)), hB.eigenvalues₀ j = c := fun j => by
    have hj := le_antisymm (hB.le_smul_one_iff_eigenvalues_le.mp le_rfl (e.symm j))
      (hB.smul_one_le_iff_le_eigenvalues.mp le_rfl (e.symm j))
    simpa [Matrix.IsHermitian.eigenvalues, e] using hj
  have hup := Cslib.ForMathlib.Matrix.IsHermitian.weyl_add_le hA hB
    (i := e k) (j := ⟨0, (e k).pos⟩) (by simpa using (e k).isLt)
  have hlo := Cslib.ForMathlib.Matrix.IsHermitian.weyl_le_add hA hB
    (i := e k) (j := ⟨Fintype.card (Fin n) - 1, Nat.sub_lt (e k).pos one_pos⟩) (by simp)
  simp only [add_zero, Fin.eta, add_tsub_cancel_right, hBeig₀] at hup hlo
  exact le_antisymm hup hlo

/-- Exact constant-diagonal identity: when `g (x i) (x i) = b` for all `i`, restoring the diagonal
shifts `kernelMatZeroDiag (f ∘ g) x` by `f b • I_n`, with no continuity of `f` at `b` required. -/
theorem kernelMat_eq_zeroDiag_add_smul_one {α : Type*} {n : ℕ} (f : ℝ → ℝ) {g : α → α → ℝ}
    {b : ℝ} (x : Fin n → α) (hdiag : ∀ i : Fin n, g (x i) (x i) = b) :
    kernelMat (fun u v => f (g u v)) x =
      kernelMatZeroDiag (fun u v => f (g u v)) x + f b • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [hdiag i]
  · simp [hij]

/-- Deterministic `L²` operator-norm bound for approximate diagonal removal. -/
theorem l2_opNorm_kernelMat_sub_zeroDiag_shift_le {α : Type*} {n : ℕ} {f : ℝ → ℝ} {g : α → α → ℝ}
    {b ε : ℝ} (hε : 0 ≤ ε) (x : Fin n → α)
    (hdiag : ∀ i : Fin n, |f (g (x i) (x i)) - f b| ≤ ε) :
    ‖kernelMat (fun u v => f (g u v)) x -
        (kernelMatZeroDiag (fun u v => f (g u v)) x + f b • (1 : Matrix (Fin n) (Fin n) ℝ))‖ ≤
      ε := by
  have hdiff : kernelMat (fun u v => f (g u v)) x -
        (kernelMatZeroDiag (fun u v => f (g u v)) x + f b • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      Matrix.diagonal (fun i => f (g (x i) (x i)) - f b) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiff, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hε).2 fun i => by
    simpa only [Real.norm_eq_abs] using hdiag i

/-- Weyl eigenvalue perturbation bound for approximate diagonal removal: every eigenvalue of
`kernelMat (f ∘ g) x` lies within `ε` of `λ_k(A₀) + f b`. -/
theorem eigenvalues_kernelMat_sub_shift_le {α : Type*} {n : ℕ} {f : ℝ → ℝ} {g : α → α → ℝ}
    (hgsym : ∀ u v, g u v = g v u) {b ε : ℝ} (x : Fin n → α)
    (hdiag : ∀ i : Fin n, |f (g (x i) (x i)) - f b| ≤ ε) (k : Fin n) :
    |(isHermitian_kernelMat (F := fun u v => f (g u v)) (fun u v => by rw [hgsym])
        x).eigenvalues k -
      ((isHermitian_kernelMatZeroDiag (F := fun u v => f (g u v)) (fun u v => by rw [hgsym])
        x).eigenvalues k + f b)| ≤ ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hdiag k)
  have hA0 := isHermitian_kernelMatZeroDiag (F := fun u v => f (g u v))
    (fun u v => by rw [hgsym]) x
  rw [← eigenvalues_add_smul_one hA0 (f b) k]
  exact (Cslib.ForMathlib.Matrix.IsHermitian.weyl_abs_sub_le_l2_opNorm
    (isHermitian_kernelMat (F := fun u v => f (g u v)) (fun u v => by rw [hgsym]) x) _ k).trans
    (l2_opNorm_kernelMat_sub_zeroDiag_shift_le hε x hdiag)

/-- Diagonal-removal stability under mere continuity at `b` (`ContinuousAt f b`). -/
theorem exists_delta_diagonal_removal_of_continuousAt {f : ℝ → ℝ} {b ε : ℝ}
    (hfb : ContinuousAt f b) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {α : Type*} {n : ℕ} {g : α → α → ℝ} (hgsym : ∀ u v, g u v = g v u)
      (x : Fin n → α), (∀ i : Fin n, |g (x i) (x i) - b| < δ) → ∀ k : Fin n,
        |(isHermitian_kernelMat (F := fun u v => f (g u v)) (fun u v => by rw [hgsym])
          x).eigenvalues k -
          ((isHermitian_kernelMatZeroDiag (F := fun u v => f (g u v)) (fun u v => by rw [hgsym])
            x).eigenvalues k + f b)| ≤
          ε := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hfb ε hε
  refine ⟨δ, hδ, fun hgsym x hdiag k => eigenvalues_kernelMat_sub_shift_le hgsym x (fun i => ?_) k⟩
  simpa only [Real.dist_eq] using (hcont (by simpa only [Real.dist_eq] using hdiag i)).le

/-- Exact rank-one difference between `roughLinearMat` and `roughAffineMat`. -/
theorem roughLinearMat_sub_roughAffineMat_eq {α : Type*} {n : ℕ} (f : ℝ → ℝ) (a : ℝ)
    (g : α → α → ℝ) (x : Fin n → α) :
    roughLinearMat f a g x - roughAffineMat f a g x = (f a - a * deriv f a) • onesMat n := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [roughLinearMat_apply, roughAffineMat_def, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, kernelMatZeroDiag_apply, Matrix.one_apply_eq, onesMat_apply, ↓reduceIte,
      smul_eq_mul, mul_one, mul_zero, add_zero]
    ring
  · simp only [roughLinearMat_apply, roughAffineMat_def, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, kernelMatZeroDiag_apply, Matrix.one_apply_ne hij, onesMat_apply,
      ite_eq_right hij, smul_eq_mul, mul_one, mul_zero, zero_add]
    ring

/-- `roughLinearMat f a g x` and `roughAffineMat f a g x` differ by a matrix of rank at most `1`.
-/
theorem rank_roughLinearMat_sub_roughAffineMat_le_one {α : Type*} {n : ℕ} (f : ℝ → ℝ) (a : ℝ)
    (g : α → α → ℝ) (x : Fin n → α) :
    (roughLinearMat f a g x - roughAffineMat f a g x).rank ≤ 1 := by
  rw [roughLinearMat_sub_roughAffineMat_eq]
  exact (Matrix.rank_smul_le _ _).trans (rank_onesMat_le_one n)

/-- Even one-sided centering (`1 ≤ r ∨ 1 ≤ s`) completely annihilates the rank-one difference
between `roughLinearMat` and `roughAffineMat`. -/
theorem centeredMat_roughLinearMat_eq {α : Type*} {n r s : ℕ} (hrs : 1 ≤ r ∨ 1 ≤ s)
    (f : ℝ → ℝ) (a : ℝ) (g : α → α → ℝ) (x : Fin n → α) :
    centeredMat r s (roughLinearMat f a g x) = centeredMat r s (roughAffineMat f a g x) := by
  refine sub_eq_zero.mp ?_
  simp only [centeredMat_def, ← Matrix.mul_sub, ← Matrix.sub_mul,
    roughLinearMat_sub_roughAffineMat_eq]
  rcases hrs with hr | hs
  · rw [centeringMat_pow_eq n hr, Matrix.mul_smul, centeringMat_mul_onesMat, smul_zero,
      Matrix.zero_mul]
  · rw [centeringMat_pow_eq n hs, Matrix.mul_assoc, Matrix.smul_mul, onesMat_mul_centeringMat,
      smul_zero, Matrix.mul_zero]

end DiagonalAndTransference

/-! ### Part 3: First-order rough-kernel Frobenius and centered operator-norm bounds -/

section FirstOrderApproximation

private theorem l2_opNorm_le_sqrt_trace_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : ‖A‖ ≤ √((A * A).trace) := by
  have htr : (A * A).trace = ∑ i : Fin n, hA.eigenvalues i ^ 2 := by
    simpa using hA.re_trace_mul_self_eq_sum_eigenvalues_sq
  rw [← Matrix.l2_opNorm_toEuclideanCLM,
    Cslib.ForMathlib.Matrix.IsHermitian.opNorm_toEuclideanCLM_le_iff hA (Real.sqrt_nonneg _)]
  intro i
  rw [← Real.sqrt_sq_eq_abs, htr]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun j _ => sq_nonneg (hA.eigenvalues j)) (Finset.mem_univ i))

private theorem exists_linear_approx_of_differentiableAt {f : ℝ → ℝ} {a η : ℝ}
    (hf : DifferentiableAt ℝ f a) (hη : 0 < η) :
    ∃ δ > 0, ∀ t : ℝ, |t - a| ≤ δ → |f t - (f a + deriv f a * (t - a))| ≤ η * |t - a| := by
  have hb := (hasDerivAt_iff_isLittleO.mp hf.hasDerivAt).bound hη
  rw [Metric.eventually_nhds_iff] at hb
  obtain ⟨r, hr, hbr⟩ := hb
  refine ⟨r / 2, half_pos hr, fun t ht => ?_⟩
  have h1 := hbr (show dist t a < r by
    rw [Real.dist_eq]
    linarith)
  simp only [Real.norm_eq_abs, smul_eq_mul] at h1
  rwa [show f t - (f a + deriv f a * (t - a)) = f t - f a - (t - a) * deriv f a by ring]

/-- Frobenius (squared Hilbert–Schmidt) error bound for first-order rough-kernel linearization
under a local linear approximation on `[a - δ, a + δ]` and off-diagonal concentration. -/
theorem trace_sq_kernelMatZeroDiag_sub_roughLinearMat_le {α : Type*} {n : ℕ} {f : ℝ → ℝ}
    {a δ η : ℝ} {g : α → α → ℝ} (hgsym : ∀ u v, g u v = g v u) (x : Fin n → α)
    (hlin : ∀ t : ℝ, |t - a| ≤ δ → |f t - (f a + deriv f a * (t - a))| ≤ η * |t - a|)
    (hoff : ∀ i j : Fin n, i ≠ j → |g (x i) (x j) - a| ≤ δ) :
    let E := kernelMatZeroDiag (fun u v => f (g u v)) x - roughLinearMat f a g x
    (E * E).trace ≤
      η ^ 2 * ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else (g (x i) (x j) - a) ^ 2 := by
  intro E
  have hE : E.IsHermitian :=
    (isHermitian_kernelMatZeroDiag (fun u v => by rw [hgsym]) x).sub
      (isHermitian_roughLinearMat f a hgsym x)
  have ht : ∀ i j : Fin n, E i j = E j i := fun i j => by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hE.eq j) i
  have htr : (E * E).trace = ∑ i : Fin n, ∑ j : Fin n, E i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [ht j i, sq]
  rw [htr, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    simp [E]
  · simp only [E, Matrix.sub_apply, kernelMatZeroDiag_apply, roughLinearMat_apply,
      ite_eq_right hij]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hlin (g (x i) (x j)) (hoff i j hij)) 2
    rwa [sq_abs, mul_pow, sq_abs] at h2

/-- Deterministic `L²` operator-norm bound between the zero-diagonal rough kernel matrix and its
first-order linearizer `roughLinearMat`. -/
theorem l2_opNorm_kernelMatZeroDiag_sub_roughLinearMat_le {α : Type*} {n : ℕ} {f : ℝ → ℝ}
    {a δ η : ℝ} {g : α → α → ℝ} (hgsym : ∀ u v, g u v = g v u) (x : Fin n → α)
    (hlin : ∀ t : ℝ, |t - a| ≤ δ → |f t - (f a + deriv f a * (t - a))| ≤ η * |t - a|)
    (hoff : ∀ i j : Fin n, i ≠ j → |g (x i) (x j) - a| ≤ δ) :
    ‖kernelMatZeroDiag (fun u v => f (g u v)) x - roughLinearMat f a g x‖ ≤
      |η| * √(∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else (g (x i) (x j) - a) ^ 2) := by
  set E := kernelMatZeroDiag (fun u v => f (g u v)) x - roughLinearMat f a g x
  have hE : E.IsHermitian :=
    (isHermitian_kernelMatZeroDiag (fun u v => by rw [hgsym]) x).sub
      (isHermitian_roughLinearMat f a hgsym x)
  calc ‖E‖ ≤ √((E * E).trace) := l2_opNorm_le_sqrt_trace_mul_self hE
    _ ≤ √(η ^ 2 * ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else (g (x i) (x j) - a) ^ 2) :=
        Real.sqrt_le_sqrt (trace_sq_kernelMatZeroDiag_sub_roughLinearMat_le hgsym x hlin hoff)
    _ = |η| * √(∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else (g (x i) (x j) - a) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq_eq_abs]

/-- Centered `L²` operator-norm bound comparing the rough kernel matrix directly to the affine
target `roughAffineMat` (`1 ≤ r ∨ 1 ≤ s`). -/
theorem l2_opNorm_centeredMat_roughKernel_sub_affine_le {α : Type*} {n r s : ℕ}
    (hrs : 1 ≤ r ∨ 1 ≤ s) {f : ℝ → ℝ} {a δ η : ℝ} {g : α → α → ℝ}
    (hgsym : ∀ u v, g u v = g v u) (x : Fin n → α)
    (hlin : ∀ t : ℝ, |t - a| ≤ δ → |f t - (f a + deriv f a * (t - a))| ≤ η * |t - a|)
    (hoff : ∀ i j : Fin n, i ≠ j → |g (x i) (x j) - a| ≤ δ) :
    ‖centeredMat r s (kernelMatZeroDiag (fun u v => f (g u v)) x) -
        centeredMat r s (roughAffineMat f a g x)‖ ≤
      |η| * √(∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else (g (x i) (x j) - a) ^ 2) := by
  rw [← centeredMat_roughLinearMat_eq hrs f a g x]
  exact (l2_opNorm_centeredMat_sub_le r s _ _).trans
    (l2_opNorm_kernelMatZeroDiag_sub_roughLinearMat_le hgsym x hlin hoff)

/-- Rough-kernel linearization from differentiability at a single point `a` alone (no `C¹` or `C³`
regularity required). -/
theorem exists_delta_rough_linearization_of_differentiableAt {f : ℝ → ℝ} {a η : ℝ}
    (hfa : DifferentiableAt ℝ f a) (hη : 0 < η) :
    ∃ δ > 0, ∀ {α : Type*} {n : ℕ} {g : α → α → ℝ}, (∀ u v, g u v = g v u) →
      ∀ (x : Fin n → α), (∀ i j : Fin n, i ≠ j → |g (x i) (x j) - a| ≤ δ) →
        ‖centeredMat 1 1 (kernelMatZeroDiag (fun u v => f (g u v)) x) -
            centeredMat 1 1 (roughAffineMat f a g x)‖ ≤
          η * √(∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else (g (x i) (x j) - a) ^ 2) := by
  obtain ⟨δ, hδ, hlin⟩ := exists_linear_approx_of_differentiableAt hfa hη
  refine ⟨δ, hδ, fun hgsym x hoff => by
    simpa only [abs_of_pos hη] using
      l2_opNorm_centeredMat_roughKernel_sub_affine_le (r := 1) (s := 1) (Or.inl le_rfl)
        hgsym x hlin hoff⟩

end FirstOrderApproximation

/-! ### Part 4: Rough Euclidean-distance kernel reduction -/

section DistanceReduction

private theorem sum_sub_sq_eq_dotProduct {p : ℕ} (u v : Fin p → ℝ) :
    ∑ a : Fin p, (u a - v a) ^ 2 = u ⬝ᵥ u + v ⬝ᵥ v - 2 * (u ⬝ᵥ v) := by
  have hexp : ∀ a : Fin p, (u a - v a) ^ 2 = u a * u a + v a * v a - 2 * (u a * v a) :=
    fun a => by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct]

/-- Exact rank-two decomposition comparing the shifted first-order distance-kernel linearizer
`roughLinearMat f (2 * τ) g x + f 0 • 1` to `distBulkMat f τ x`. -/
theorem roughDistLinear_sub_distBulkMat_eq {n p : ℕ} (f : ℝ → ℝ) (τ : ℝ)
    (x : Fin n → Fin p → ℝ) :
    let g : (Fin p → ℝ) → (Fin p → ℝ) → ℝ := fun u v => (∑ a : Fin p, (u a - v a) ^ 2) / (p : ℝ)
    let d : Fin n → ℝ := fun i => scaledGramMat x i i
    let one : Fin n → ℝ := fun _ => 1
    (roughLinearMat f (2 * τ) g x + f 0 • (1 : Matrix (Fin n) (Fin n) ℝ)) - distBulkMat f τ x =
      Matrix.vecMulVec
          (fun i => f (2 * τ) - 2 * τ * deriv f (2 * τ) + deriv f (2 * τ) * d i) one +
        Matrix.vecMulVec one (fun j => deriv f (2 * τ) * d j) := by
  intro g d one
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, roughLinearMat_apply,
      distBulkMat_def, Matrix.one_apply_eq, Matrix.vecMulVec_apply, ↓reduceIte, smul_eq_mul,
      mul_one, one_mul, zero_add, d, one]
    ring
  · have hg : g (x i) (x j) = d i + d j - 2 * scaledGramMat x i j := by
      dsimp only [g, d]
      rw [sum_sub_sq_eq_dotProduct, scaledGramMat_apply, scaledGramMat_apply, scaledGramMat_apply]
      ring
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, roughLinearMat_apply,
      distBulkMat_def, Matrix.one_apply_ne hij, Matrix.vecMulVec_apply, ite_eq_right hij,
      smul_eq_mul, mul_one, one_mul, mul_zero, add_zero, zero_add, hg, one]
    ring

/-- The shifted first-order distance-kernel linearizer differs from `distBulkMat f τ x` by a
matrix of rank at most `2`. -/
theorem rank_roughDistLinear_sub_distBulkMat_le_two {n p : ℕ} (f : ℝ → ℝ) (τ : ℝ)
    (x : Fin n → Fin p → ℝ) :
    let g : (Fin p → ℝ) → (Fin p → ℝ) → ℝ := fun u v => (∑ a : Fin p, (u a - v a) ^ 2) / (p : ℝ)
    ((roughLinearMat f (2 * τ) g x + f 0 • (1 : Matrix (Fin n) (Fin n) ℝ)) -
      distBulkMat f τ x).rank ≤ 2 := by
  intro g
  rw [roughDistLinear_sub_distBulkMat_eq f τ x]
  let d : Fin n → ℝ := fun i => scaledGramMat x i i
  let one : Fin n → ℝ := fun _ => 1
  exact (Cslib.ForMathlib.Matrix.rank_add_le _ _).trans
    (add_le_add
      (Matrix.rank_outer_le_one
        (fun i => f (2 * τ) - 2 * τ * deriv f (2 * τ) + deriv f (2 * τ) * d i) one)
      (Matrix.rank_outer_le_one one (fun j => deriv f (2 * τ) * d j)))

/-- Exact double-centered error identity for Euclidean-distance kernels: for all `1 ≤ a`, `1 ≤ b`,
double centering annihilates both the constant diagonal shift and the rank-two fluctuation. -/
theorem centeredMat_distKernelMat_sub_distBulkMat_eq {n p a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (f : ℝ → ℝ) (τ : ℝ) (x : Fin n → Fin p → ℝ) :
    let g : (Fin p → ℝ) → (Fin p → ℝ) → ℝ := fun u v => (∑ k : Fin p, (u k - v k) ^ 2) / (p : ℝ)
    centeredMat a b (distKernelMat f x) - centeredMat a b (distBulkMat f τ x) =
      centeredMat a b
        (kernelMatZeroDiag (fun u v => f (g u v)) x - roughLinearMat f (2 * τ) g x) := by
  intro g
  have hdist : distKernelMat f x =
      kernelMatZeroDiag (fun u v => f (g u v)) x + f 0 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hk : distKernelMat f x = kernelMat (fun u v => f (g u v)) x := by
      ext i j
      simp [distKernelMat_apply, kernelMat_apply, g]
    rw [hk]
    exact kernelMat_eq_zeroDiag_add_smul_one f (g := g) (b := 0) x (fun i => by simp [g])
  have hzero : centeringMat n ^ a *
      ((roughLinearMat f (2 * τ) g x + f 0 • (1 : Matrix (Fin n) (Fin n) ℝ)) -
        distBulkMat f τ x) * centeringMat n ^ b = 0 := by
    rw [roughDistLinear_sub_distBulkMat_eq f τ x, centeringMat_pow_eq n ha,
      centeringMat_pow_eq n hb]
    simp only [Matrix.mul_add, Matrix.add_mul]
    rw [Matrix.mul_assoc (centeringMat n) (Matrix.vecMulVec _ (fun _ => (1 : ℝ))) (centeringMat n),
      vecMulVec_one_mul_centeringMat, Matrix.mul_zero, centeringMat_mul_vecMulVec_one,
      Matrix.zero_mul, add_zero]
  simp only [centeredMat_def, ← Matrix.mul_sub, ← Matrix.sub_mul]
  rw [show distKernelMat f x - distBulkMat f τ x =
      (kernelMatZeroDiag (fun u v => f (g u v)) x - roughLinearMat f (2 * τ) g x) +
        ((roughLinearMat f (2 * τ) g x + f 0 • (1 : Matrix (Fin n) (Fin n) ℝ)) -
          distBulkMat f τ x) by
    rw [hdist]
    abel, Matrix.mul_add, Matrix.add_mul, hzero, add_zero]

/-- Rough Euclidean-distance kernel Weyl eigenvalue bound: assuming only a first-order linear
approximation at `2 * τ` (no `C³` smoothness, no `f''`, and no continuity of `f` at `0`). -/
theorem abs_eigenvalues_centeredMat_distKernelMat_sub_distBulkMat_le {n p r : ℕ} (hr : 1 ≤ r)
    {f : ℝ → ℝ} {τ δ η : ℝ} (x : Fin n → Fin p → ℝ)
    (hlin : ∀ t : ℝ, |t - 2 * τ| ≤ δ →
      |f t - (f (2 * τ) + deriv f (2 * τ) * (t - 2 * τ))| ≤ η * |t - 2 * τ|)
    (hoff : ∀ i j : Fin n, i ≠ j →
      |(∑ a : Fin p, (x i a - x j a) ^ 2) / (p : ℝ) - 2 * τ| ≤ δ) (k : Fin n) :
    |(isHermitian_centeredMat r (isHermitian_distKernelMat f x)).eigenvalues k -
      (isHermitian_centeredMat r (isHermitian_distBulkMat f τ x)).eigenvalues k| ≤
      |η| * √(∑ i : Fin n, ∑ j : Fin n,
        if i = j then 0 else ((∑ a : Fin p, (x i a - x j a) ^ 2) / (p : ℝ) - 2 * τ) ^ 2) := by
  let g : (Fin p → ℝ) → (Fin p → ℝ) → ℝ := fun u v => (∑ a : Fin p, (u a - v a) ^ 2) / (p : ℝ)
  have hgsym : ∀ u v : Fin p → ℝ, g u v = g v u := fun u v => by
    dsimp only [g]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  refine (Cslib.ForMathlib.Matrix.IsHermitian.weyl_abs_sub_le_l2_opNorm _ _ k).trans ?_
  rw [centeredMat_distKernelMat_sub_distBulkMat_eq hr hr f τ x]
  have h1 := l2_opNorm_centeredMat_sub_le r r
    (kernelMatZeroDiag (fun u v => f (g u v)) x - roughLinearMat f (2 * τ) g x) 0
  simp only [centeredMat_def, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at h1
  rw [centeredMat_def]
  exact h1.trans (l2_opNorm_kernelMatZeroDiag_sub_roughLinearMat_le hgsym x hlin hoff)

end DistanceReduction

/-! ### Non-vacuity witness -/

private example :
    let f : ℝ → ℝ := fun t => |t|
    let x : Fin 2 → Fin 2 → ℝ := fun i => Pi.single i 1
    let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun u v => (∑ a : Fin 2, (u a - v a) ^ 2) / (2 : ℝ)
    ((roughLinearMat f (2 * (1 / 2)) g x + f 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) -
      distBulkMat f (1 / 2) x).rank ≤ 2 ∧
      ∀ k : Fin 2,
        |(isHermitian_centeredMat 1 (isHermitian_distKernelMat f x)).eigenvalues k -
          (isHermitian_centeredMat 1 (isHermitian_distBulkMat f (1 / 2) x)).eigenvalues k| ≤
          0 := by
  intro f x g
  refine ⟨rank_roughDistLinear_sub_distBulkMat_le_two f (1 / 2) x, fun k => ?_⟩
  have hd1 : deriv f 1 = 1 :=
    ((hasDerivAt_id (1 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun t ht => abs_of_pos ht)).deriv
  have hlin : ∀ t : ℝ, |t - 2 * (1 / 2)| ≤ (1 / 2 : ℝ) →
      |f t - (f (2 * (1 / 2)) + deriv f (2 * (1 / 2)) * (t - 2 * (1 / 2)))| ≤
        0 * |t - 2 * (1 / 2)| := fun t ht => by
    have ht_pos : 0 < t := by linarith [(abs_le.mp ht).1]
    rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, hd1]
    simp only [f, abs_of_pos ht_pos, abs_one, one_mul, zero_mul]
    rw [show t - (1 + (t - 1)) = 0 by ring, abs_zero]
  have hoff : ∀ i j : Fin 2, i ≠ j →
      |(∑ a : Fin 2, (x i a - x j a) ^ 2) / (2 : ℝ) - 2 * (1 / 2)| ≤ (1 / 2 : ℝ) :=
    fun i j hij => by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [x, Fin.sum_univ_two, Pi.single_apply, Fin.isValue, ↓reduceIte,
        Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero]
      norm_num
    · simp only [x, Fin.sum_univ_two, Pi.single_apply, Fin.isValue, ↓reduceIte,
        Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero]
      norm_num
    · exact absurd rfl hij
  simpa using abs_eigenvalues_centeredMat_distKernelMat_sub_distBulkMat_le
    (r := 1) (f := f) (τ := 1 / 2) (δ := 1 / 2) (η := 0) le_rfl x hlin hoff k

end Cslib.MachineLearning.Kernel.RandomMatrix
