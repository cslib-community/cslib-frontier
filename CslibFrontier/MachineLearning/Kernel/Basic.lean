/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefClosure
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Positive definite kernels and scalar reproducing kernel Hilbert spaces

This module builds the real scalar kernel interface on top of Mathlib's vector-valued
reproducing kernel Hilbert spaces (`RKHS`) and positive semidefinite matrices (`Matrix.PosSemidef`),
using the analytic PSD closure theorems in
`CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefClosure`:

1. **Scalar ↔ operator-valued bridge.** Every real kernel `K : Matrix X X ℝ` lifts to an
   operator-valued kernel `toOpKernel K : Matrix X X (ℝ →L[ℝ] ℝ)` that is positive semidefinite
   if and only if `K.PosSemidef` (`posSemidef_toOpKernel_iff`). This yields the canonical scalar
   RKHS `ScalarRKHS K` with kernel `K` (`scalarKernel_scalarRKHS`, the existence half of the scalar
   Moore–Aronszajn theorem [Aronszajn1950, Part I, §2; MohriRostamizadehTalwalkar2018, Section
   6.2.2]; uniqueness up to evaluation-preserving isometric isomorphism is Mathlib's `RKHS.equiv`
   and `RKHS.coe_equiv`), together with the feature map `feature H : X → H` satisfying
   `⟪f, feature H x⟫ = f x` and `⟪feature H x, feature H y⟫ = scalarKernel H x y`.
2. **Classical machine-learning kernels** [ShalevShwartzBenDavid2014, Section 16.2;
   MohriRostamizadehTalwalkar2018, Section 6.2]: polynomial (`polyKernel`), exponential
   (`expKernel`), and Gaussian RBF (`gaussianKernel`) kernels on any real inner product space,
   each proved positive semidefinite.

## Main definitions

* `Cslib.MachineLearning.Kernel.toOpKernel`: lifts `K : Matrix X X ℝ` to
  `Matrix X X (ℝ →L[ℝ] ℝ)`.
* `Cslib.MachineLearning.Kernel.ScalarRKHS`: the canonical real RKHS associated with a positive
  semidefinite kernel `K : Matrix X X ℝ`.
* `Cslib.MachineLearning.Kernel.feature`: the canonical feature map `x ↦ RKHS.kerFun H x 1` of a
  real scalar RKHS `H`.
* `Cslib.MachineLearning.Kernel.scalarKernel`: the scalar kernel `Matrix X X ℝ` of a real RKHS.
* `Cslib.MachineLearning.Kernel.polyKernel`, `Cslib.MachineLearning.Kernel.expKernel`,
  `Cslib.MachineLearning.Kernel.gaussianKernel`: polynomial, exponential, and Gaussian RBF
  kernels on a real inner product space.

## Main results

* `Cslib.MachineLearning.Kernel.posSemidef_toOpKernel_iff`:
  `(toOpKernel K).PosSemidef ↔ K.PosSemidef`.
* `Cslib.MachineLearning.Kernel.scalarKernel_scalarRKHS`: `scalarKernel (ScalarRKHS K) = K`
  (scalar Moore–Aronszajn theorem).
* `Cslib.MachineLearning.Kernel.posSemidef_polyKernel`,
  `Cslib.MachineLearning.Kernel.posSemidef_expKernel`,
  `Cslib.MachineLearning.Kernel.posSemidef_gaussianKernel`: positive semidefiniteness of the
  polynomial, exponential, and Gaussian RBF kernels.

## References

* [N. Aronszajn, *Theory of Reproducing Kernels*][Aronszajn1950], Part I, Section 2
* [M. Mohri, A. Rostamizadeh, A. Talwalkar, *Foundations of Machine Learning*, 2nd
  ed.][MohriRostamizadehTalwalkar2018], Section 6.2
* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014], Section 16.2
-/

public noncomputable section

open ContinuousLinearMap Matrix
open scoped ComplexOrder RealInnerProductSpace

namespace Cslib.MachineLearning.Kernel

section ScalarBridge

variable {X : Type*}

/-- Lift a real scalar kernel `K : Matrix X X ℝ` to an operator-valued kernel
`Matrix X X (ℝ →L[ℝ] ℝ)` by scalar multiplication on the identity operator. -/
def toOpKernel (K : Matrix X X ℝ) : Matrix X X (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun x y => K x y • ContinuousLinearMap.id ℝ ℝ

@[simp]
theorem toOpKernel_apply (K : Matrix X X ℝ) (x y : X) :
    toOpKernel K x y = K x y • ContinuousLinearMap.id ℝ ℝ := by
  rw [toOpKernel, Matrix.of_apply]

private theorem isHermitian_toOpKernel_iff (K : Matrix X X ℝ) :
    (toOpKernel K).IsHermitian ↔ K.IsHermitian := by
  constructor
  · intro h
    ext x y
    have hxy := congrArg (fun T : ℝ →L[ℝ] ℝ => T 1) (h.apply x y)
    simpa [toOpKernel_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_id] using hxy
  · intro h
    ext x y
    have hxy : K y x = K x y := by simpa using h.apply x y
    simp [toOpKernel_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_id, hxy]

/-- A real scalar kernel is positive semidefinite if and only if its operator-valued lift
`toOpKernel K` is positive semidefinite. -/
theorem posSemidef_toOpKernel_iff (K : Matrix X X ℝ) :
    (toOpKernel K).PosSemidef ↔ K.PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel', isHermitian_toOpKernel_iff, Matrix.PosSemidef]
  refine and_congr_right fun _ => forall_congr' fun v => ?_
  have hsum :
      (v.sum fun x w => v.sum fun x' w' => ⟪toOpKernel K x' x w, w'⟫) =
        v.sum fun i xi => v.sum fun j xj => star xi * K i j * xj := by
    rw [Finsupp.sum_comm]
    refine Finsupp.sum_congr fun i _ => Finsupp.sum_congr fun j _ => ?_
    simp only [toOpKernel_apply, smul_apply, id_apply, smul_eq_mul, RCLike.inner_apply,
      conj_trivial, star_trivial]
    ring
  simpa only [RCLike.re_to_real] using Iff.of_eq (congrArg (0 ≤ ·) hsum)

instance instFactPosSemidefToOpKernel (K : Matrix X X ℝ) [Fact K.PosSemidef] :
    Fact (toOpKernel K).PosSemidef :=
  ⟨(posSemidef_toOpKernel_iff K).2 Fact.out⟩

/-- The canonical real reproducing kernel Hilbert space generated by a positive semidefinite
scalar kernel `K : Matrix X X ℝ` [Aronszajn1950, Part I, §2]. -/
abbrev ScalarRKHS (K : Matrix X X ℝ) [Fact K.PosSemidef] :=
  RKHS.OfKernel (toOpKernel K)

section RealRKHS

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- The canonical feature map `x ↦ RKHS.kerFun H x 1` of a real scalar RKHS `H`, representing
point evaluation at `x` via the Riesz representation theorem. -/
def feature (x : X) : H :=
  RKHS.kerFun H x 1

theorem feature_def (x : X) : feature H x = RKHS.kerFun H x 1 := by
  rw [feature]

/-- The real scalar kernel `K(x, y) = (RKHS.kernel H x y) 1` of a real scalar RKHS `H`. -/
def scalarKernel : Matrix X X ℝ :=
  Matrix.of fun x y => RKHS.kernel H x y 1

@[simp]
theorem scalarKernel_apply (x y : X) : scalarKernel H x y = RKHS.kernel H x y 1 := by
  rw [scalarKernel, Matrix.of_apply]

variable {H} in
/-- The reproducing property in right-argument form: `⟪f, feature H x⟫ = f x`. -/
@[simp]
theorem inner_feature (f : H) (x : X) : ⟪f, feature H x⟫ = f x := by
  simp [feature_def]

variable {H} in
/-- The reproducing property in left-argument form: `⟪feature H x, f⟫ = f x`. -/
@[simp]
theorem feature_inner (x : X) (f : H) : ⟪feature H x, f⟫ = f x := by
  simp [feature_def]

/-- Evaluation of the kernel section `feature H y` at `x` equals `scalarKernel H x y`. -/
@[simp]
theorem feature_apply (y x : X) : feature H y x = scalarKernel H x y := by
  simp [feature_def, scalarKernel_apply]

/-- The inner product of two canonical feature vectors equals the scalar kernel. -/
theorem inner_feature_feature (x y : X) : ⟪feature H x, feature H y⟫ = scalarKernel H x y := by
  rw [feature_inner, feature_apply]

/-- The squared norm of `feature H x` equals the kernel diagonal `scalarKernel H x x`. -/
theorem norm_feature_sq (x : X) : ‖feature H x‖ ^ 2 = scalarKernel H x x := by
  rw [← real_inner_self_eq_norm_sq, inner_feature_feature]

/-- The norm of `feature H x` equals `√(scalarKernel H x x)`. -/
theorem norm_feature (x : X) : ‖feature H x‖ = √(scalarKernel H x x) := by
  rw [← norm_feature_sq, Real.sqrt_sq (norm_nonneg _)]

/-- For `0 ≤ r`, `‖feature H x‖ ≤ r` holds if and only if the kernel diagonal satisfies
`scalarKernel H x x ≤ r²`. -/
theorem norm_feature_le_iff (x : X) {r : ℝ} (hr : 0 ≤ r) :
    ‖feature H x‖ ≤ r ↔ scalarKernel H x x ≤ r ^ 2 := by
  rw [norm_feature, Real.sqrt_le_iff]
  exact and_iff_right hr

/-- Lifting `scalarKernel H` recovers Mathlib's operator-valued `RKHS.kernel H`. -/
theorem toOpKernel_scalarKernel : toOpKernel (scalarKernel H) = RKHS.kernel H := by
  refine Matrix.ext fun x y => ContinuousLinearMap.ext fun r => ?_
  simp only [toOpKernel_apply, scalarKernel_apply, smul_apply, id_apply, smul_eq_mul]
  calc RKHS.kernel H x y 1 * r = r * RKHS.kernel H x y 1 := mul_comm _ _
    _ = RKHS.kernel H x y (r • (1 : ℝ)) := by
      simpa only [smul_eq_mul] using ((RKHS.kernel H x y).map_smul r (1 : ℝ)).symm
    _ = RKHS.kernel H x y r := by simp

/-- The scalar kernel of any real RKHS is positive semidefinite. -/
theorem posSemidef_scalarKernel : (scalarKernel H).PosSemidef := by
  rw [← posSemidef_toOpKernel_iff, toOpKernel_scalarKernel]
  exact RKHS.posSemidef_kernel H

/-- The scalar kernel of a real RKHS is symmetric. -/
theorem scalarKernel_comm (x y : X) : scalarKernel H y x = scalarKernel H x y := by
  simpa using (posSemidef_scalarKernel H).isHermitian.apply x y

/-- The Gram matrix of the canonical feature map on a sample `x` equals the sample submatrix of
`scalarKernel H`. -/
theorem gram_feature_eq_submatrix {ι : Type*} (x : ι → X) :
    Matrix.gram ℝ (fun i => feature H (x i)) = (scalarKernel H).submatrix x x := by
  ext i j
  rw [Matrix.gram_apply, Matrix.submatrix_apply, inner_feature_feature]

end RealRKHS

/-- **Scalar Moore–Aronszajn theorem** [Aronszajn1950, Part I, §2;
MohriRostamizadehTalwalkar2018, Section 6.2.2, Theorem 6.8]: the canonical real RKHS `ScalarRKHS K`
built from a positive semidefinite kernel `K : Matrix X X ℝ` has scalar kernel `K` (uniqueness up
to evaluation-preserving isometric isomorphism is Mathlib's `RKHS.equiv` / `RKHS.coe_equiv`). -/
@[simp]
theorem scalarKernel_scalarRKHS (K : Matrix X X ℝ) [Fact K.PosSemidef] :
    scalarKernel (ScalarRKHS K) = K := by
  ext x y
  simp [scalarKernel_apply, ScalarRKHS]

end ScalarBridge

/-! ### Classical machine-learning kernels -/

section ClassicalKernels

variable {E : Type*} [NormedAddCommGroup E]

/-- The **Gaussian (RBF) kernel** `K(x, y) = exp (-‖x - y‖² / (2 σ²))` on a normed space
[ShalevShwartzBenDavid2014, Section 16.2; MohriRostamizadehTalwalkar2018, Section 6.2]. -/
def gaussianKernel (σ : ℝ) : Matrix E E ℝ :=
  Matrix.of fun x y => Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))

@[simp]
theorem gaussianKernel_apply (σ : ℝ) (x y : E) :
    gaussianKernel σ x y = Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [gaussianKernel, Matrix.of_apply]

variable [InnerProductSpace ℝ E]

/-- The **polynomial kernel** `K(x, y) = (⟪x, y⟫ + c) ^ d` on a real inner product space
[ShalevShwartzBenDavid2014, Section 16.2; MohriRostamizadehTalwalkar2018, Section 6.2]. -/
def polyKernel (c : ℝ) (d : ℕ) : Matrix E E ℝ :=
  Matrix.of fun x y => (⟪x, y⟫ + c) ^ d

@[simp]
theorem polyKernel_apply (c : ℝ) (d : ℕ) (x y : E) :
    polyKernel c d x y = (⟪x, y⟫ + c) ^ d := by
  rw [polyKernel, Matrix.of_apply]

/-- For `c ≥ 0` and any degree `d : ℕ`, the polynomial kernel `(⟪x, y⟫ + c) ^ d` is positive
semidefinite [MohriRostamizadehTalwalkar2018, Section 6.2]. -/
theorem posSemidef_polyKernel {c : ℝ} (hc : 0 ≤ c) (d : ℕ) :
    (polyKernel (E := E) c d).PosSemidef := by
  have hconst : (Matrix.of fun _ _ : E => c).PosSemidef := by
    have h1 : (Matrix.of fun _ _ : E => c) =
        c • Matrix.vecMulVec (fun _ : E => (1 : ℝ)) (fun _ => 1) := by
      ext x y
      simp [Matrix.vecMulVec_apply]
    rw [h1]
    exact (Matrix.posSemidef_vecMulVec_self_star (fun _ : E => (1 : ℝ))).smul hc
  have hbase : (Matrix.of fun x y : E => ⟪x, y⟫ + c).PosSemidef := by
    have hadd : (Matrix.of fun x y : E => ⟪x, y⟫ + c) =
        Matrix.gram ℝ (id : E → E) + Matrix.of fun _ _ : E => c := by
      ext x y
      simp [Matrix.gram_apply]
    rw [hadd]
    exact (Matrix.posSemidef_gram ℝ (id : E → E)).add hconst
  have heq : polyKernel (E := E) c d =
      Matrix.of fun x y => (Matrix.of fun x y : E => ⟪x, y⟫ + c) x y ^ d := by
    ext x y
    simp [polyKernel_apply]
  rw [heq]
  exact hbase.hadamardPow d

/-- The **exponential kernel** `K(x, y) = exp (γ * ⟪x, y⟫)` on a real inner product space. -/
def expKernel (γ : ℝ) : Matrix E E ℝ :=
  Matrix.of fun x y => Real.exp (γ * ⟪x, y⟫)

@[simp]
theorem expKernel_apply (γ : ℝ) (x y : E) :
    expKernel γ x y = Real.exp (γ * ⟪x, y⟫) := by
  rw [expKernel, Matrix.of_apply]

/-- For `γ ≥ 0`, the exponential kernel `exp (γ * ⟪x, y⟫)` is positive semidefinite
[MohriRostamizadehTalwalkar2018, Section 6.2]. -/
theorem posSemidef_expKernel {γ : ℝ} (hγ : 0 ≤ γ) :
    (expKernel (E := E) γ).PosSemidef := by
  refine (Matrix.posSemidef_gram ℝ (id : E → E)).of_hasSum_pow
    (a := fun n => γ ^ n / (n.factorial : ℝ)) (p := id) (fun n => by positivity) fun x y => ?_
  have h := Real.exp_eq_exp_ℝ.symm ▸
    NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (γ * ⟪x, y⟫)
  refine h.congr_fun fun n => ?_
  simp only [Matrix.gram_apply, id_eq, mul_pow, smul_eq_mul, div_mul_eq_mul_div]

/-- For every nonzero bandwidth `σ ≠ 0`, the Gaussian RBF kernel `exp (-‖x - y‖² / (2 σ²))` is
positive semidefinite [MohriRostamizadehTalwalkar2018, Section 6.2]. The hypothesis `σ ≠ 0` is an
explicit domain guard preventing Lean's `x / 0 = 0` junk value from degenerating `gaussianKernel 0`
to the constant-`1` kernel. -/
theorem posSemidef_gaussianKernel {σ : ℝ} (hσ : σ ≠ 0) :
    (gaussianKernel (E := E) σ).PosSemidef := by
  have hσ2 : (0 : ℝ) < σ ^ 2 := sq_pos_of_ne_zero hσ
  have heq : gaussianKernel (E := E) σ =
      Matrix.of fun x y =>
        Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)) *
          expKernel (E := E) (1 / σ ^ 2) x y *
          Real.exp (-‖y‖ ^ 2 / (2 * σ ^ 2)) := by
    ext x y
    simp only [gaussianKernel_apply, expKernel_apply, Matrix.of_apply, ← Real.exp_add]
    congr 1
    rw [norm_sub_sq_real]
    field_simp [hσ2.ne']
    ring
  rw [heq]
  exact (posSemidef_expKernel (by positivity)).diag_mul
    (fun x : E => Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)))

end ClassicalKernels

end Cslib.MachineLearning.Kernel
