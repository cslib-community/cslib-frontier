/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.RealPsdRank
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Data.Matrix.Block
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpLogQuadratic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonal
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.GoldenThompson
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Order
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.LinearAlgebra.Matrix.TraceExpConcavity
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PSD Factorization Scaling and Low-Degree Matrix Square Approximation

Formalizes the real-symmetric PSD factorization scaling and density-matrix low-degree square
approximation engine of Lee-Raghavendra-Steurer (STOC 2015, arXiv:1411.6317v1, §§2.2, 3.1, 4):
real density matrices and relative entropy, factorization rescaling and scaling (Lemma 2.1,
Theorem 3.3), single-test polynomial-square approximation (Lemmas 4.2-4.3, Cor. 4.4, Thms. 3.4 &
4.1), and multi-test MMWU mirror descent and hypercube square approximation (Lemma 4.6 with
corrected `+` update sign matching Cor. 4.7 eq. (4.20), Theorem 4.5, Theorem 2.2).

## Main definitions

* `Cslib.ForMathlib.Matrix.IsRealDensityMatrix`, `Cslib.ForMathlib.Matrix.uniformDensityMatrix`,
  `Cslib.ForMathlib.Matrix.gibbsState`, `Cslib.ForMathlib.Matrix.polySqState`,
  `Cslib.ForMathlib.Matrix.realRelativeEntropy`, `Cslib.ForMathlib.Matrix.qcDensityMatrix`:
  real density matrices, Gibbs and polynomial-square states, relative entropy, and block-diagonal
  quantum-classical density matrices.
* `Cslib.ForMathlib.Matrix.ScaledRealPsdFactorization`: scaled approximate real PSD factorization.

## Main results

* `Cslib.ForMathlib.Matrix.realRelativeEntropy_uniform_le_log_of_le`,
  `Cslib.ForMathlib.Matrix.realRelativeEntropy_nonneg`,
  `Cslib.ForMathlib.Matrix.trace_mul_sub_log_le_log_trace_exp`: relative-entropy domination,
  nonnegativity, and Gibbs variational inequality.
* `Cslib.ForMathlib.Matrix.exists_balanced_realPsdFactorization`,
  `Cslib.ForMathlib.Matrix.exists_scaledRealPsdFactorization`: LRS15 Lemma 2.1 and Theorem 3.3.
* `Cslib.ForMathlib.Matrix.traceNorm_gibbsState_sub_polySqState_le`,
  `Cslib.ForMathlib.Matrix.exists_poly_traceNorm_gibbsState_sub_polySqState_le`,
  `Cslib.ForMathlib.Matrix.exists_poly_trace_mul_polySqState_le`: LRS15 Lemma 4.3, Corollary 4.4,
  and Theorems 3.4 & 4.1.
* `Cslib.ForMathlib.Matrix.exists_mirrorDescent_gibbs_approx`,
  `Cslib.ForMathlib.Matrix.exists_poly_convex_approx`,
  `Cslib.ForMathlib.Matrix.exists_lowDegree_square_hypercube_approx`: LRS15 Lemma 4.6,
  Theorem 4.5, and Theorem 2.2.

## Attribution

Original Lean 4 formalization authored for `cslib-frontier`, based on Lee-Raghavendra-Steurer
(2015, arXiv:1411.6317v1). Reuses `RealPsdRank.lean`, `Spectral.lean`, `EuclideanOpNorm.lean`,
`ExpLogQuadratic.lean`, `LowDegree.lean` (Samuel Schlesinger), `PolarDecomposition.lean`,
`BlockDiagonal.lean`, `BlockDiagonalOrder.lean`, `Order.lean`, `RelativeEntropy.lean`
(Christian Reitwiessner), `GoldenThompson.lean` (Edward Lockhart), and `TraceExpConcavity.lean`
(Karn Seth).

## References

* J. R. Lee, P. Raghavendra, D. Steurer, "Lower bounds on the size of semidefinite programming
  relaxations", STOC 2015, arXiv:1411.6317v1, Sections 2.2, 3.1, and 4 (pp. 14-20, 24-30).
-/

public section

open Matrix Finset Polynomial
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Cslib.ForMathlib.Matrix

/-! ### 1. Real density matrices and relative entropy -/

/-- A real symmetric positive semidefinite matrix of trace `1`. -/
structure IsRealDensityMatrix {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) : Prop where
  /-- Positive semidefiniteness of `Q`. -/
  posSemidef : Q.PosSemidef
  /-- Trace-one normalization of `Q`. -/
  trace_eq_one : Q.trace = 1

attribute [scoped grind =] IsRealDensityMatrix.trace_eq_one

/-- Characterization of `IsRealDensityMatrix`. -/
@[scoped grind =]
theorem isRealDensityMatrix_iff {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ} :
    IsRealDensityMatrix Q ↔ Q.PosSemidef ∧ Q.trace = 1 :=
  ⟨fun h => ⟨h.posSemidef, h.trace_eq_one⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Any real density matrix lives on a nonempty index type. -/
theorem IsRealDensityMatrix.nonempty {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}
    (hQ : IsRealDensityMatrix Q) : Nonempty ι :=
  not_isEmpty_iff.mp fun _ => by simpa [Matrix.trace] using hQ.trace_eq_one

section RealDensity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def ofRealHom : Matrix ι ι ℝ →⋆ₐ[ℝ] Matrix ι ι ℂ :=
  { Complex.ofRealHom.mapMatrix with
    commutes' := fun _ => Matrix.ext fun i j => by
      by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one, h]
    map_star' := fun _ => Matrix.ext fun _ _ => by simp [Matrix.star_eq_conjTranspose] }

private theorem ofRealHom_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (ofRealHom A).IsHermitian := (map_star ofRealHom A).symm.trans (congrArg ofRealHom hA)

private theorem ofRealHom_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    (ofRealHom A).PosSemidef := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [map_mul, map_star, Matrix.star_eq_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem ofRealHom_trace (A : Matrix ι ι ℝ) : (ofRealHom A).trace = (A.trace : ℂ) := by
  simp [ofRealHom, Matrix.trace]

private theorem ofRealHom_cfc {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ofRealHom (cfc f A) = cfc f (ofRealHom A) :=
  StarAlgHom.map_cfc ofRealHom f A (continuousOn_spectrum_matrix A f)
    ofRealHom.toLinearMap.continuous_of_finiteDimensional hA (hA.isSelfAdjoint.map ofRealHom)

private theorem ofRealHom_exp {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ofRealHom (NormedSpace.exp A) = NormedSpace.exp (ofRealHom A) := by
  rw [← CFC.real_exp_eq_normedSpace_exp (a := A) hA.isSelfAdjoint,
    ← CFC.real_exp_eq_normedSpace_exp (a := ofRealHom A) (ofRealHom_isHermitian hA).isSelfAdjoint,
    ofRealHom_cfc hA]

private theorem exp_add_smul_one {H : Matrix ι ι ℝ} (c : ℝ) :
    NormedSpace.exp (H + c • (1 : Matrix ι ι ℝ)) = Real.exp c • NormedSpace.exp H := by
  rw [Matrix.exp_add_of_commute H _ ((Commute.one_right H).smul_right c),
    ← CFC.real_exp_eq_normedSpace_exp (a := c • (1 : Matrix ι ι ℝ))
      (Matrix.isHermitian_one.smul (IsSelfAdjoint.all c)).isSelfAdjoint,
    ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Algebra.algebraMap_eq_smul_one,
    Matrix.mul_smul, Matrix.mul_one]

/-- The uniform (maximally mixed) real density matrix `U = |ι|⁻¹ • 1`. -/
noncomputable def uniformDensityMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ :=
  ((Fintype.card ι : ℝ)⁻¹) • (1 : Matrix ι ι ℝ)

/-- Entrywise formula for `uniformDensityMatrix`. -/
@[simp, scoped grind =]
theorem uniformDensityMatrix_apply (i j : ι) :
    uniformDensityMatrix ι i j = if i = j then (Fintype.card ι : ℝ)⁻¹ else 0 := by
  simp only [uniformDensityMatrix, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]

/-- `uniformDensityMatrix ι` is positive definite on any finite index type. -/
theorem posDef_uniformDensityMatrix : (uniformDensityMatrix ι).PosDef := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact (Subsingleton.elim (uniformDensityMatrix ι) 1).symm ▸ PosDef.one
  · exact PosDef.one.smul (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))

/-- The trace of `uniformDensityMatrix ι` is `1` on a nonempty finite index type. -/
@[simp, scoped grind =]
theorem trace_uniformDensityMatrix [Nonempty ι] : (uniformDensityMatrix ι).trace = 1 := by
  rw [uniformDensityMatrix, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- `uniformDensityMatrix ι` is a real density matrix on any nonempty finite index type. -/
theorem isRealDensityMatrix_uniformDensityMatrix [Nonempty ι] :
    IsRealDensityMatrix (uniformDensityMatrix ι) := ⟨posDef_uniformDensityMatrix.posSemidef,
  trace_uniformDensityMatrix⟩

/-- The Gibbs density matrix `exp H / Tr(exp H)` associated with a real symmetric matrix `H`. -/
noncomputable def gibbsState (H : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (NormedSpace.exp H).trace⁻¹ • NormedSpace.exp H

/-- Defining formula for `gibbsState H`. -/
@[scoped grind =]
theorem gibbsState_eq (H : Matrix ι ι ℝ) :
    gibbsState H = (NormedSpace.exp H).trace⁻¹ • NormedSpace.exp H := by rfl

/-- `Tr(exp H) > 0` for real symmetric `H` on a nonempty index type. -/
theorem trace_exp_pos [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    0 < (NormedSpace.exp H).trace := by
  rw [← CFC.real_exp_eq_normedSpace_exp (a := H) hH.isSelfAdjoint,
    show (cfc Real.exp H).trace = ∑ i, Real.exp (hH.eigenvalues i) by
      simpa only [RCLike.re_to_real] using hH.re_trace_cfc Real.exp]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- `gibbsState H` is positive definite for real symmetric `H`. -/
theorem posDef_gibbsState {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    (gibbsState H).PosDef := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact (Subsingleton.elim (gibbsState H) 1).symm ▸ PosDef.one
  · exact (posDef_exp_of_isHermitian hH).smul (inv_pos.mpr (trace_exp_pos hH))

/-- `gibbsState H` is a real density matrix for real symmetric `H` on a nonempty index type. -/
theorem isRealDensityMatrix_gibbsState [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    IsRealDensityMatrix (gibbsState H) := ⟨(posDef_gibbsState hH).posSemidef, by
  rw [gibbsState, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ (trace_exp_pos hH).ne']⟩

/-- Shifting `H` by a scalar multiple of the identity leaves `gibbsState H` unchanged. -/
@[simp, scoped grind =]
theorem gibbsState_add_smul_one {H : Matrix ι ι ℝ} (c : ℝ) :
    gibbsState (H + c • (1 : Matrix ι ι ℝ)) = gibbsState H := by
  rw [gibbsState, gibbsState, exp_add_smul_one, Matrix.trace_smul, smul_eq_mul, mul_inv,
    smul_smul, mul_right_comm, inv_mul_cancel₀ (Real.exp_pos c).ne', one_mul]

/-- The Gibbs state of `0` is the uniform density matrix. -/
@[simp, scoped grind =]
theorem gibbsState_zero : gibbsState (0 : Matrix ι ι ℝ) = uniformDensityMatrix ι := by
  simp only [gibbsState, NormedSpace.exp_zero, Matrix.trace_one, uniformDensityMatrix]

private theorem cfc_log_gibbsState [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    cfc Real.log (gibbsState H) = H - Real.log (NormedSpace.exp H).trace • (1 : Matrix ι ι ℝ) := by
  rw [gibbsState]
  set Z := (NormedSpace.exp H).trace
  have hZ : 0 < Z := trace_exp_pos hH
  rw [← CFC.real_exp_eq_normedSpace_exp (a := H) hH.isSelfAdjoint,
    ← cfc_smul (R := ℝ) Z⁻¹ Real.exp H (continuousOn_spectrum_matrix H _),
    ← cfc_comp' Real.log _ H (Real.continuousOn_log.mono fun _ ⟨_, _, h⟩ =>
      h ▸ (mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)).ne')]
  have ha := hH.cfc_affine (-Real.log Z) 1
  rw [one_smul, neg_smul, neg_add_eq_sub] at ha
  exact (cfc_congr fun x _ => by
    rw [smul_eq_mul, Real.log_mul (inv_ne_zero hZ.ne') (Real.exp_pos _).ne', Real.log_inv,
      Real.log_exp, neg_add_eq_sub, one_mul, sub_eq_add_neg, add_comm]).trans ha

/-- Normalized polynomial square state `p(F)^2 / Tr(p(F)^2)`. -/
noncomputable def polySqState (p : Polynomial ℝ) (F : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (Polynomial.aeval F p * Polynomial.aeval F p).trace⁻¹ •
    (Polynomial.aeval F p * Polynomial.aeval F p)

/-- Defining formula for `polySqState p F`. -/
@[scoped grind =]
theorem polySqState_eq (p : Polynomial ℝ) (F : Matrix ι ι ℝ) :
    polySqState p F = (Polynomial.aeval F p * Polynomial.aeval F p).trace⁻¹ •
      (Polynomial.aeval F p * Polynomial.aeval F p) := by rfl

/-- `polySqState p F` is a real density matrix whenever `F` is symmetric and `Tr(p(F)^2) > 0`. -/
theorem isRealDensityMatrix_polySqState {p : Polynomial ℝ} {F : Matrix ι ι ℝ}
    (hF : F.IsHermitian) (htr : 0 < (Polynomial.aeval F p * Polynomial.aeval F p).trace) :
    IsRealDensityMatrix (polySqState p F) := by
  have hA : (Polynomial.aeval F p).IsHermitian :=
    cfc_polynomial p F hF.isSelfAdjoint ▸ (IsSelfAdjoint.cfc : (cfc (p.eval ·) F).IsHermitian)
  have hsq : (Polynomial.aeval F p * Polynomial.aeval F p).PosSemidef := by
    simpa only [hA.eq] using Matrix.posSemidef_conjTranspose_mul_self (Polynomial.aeval F p)
  exact ⟨polySqState_eq p F ▸ hsq.smul (inv_nonneg.mpr htr.le), by
    rw [polySqState_eq, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr.ne']⟩

/-- The constant polynomial `1` gives `uniformDensityMatrix ι`. -/
@[simp, scoped grind =]
theorem polySqState_one (F : Matrix ι ι ℝ) : polySqState 1 F = uniformDensityMatrix ι := by
  simp only [polySqState, map_one, Matrix.mul_one, Matrix.trace_one, uniformDensityMatrix]

/-- Real quantum relative entropy `S(Q ‖ Q₀) = Tr(Q * (log Q - log Q₀))` in nats. -/
noncomputable def realRelativeEntropy (Q Q₀ : Matrix ι ι ℝ) : ℝ :=
  (Q * (cfc Real.log Q - cfc Real.log Q₀)).trace

/-- Defining formula for `realRelativeEntropy Q Q₀`. -/
@[scoped grind =]
theorem realRelativeEntropy_eq (Q Q₀ : Matrix ι ι ℝ) :
    realRelativeEntropy Q Q₀ = (Q * (cfc Real.log Q - cfc Real.log Q₀)).trace := by rfl

/-- Relative entropy of any matrix with itself is `0`. -/
@[simp, scoped grind =]
theorem realRelativeEntropy_self (Q : Matrix ι ι ℝ) : realRelativeEntropy Q Q = 0 := by
  simp only [realRelativeEntropy, sub_self, Matrix.mul_zero, Matrix.trace_zero]

private theorem exp_cfc_log_eq_self {Q₀ : Matrix ι ι ℝ} (hQ₀ : Q₀.PosDef) :
    NormedSpace.exp (cfc Real.log Q₀) = Q₀ := by
  rw [← CFC.real_exp_eq_normedSpace_exp (a := cfc Real.log Q₀) IsSelfAdjoint.cfc,
    ← cfc_comp' Real.exp Real.log Q₀ Real.continuous_exp.continuousOn
      (continuousOn_spectrum_matrix Q₀ _)]
  exact (cfc_congr fun x hx =>
    let ⟨i, hi⟩ := hQ₀.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hx
    hi ▸ Real.exp_log (hQ₀.eigenvalues_pos i)).trans (cfc_id ℝ Q₀ hQ₀.isHermitian.isSelfAdjoint)

/-- Formula for `cfc Real.log (uniformDensityMatrix ι)` on a finite index type. -/
theorem cfc_log_uniformDensityMatrix :
    cfc Real.log (uniformDensityMatrix ι) = (-Real.log (Fintype.card ι)) • (1 : Matrix ι ι ℝ) := by
  rw [show uniformDensityMatrix ι = algebraMap ℝ (Matrix ι ι ℝ) ((Fintype.card ι : ℝ)⁻¹) by
    rw [Algebra.algebraMap_eq_smul_one, uniformDensityMatrix], cfc_algebraMap, Real.log_inv,
    Algebra.algebraMap_eq_smul_one]

/-- Relative entropy to the uniform state equals `Tr(Q * log Q) + log |ι|`. -/
theorem realRelativeEntropy_uniform_eq {Q : Matrix ι ι ℝ} (hQ : IsRealDensityMatrix Q) :
    realRelativeEntropy Q (uniformDensityMatrix ι) =
      (Q * cfc Real.log Q).trace + Real.log (Fintype.card ι) := by
  rw [realRelativeEntropy, cfc_log_uniformDensityMatrix, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hQ.trace_eq_one, smul_eq_mul, mul_one,
    sub_neg_eq_add]

/-- **Loewner domination bound on relative entropy** [LeeRaghavendraSteurer2015, p. 19]. -/
theorem realRelativeEntropy_uniform_le_log_of_le {Q : Matrix ι ι ℝ} (hQ : IsRealDensityMatrix Q)
    {c : ℝ} (hle : Q ≤ c • uniformDensityMatrix ι) :
    realRelativeEntropy Q (uniformDensityMatrix ι) ≤ Real.log c := by
  have : Nonempty ι := hQ.nonempty
  have hc : 0 < c := by
    have htr := (Matrix.le_iff.mp hle).trace_nonneg
    rw [Matrix.trace_sub, Matrix.trace_smul, trace_uniformDensityMatrix, hQ.trace_eq_one,
      smul_eq_mul, mul_one] at htr
    linarith
  have hH := hQ.posSemidef.isHermitian
  have heig := hH.le_smul_one_iff_eigenvalues_le.mp (show Q ≤ (c / Fintype.card ι) • 1 by
    simpa only [uniformDensityMatrix, smul_smul, div_eq_mul_inv] using hle)
  have hQlog : (Q * cfc Real.log Q).trace =
      ∑ i, hH.eigenvalues i * Real.log (hH.eigenvalues i) := by
    have hm := cfc_id ℝ Q hH.isSelfAdjoint ▸ (cfc_mul id Real.log Q
      (continuousOn_spectrum_matrix Q _) (continuousOn_spectrum_matrix Q _)).symm
    simpa only [hm, id_eq, RCLike.re_to_real] using hH.re_trace_cfc (fun x : ℝ => x * Real.log x)
  have hsum1 : ∑ i, hH.eigenvalues i = 1 :=
    ((cfc_id ℝ Q hH.isSelfAdjoint ▸ hH.re_trace_cfc id).symm.trans (by
      rw [RCLike.re_to_real, hQ.trace_eq_one]))
  have hbd := (Finset.sum_le_sum (g := fun i => hH.eigenvalues i * Real.log (c / Fintype.card ι))
    fun i _ => (hQ.posSemidef.eigenvalues_nonneg i).eq_or_lt.elim
      (fun h0 => by rw [← h0, zero_mul, zero_mul])
      (fun hp => mul_le_mul_of_nonneg_left (Real.log_le_log hp (heig i)) hp.le)).trans_eq
    (by rw [← Finset.sum_mul, hsum1, one_mul, Real.log_div hc.ne'
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)])
  rw [realRelativeEntropy_uniform_eq hQ, hQlog]
  linarith

/-- **Nonnegativity of real quantum relative entropy** (Klein's / Gibbs' inequality). -/
theorem realRelativeEntropy_nonneg {Q Q₀ : Matrix ι ι ℝ}
    (hQ : IsRealDensityMatrix Q) (hQ₀ : Q₀.PosDef) (hQ₀_tr : Q₀.trace = 1) :
    0 ≤ realRelativeEntropy Q Q₀ := by
  have hnn := Cslib.Quantum.relativeEntropyReal_nonneg
    ⟨ofRealHom_posSemidef hQ.posSemidef, by
      rw [ofRealHom_trace, hQ.trace_eq_one, Complex.ofReal_one]⟩
    ⟨ofRealHom_posSemidef hQ₀.posSemidef, by rw [ofRealHom_trace, hQ₀_tr, Complex.ofReal_one]⟩
    fun v hv => (show v = 0 by
      rw [← Matrix.one_mulVec v, ← map_one ofRealHom,
        ← Matrix.nonsing_inv_mul Q₀ ((Matrix.isUnit_iff_isUnit_det Q₀).mp hQ₀.isUnit),
        map_mul, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]).symm ▸ Matrix.mulVec_zero _
  rwa [Cslib.Quantum.relativeEntropyReal, ← ofRealHom_cfc hQ.posSemidef.isHermitian,
    ← ofRealHom_cfc hQ₀.isHermitian, ← map_sub, ← map_mul, ofRealHom_trace,
    Complex.ofReal_re] at hnn

/-- Relative entropy with respect to the uniform state is always nonnegative. -/
theorem realRelativeEntropy_uniform_nonneg {Q : Matrix ι ι ℝ} (hQ : IsRealDensityMatrix Q) :
    0 ≤ realRelativeEntropy Q (uniformDensityMatrix ι) :=
  let _ : Nonempty ι := hQ.nonempty
  realRelativeEntropy_nonneg hQ posDef_uniformDensityMatrix trace_uniformDensityMatrix

/-- **Gibbs variational inequality** over `ℝ`: `Tr(Q * M) - Tr(Q * log Q) ≤ log Tr(exp M)`. -/
theorem trace_mul_sub_log_le_log_trace_exp {Q M : Matrix ι ι ℝ} (hQ : IsRealDensityMatrix Q)
    (hM : M.IsHermitian) :
    (Q * M).trace - (Q * cfc Real.log Q).trace ≤ Real.log (NormedSpace.exp M).trace := by
  have : Nonempty ι := hQ.nonempty
  have hnn := realRelativeEntropy_nonneg hQ (posDef_gibbsState hM)
    (isRealDensityMatrix_gibbsState hM).trace_eq_one
  rw [realRelativeEntropy, cfc_log_gibbsState hM, sub_sub_eq_add_sub, Matrix.mul_sub,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_smul, hQ.trace_eq_one, smul_eq_mul, mul_one] at hnn
  linarith

end RealDensity

/-! ### 2. PSD factorization rescaling (Lemma 2.1) and scaling (Theorem 3.3) -/

private theorem expect_matrix_eq_inv_card_smul {ι : Type*} [Fintype ι] {r : ℕ}
    (f : ι → Matrix (Fin r) (Fin r) ℝ) :
    𝔼 i : ι, f i = ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, f i := by
  rw [Finset.expect, Finset.card_univ, ← NNRat.cast_smul_eq_nnqsmul ℝ, NNRat.cast_inv,
    NNRat.cast_natCast]

/-- Congruence invariance of the trace pairing for invertible `E`. -/
theorem trace_conj_inv_mul_conj {r : ℕ} {E X Y : Matrix (Fin r) (Fin r) ℝ} (hE : IsUnit E.det) :
    (E⁻¹ * X * (E⁻¹)ᵀ * (Eᵀ * Y * E)).trace = (X * Y).trace := by
  rw [show E⁻¹ * X * (E⁻¹)ᵀ * (Eᵀ * Y * E) = (E⁻¹ * X * ((E⁻¹)ᵀ * Eᵀ) * Y) * E by
      simp only [Matrix.mul_assoc],
    ← Matrix.transpose_mul, Matrix.mul_nonsing_inv E hE, Matrix.transpose_one, Matrix.mul_one,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv E hE,
    Matrix.one_mul]

/-- Every real symmetric PSD matrix satisfies `A ≤ Tr(A) • 1` in the Loewner order. -/
theorem posSemidef_le_trace_smul_one {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.PosSemidef) : A ≤ A.trace • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  have ht := cfc_id ℝ A hA.isHermitian.isSelfAdjoint ▸ hA.isHermitian.re_trace_cfc id
  rw [RCLike.re_to_real] at ht
  exact hA.isHermitian.le_smul_one_iff_eigenvalues_le.mpr fun i =>
    ht ▸ Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)

private theorem sqrt_transpose {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq

/-- Quadratic-form trace bound for PSD conjugation. -/
theorem sqrt_mulVec_dotProduct_posSemidef_le {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (v : Fin r → ℝ) :
    (CFC.sqrt A *ᵥ v) ⬝ᵥ B *ᵥ (CFC.sqrt A *ᵥ v) ≤ (A * B).trace * (v ⬝ᵥ v) := by
  have hAs := sqrt_transpose A
  rw [show (CFC.sqrt A *ᵥ v) ⬝ᵥ B *ᵥ (CFC.sqrt A *ᵥ v) =
      v ⬝ᵥ (CFC.sqrt A * B * CFC.sqrt A) *ᵥ v by
      rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm, hAs,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc],
    ← show (CFC.sqrt A * B * CFC.sqrt A).trace = (A * B).trace by
      rw [Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self A hA.nonneg]]
  simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] using (Matrix.le_iff.mp (posSemidef_le_trace_smul_one <| by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hAs] using
        hB.mul_mul_conjTranspose_same (CFC.sqrt A))).dotProduct_mulVec_nonneg v

/-- For real symmetric PSD `A`, `‖toEuclideanCLM A‖ ≤ c` iff `A ≤ c • 1`. -/
theorem posSemidef_opNorm_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ c ↔ A ≤ c • (1 : Matrix ι ι ℝ) := by
  rw [IsHermitian.opNorm_toEuclideanCLM_le_iff hA.isHermitian hc,
    hA.isHermitian.le_smul_one_iff_eigenvalues_le]
  exact forall_congr' fun i => by rw [abs_of_nonneg (hA.eigenvalues_nonneg i)]

private theorem inv_norm_smul_mem_closedBall {r : ℕ} {v : EuclideanSpace ℝ (Fin r)} (hv : v ≠ 0) :
    ‖v‖⁻¹ • v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- If `‖A v‖² ≤ s` on the closed unit ball, then `A * Aᵀ ≤ s • 1`. -/
theorem mul_transpose_le_of_ball_norm_sq_le {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) {s : ℝ}
    (hA : ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) 1,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖ ^ 2 ≤ s) :
    A * Aᵀ ≤ s • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  have hs : 0 ≤ s := (sq_nonneg _).trans (hA 0 (Metric.mem_closedBall_self zero_le_one))
  have hnorm : ‖A‖ ≤ Real.sqrt s := ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg s)
    fun v => by
      by_cases hv : v = 0
      · simp [hv]
      · have h1 := Real.le_sqrt_of_sq_le (hA _ (inv_norm_smul_mem_closedBall hv))
        rwa [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (norm_pos_iff.mpr hv),
          mul_comm] at h1
  refine (posSemidef_opNorm_le_iff (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial]
    using Matrix.posSemidef_self_mul_conjTranspose A) hs).mp ?_
  rw [Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.star_eq_conjTranspose, show A * star A = star (star A) * star A by simp,
    CStarRing.norm_star_mul_self, norm_star]
  exact (mul_le_mul hnorm hnorm (norm_nonneg A) (Real.sqrt_nonneg s)).trans_eq
    (Real.mul_self_sqrt hs)

/-- **Maximum-determinant / Auerbach basis bound** on a compact spanning set in `ℝ^k`. -/
theorem exists_maxDet_basis_bound {k : ℕ} {S : Set (EuclideanSpace ℝ (Fin k))}
    (hS_cpt : IsCompact S) (hspan : Submodule.span ℝ S = ⊤) :
    ∃ (e : Fin k → EuclideanSpace ℝ (Fin k)) (E : Matrix (Fin k) (Fin k) ℝ),
      (∀ a, e a ∈ S) ∧ E = Matrix.of (fun p a => (e a).ofLp p) ∧ IsUnit E.det ∧
      ∀ u ∈ S, ∀ ℓ : Fin k, |(E⁻¹ *ᵥ u.ofLp) ℓ| ≤ 1 := by
  obtain ⟨s, hsS, hspan_s, hlin⟩ := exists_linearIndependent ℝ S
  have : Finite s := hlin.finite
  have : Fintype s := Fintype.ofFinite s
  let eqv : Fin k ≃ s := (Fintype.equivFinOfCardEq (by
    simpa only [finrank_euclideanSpace_fin] using (Module.finrank_eq_card_basis (Module.Basis.mk
      hlin (by simp only [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan_s, hspan,
        le_refl]))).symm)).symm
  let mat (f : Fin k → EuclideanSpace ℝ (Fin k)) := Matrix.of fun p a => (f a).ofLp p
  have hdet0 : 0 < |(mat fun a => (eqv a).val).det| := abs_pos.mpr fun h0 =>
    let ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    hv0 (funext fun a => Fintype.linearIndependent_iff.mp (hlin.comp eqv eqv.injective) v
      (WithLp.ofLp_injective 2 <| funext fun p => by
        simpa only [Matrix.mulVec, dotProduct, mat, Matrix.of_apply, Pi.zero_apply, WithLp.ofLp_sum,
          Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero,
          Function.comp_apply, mul_comm] using congrFun hMv p) a)
  obtain ⟨e, heP, hmax⟩ := (isCompact_univ_pi fun _ : Fin k => hS_cpt).exists_isMaxOn
    ⟨fun a => (eqv a).val, fun a _ => hsS (eqv a).property⟩
    ((Continuous.matrix_det (continuous_pi fun p => continuous_pi fun a =>
      (EuclideanSpace.proj p).continuous.comp (continuous_apply a))).abs).continuousOn
  have hE_pos : 0 < |(mat e).det| := hdet0.trans_le (hmax fun a _ => hsS (eqv a).property)
  have hE_unit : IsUnit (mat e).det := isUnit_iff_ne_zero.mpr (abs_pos.mp hE_pos)
  refine ⟨e, mat e, fun a => heP a (Set.mem_univ a), rfl, hE_unit, fun u hu ℓ =>
    (mul_le_iff_le_one_right hE_pos).mp ?_⟩
  have hcr := congrArg ((mat e)⁻¹ *ᵥ ·) (by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hE_unit, Matrix.one_mulVec, Matrix.mulVec_cramer] :
        mat e *ᵥ ((mat e).det • ((mat e)⁻¹ *ᵥ u.ofLp)) = mat e *ᵥ (mat e).cramer u.ofLp)
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hE_unit, Matrix.one_mulVec] at hcr
  rw [← abs_mul,
    show (mat e).det * ((mat e)⁻¹ *ᵥ u.ofLp) ℓ = (mat (Function.update e ℓ u)).det by
      rw [show mat (Function.update e ℓ u) = (mat e).updateCol ℓ u.ofLp from Matrix.ext fun _ a =>
        by by_cases ha : a = ℓ <;> simp [mat, ha]]
      simpa only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] using congrFun hcr ℓ]
  exact hmax fun a _ => by by_cases ha : a = ℓ <;> simp [ha, hu, heP a (Set.mem_univ a)]

private theorem starProjection_matrix_stabilizes_posSemidef {m : Type*} {r : ℕ}
    (L : m → Matrix (Fin r) (Fin r) ℝ) (hL : ∀ i, (L i).PosSemidef) :
    let W := Submodule.span ℝ
      (⋃ i : m, toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (L i)) '' Metric.closedBall 0 1)
    ∃ PW : Matrix (Fin r) (Fin r) ℝ,
      PWᵀ = PW ∧ (∀ v ∈ Wᗮ, PW *ᵥ v.ofLp = 0) ∧ (∀ i, PW * L i = L i ∧ L i * PW = L i) := by
  intro W
  let PW := Matrix.of fun p q => (W.starProjection (EuclideanSpace.single q 1)).ofLp p
  have hsym : PWᵀ = PW := Matrix.ext fun p q => by
    simpa only [PW, transpose_apply, of_apply, EuclideanSpace.inner_single_left, map_one,
      one_mul] using (real_inner_comm _ _).symm.trans
        (W.inner_starProjection_left_eq_right (.single p 1) (.single q 1))
  have horth (v : EuclideanSpace ℝ (Fin r)) (hv : v ∈ Wᗮ) : PW *ᵥ v.ofLp = 0 := funext fun p => by
    have h0 := (Submodule.mem_orthogonal W v).mp hv _ (W.starProjection_apply_mem (.single p 1))
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h0
    rw [← hsym]
    simpa only [mulVec, dotProduct, transpose_apply, PW, of_apply, star_trivial,
      Pi.zero_apply] using h0
  have hL_right (i : m) : L i * PW = L i := Matrix.ext fun p q => by
    set w := EuclideanSpace.single q (1 : ℝ) - W.starProjection (EuclideanSpace.single q 1)
    set u := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (L i)) w
    have hAw : u = 0 := by_contra fun hu0 => hu0 <| (inner_self_eq_zero (𝕜 := ℝ)).mp <| by
      have h0 := W.starProjection_inner_eq_zero (.single q 1) (toEuclideanCLM (𝕜 := ℝ)
        (CFC.sqrt (L i)) u) <| by
          rw [← smul_inv_smul₀ (norm_ne_zero_iff.mpr hu0) u, map_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_iUnion.mpr ⟨i, _, inv_norm_smul_mem_closedBall hu0, rfl⟩))
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
        ofLp_toEuclideanCLM, dotProduct_mulVec, ← mulVec_transpose, sqrt_transpose] at h0
      simpa only [u, w, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        ofLp_toEuclideanCLM] using h0
    have hSw : CFC.sqrt (L i) *ᵥ w.ofLp = 0 := by
      simpa only [u, ofLp_toEuclideanCLM, WithLp.ofLp_zero] using congrArg WithLp.ofLp hAw
    have h0 : L i *ᵥ w.ofLp = 0 := by
      rw [← CFC.sqrt_mul_sqrt_self _ (hL i).nonneg, ← mulVec_mulVec, hSw, mulVec_zero]
    exact Eq.symm (show L i p q = (L i *ᵥ (W.starProjection (.single q 1)).ofLp) p by
      simpa only [w, WithLp.ofLp_sub, mulVec_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero,
        PiLp.ofLp_single, mulVec_single, MulOpposite.op_one, one_smul,
        col_apply] using congrFun h0 p)
  exact ⟨PW, hsym, horth, fun i => ⟨by
    rw [← hsym, ← (show (L i)ᵀ = L i from conjTranspose_eq_transpose_of_trivial (A := L i) ▸
      (hL i).isHermitian.eq), ← transpose_mul, hL_right i], hL_right i⟩⟩

private theorem isCompact_span_union_orthogonal_ball {r : ℕ} {S₀ : Set (EuclideanSpace ℝ (Fin r))}
    (hS₀ : IsCompact S₀) :
    let S := S₀ ∪ (Metric.closedBall 0 1 ∩ ((Submodule.span ℝ S₀)ᗮ : Set _))
    IsCompact S ∧ Submodule.span ℝ S = ⊤ := by
  refine ⟨hS₀.union ((isCompact_closedBall 0 1).inter_right
      (Submodule.span ℝ S₀).isClosed_orthogonal), eq_top_iff.mpr fun x _ => ?_⟩
  rw [← Submodule.starProjection_add_starProjection_orthogonal (K := Submodule.span ℝ S₀) x]
  set y := (Submodule.span ℝ S₀)ᗮ.starProjection x
  exact Submodule.add_mem _ (Submodule.span_mono Set.subset_union_left
    (Submodule.starProjection_apply_mem _ x)) <| (eq_or_ne y 0).elim
      (fun hy => hy.symm ▸ Submodule.zero_mem _) fun hy =>
        smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) y ▸ Submodule.smul_mem _ _
          (Submodule.subset_span (Or.inr ⟨inv_norm_smul_mem_closedBall hy,
            Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ x)⟩))

private theorem balanced_of_pos_realPsdFactorization {m n : Type*} [Finite m]
    {M : Matrix m n ℝ} {r : ℕ} (hr : 0 < r) (F : RealPsdFactorization M r)
    {B : ℝ} (hBpos : 0 < B) (hM_le : ∀ i j, M i j ≤ B) :
    ∃ G : RealPsdFactorization M r,
      (∀ i, G.left i ≤ ((r : ℝ) ^ 2 * B) • (1 : Matrix (Fin r) (Fin r) ℝ)) ∧
      (∀ j, (G.right j).trace ≤ 1) := by
  obtain ⟨PW, hPW_sym, hPW_orth, hPW_L⟩ :=
    starProjection_matrix_stabilizes_posSemidef F.left F.left_posSemidef
  obtain ⟨hS_cpt, hS_span⟩ := isCompact_span_union_orthogonal_ball <| isCompact_iUnion fun i =>
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin r)) 1).image
      (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (F.left i))).continuous
  obtain ⟨e, E, heS, hEeq, hE_unit, hcramer⟩ := exists_maxDet_basis_bound hS_cpt hS_span
  have hc_pos : 0 < (r : ℝ) * B := mul_pos (Nat.cast_pos.mpr hr) hBpos
  let Rj (j : n) := PW * F.right j * PW
  have hRj_psd (j) : (Rj j).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hPW_sym] using
      (F.right_posSemidef j).mul_mul_conjTranspose_same PW
  have hLR_tr (i) (j) : (F.left i * Rj j).trace = M i j := by
    rw [← mul_assoc, trace_mul_cycle, (hPW_L i).1, ← mul_assoc, (hPW_L i).2, F.trace_mul_eq]
  refine ⟨⟨fun i => ((r : ℝ) * B) • (E⁻¹ * F.left i * (E⁻¹)ᵀ),
    fun j => ((r : ℝ) * B)⁻¹ • (Eᵀ * Rj j * E),
    fun i => (conjTranspose_eq_transpose_of_trivial (A := E⁻¹) ▸
      (F.left_posSemidef i).mul_mul_conjTranspose_same E⁻¹).smul hc_pos.le,
    fun j => (conjTranspose_eq_transpose_of_trivial (A := E) ▸
      (hRj_psd j).conjTranspose_mul_mul_same E).smul (inv_nonneg.mpr hc_pos.le),
    fun i j => by rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul,
      trace_conj_inv_mul_conj hE_unit, hLR_tr i j]⟩, fun i => ?_, fun j => ?_⟩
  · have hle_r : E⁻¹ * F.left i * (E⁻¹)ᵀ ≤ (r : ℝ) • 1 :=
      (show (E⁻¹ * CFC.sqrt (F.left i)) * (E⁻¹ * CFC.sqrt (F.left i))ᵀ = E⁻¹ * F.left i * (E⁻¹)ᵀ by
        rw [transpose_mul, sqrt_transpose, mul_assoc, ← mul_assoc (CFC.sqrt _),
          CFC.sqrt_mul_sqrt_self _ (F.left_posSemidef i).nonneg, mul_assoc]) ▸
      mul_transpose_le_of_ball_norm_sq_le _ fun v hv => (EuclideanSpace.real_norm_sq_eq _).trans_le
        <| (Finset.sum_le_sum (g := fun _ : Fin r => (1 : ℝ)) fun ℓ _ => by
          simpa only [ofLp_toEuclideanCLM, mulVec_mulVec] using (sq_le_one_iff_abs_le_one _).mpr
            (hcramer _ (Or.inl (Set.mem_iUnion.mpr ⟨i, v, hv, rfl⟩)) ℓ)).trans_eq (by simp)
    exact Matrix.le_iff.mpr <| by simpa only [smul_sub, smul_smul,
      show (r : ℝ) * B * r = (r : ℝ) ^ 2 * B by ring] using (Matrix.le_iff.mp hle_r).smul hc_pos.le
  · rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ hc_pos, mul_one, mul_assoc Eᵀ, trace_mul_comm Eᵀ,
      mul_assoc (Rj j), show (Rj j * (E * Eᵀ)).trace = ∑ ℓ, (e ℓ).ofLp ⬝ᵥ Rj j *ᵥ (e ℓ).ofLp by
        simpa only [transpose_transpose, show ∀ ℓ, Eᵀ ℓ = (e ℓ).ofLp from fun ℓ =>
          funext fun p => by simp [hEeq]] using trace_mul_transpose_mul_eq_sum (Rj j) Eᵀ]
    refine (Finset.sum_le_sum (g := fun _ : Fin r => B) fun ℓ _ => ?_).trans_eq (by simp)
    rcases heS ℓ with hS0 | ⟨_, horth⟩
    · obtain ⟨i, v, hv, hev⟩ := Set.mem_iUnion.mp hS0
      exact hev ▸ ofLp_toEuclideanCLM (CFC.sqrt (F.left i)) v ▸
        (sqrt_mulVec_dotProduct_posSemidef_le (F.left_posSemidef i) (hRj_psd j) v.ofLp).trans <|
        (hLR_tr i j).symm ▸ (mul_le_of_le_one_right (F.nonneg i j) <| by
          simpa only [dotProduct, sq] using (EuclideanSpace.norm_le_one_iff_sum_sq_le_one v).mp
            (by simpa only [Metric.mem_closedBall, dist_zero_right] using hv)).trans (hM_le i j)
    · simp [Rj, mul_assoc, ← mulVec_mulVec, hPW_orth (e ℓ) horth, hBpos.le]

private theorem eq_zero_of_psd_zero {m n : Type*} {M : Matrix m n ℝ} {r : ℕ} {B : ℝ}
    (F : RealPsdFactorization M r) (hM_le : ∀ i j, M i j ≤ B) (h0 : r = 0 ∨ B = 0)
    (i : m) (j : n) : M i j = 0 :=
  h0.elim (fun hr0 => by
      subst hr0
      simpa only [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] using
        (F.trace_mul_eq i j).symm)
    (fun hB0 => le_antisymm (hB0 ▸ hM_le i j) (F.nonneg i j))

/-- **LRS15 Lemma 2.1 (Factorization rescaling)** [LeeRaghavendraSteurer2015, p. 14]. -/
theorem exists_balanced_realPsdFactorization {m n : Type*} [Finite m] {M : Matrix m n ℝ} {r : ℕ}
    (hM_fac : HasRealPsdFactorization M r) {B : ℝ} (hB : 0 ≤ B) (hM_le : ∀ i j, M i j ≤ B) :
    ∃ G : RealPsdFactorization M r, (∀ i, G.left i ≤ ((r : ℝ) ^ 2 * B) • 1) ∧
      (∀ j, (G.right j).trace ≤ 1) := by
  obtain ⟨F⟩ := hasRealPsdFactorization_iff.mp hM_fac
  by_cases h0 : r = 0 ∨ B = 0
  · exact ⟨⟨0, 0, fun _ => .zero, fun _ => .zero, fun i j => by
        simp [eq_zero_of_psd_zero F hM_le h0 i j]⟩,
      fun _ => Matrix.le_iff.mpr (by simpa using PosSemidef.one.smul (by positivity)),
      fun _ => by simp⟩
  · exact balanced_of_pos_realPsdFactorization (Nat.pos_of_ne_zero (not_or.mp h0).1) F
      (lt_of_le_of_ne hB (Ne.symm (not_or.mp h0).2)) hM_le

/-- Scaled approximate real PSD factorization [LeeRaghavendraSteurer2015, Theorem 3.3, p. 18]. -/
structure ScaledRealPsdFactorization {m n : Type*} [Fintype m]
    (M : Matrix m n ℝ) (r : ℕ) (B η : ℝ) where
  /-- Left PSD factors `P_i` averaging to the identity. -/
  left : m → Matrix (Fin r) (Fin r) ℝ
  /-- Right PSD factors `Q_j` bounded by a multiple of the uniform density matrix. -/
  right : n → Matrix (Fin r) (Fin r) ℝ
  /-- Every left factor is real symmetric positive semidefinite. -/
  left_posSemidef : ∀ i, (left i).PosSemidef
  /-- Every right factor is real symmetric positive semidefinite. -/
  right_posSemidef : ∀ j, (right j).PosSemidef
  /-- Lower approximation bound `M i j ≤ Tr(P_i Q_j)`. -/
  le_trace_mul : ∀ i j, M i j ≤ (left i * right j).trace
  /-- Upper approximation bound `Tr(P_i Q_j) ≤ M i j + η * B`. -/
  trace_mul_le : ∀ i j, (left i * right j).trace ≤ M i j + η * B
  /-- Uniform average of left factors equals the identity: `𝔼_i P_i = 1`. -/
  expect_left : 𝔼 i, left i = 1
  /-- Spectral norm bound on left factors: `P_i ≤ (2 * r^2 / η) • 1`. -/
  left_le : ∀ i, left i ≤ (2 * (r : ℝ) ^ 2 / η) • (1 : Matrix (Fin r) (Fin r) ℝ)
  /-- Trace bound on right factors: `Tr(Q_j) ≤ B * (η + r^2)`. -/
  trace_right_le : ∀ j, (right j).trace ≤ B * (η + (r : ℝ) ^ 2)

attribute [simp, scoped grind =] ScaledRealPsdFactorization.expect_left

/-- Derived Loewner bound on right factors in terms of `uniformDensityMatrix (Fin r)`. -/
theorem ScaledRealPsdFactorization.right_le_smul_uniform {m n : Type*} [Fintype m]
    {M : Matrix m n ℝ} {r : ℕ} {B η : ℝ} (S : ScaledRealPsdFactorization M r B η) (j : n) :
    S.right j ≤ (B * (η + (r : ℝ) ^ 2) * r) • uniformDensityMatrix (Fin r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Matrix.le_iff.mpr <| (Subsingleton.elim _ (0 : Matrix (Fin 0) (Fin 0) ℝ) :
      _ - S.right j = 0).symm ▸ PosSemidef.zero
  rw [show (B * (η + (r : ℝ) ^ 2) * r) • uniformDensityMatrix (Fin r) =
      (B * (η + (r : ℝ) ^ 2)) • (1 : Matrix (Fin r) (Fin r) ℝ) by
    rw [uniformDensityMatrix, Fintype.card_fin, smul_smul, mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hr.ne'), mul_one]]
  exact (posSemidef_le_trace_smul_one (S.right_posSemidef j)).trans <| Matrix.le_iff.mpr <| by
    rw [← sub_smul]
    exact PosSemidef.one.smul (sub_nonneg.mpr (S.trace_right_le j))

/-- Derived Euclidean operator-norm bound on left factors of a `ScaledRealPsdFactorization`. -/
theorem ScaledRealPsdFactorization.opNorm_left_le {m n : Type*} [Fintype m] {M : Matrix m n ℝ}
    {r : ℕ} {B η : ℝ} (S : ScaledRealPsdFactorization M r B η) (i : m) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S.left i)‖ ≤ 2 * (r : ℝ) ^ 2 / η := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Subsingleton.elim (S.left i) 0, map_zero, norm_zero]
    simp
  · have hc : 0 ≤ 2 * (r : ℝ) ^ 2 / η := by
      have h0 := (Matrix.le_iff.mp (S.left_le i)).diag_nonneg (i := ⟨0, hr⟩)
      have h1 := (S.left_posSemidef i).diag_nonneg (i := ⟨0, hr⟩)
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at h0
      linarith
    exact (posSemidef_opNorm_le_iff (S.left_posSemidef i) hc).mpr (S.left_le i)

private theorem posDef_sqrt_whitening {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef) :
    let S := CFC.sqrt A
    Sᵀ = S ∧ (S⁻¹)ᵀ = S⁻¹ ∧ S * S = A ∧ IsUnit S.det ∧ S⁻¹ * A * S⁻¹ = 1 := by
  intro S
  have hS_pd : S.PosDef := (IsStrictlyPositive.sqrt A hA.isStrictlyPositive).posDef
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hS_sym : Sᵀ = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_pd.isHermitian.eq
  have hSu : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_pd.isUnit
  exact ⟨hS_sym, by rw [Matrix.transpose_nonsing_inv, hS_sym], hS_sq, hSu, by
    rw [← hS_sq, ← Matrix.mul_assoc S⁻¹ S, Matrix.nonsing_inv_mul S hSu, Matrix.one_mul,
      Matrix.mul_nonsing_inv S hSu]⟩

private theorem exists_scale_positive_realPsdFactorization {m n : Type*} [Fintype m] [Nonempty m]
    {M : Matrix m n ℝ} {r : ℕ} (hr : 0 < r) (G : RealPsdFactorization M r)
    {B η : ℝ} (hBpos : 0 < B) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hG_left : ∀ i, G.left i ≤ ((r : ℝ) ^ 2 * B) • (1 : Matrix (Fin r) (Fin r) ℝ))
    (hG_right : ∀ j, (G.right j).trace ≤ 1) :
    Nonempty (ScaledRealPsdFactorization M r B η) := by
  let A : Matrix (Fin r) (Fin r) ℝ := (η * B) • 1 + 𝔼 i : m, G.left i
  have hηB : 0 < η * B := mul_pos hη0 hBpos
  have hpsd_exp {f : m → Matrix (Fin r) (Fin r) ℝ} (hf : ∀ i, (f i).PosSemidef) :
      (𝔼 i, f i).PosSemidef := expect_matrix_eq_inv_card_smul f ▸
    (Matrix.posSemidef_sum _ fun i _ => hf i).smul (by positivity)
  have hA_hi : A ≤ (η * B + (r : ℝ) ^ 2 * B) • (1 : Matrix (Fin r) (Fin r) ℝ) := Matrix.le_iff.mpr
    <| by simpa only [A, add_smul, add_sub_add_left_eq_sub, Finset.expect_sub_distrib,
      Fintype.expect_const] using hpsd_exp fun i => Matrix.le_iff.mp (hG_left i)
  set S : Matrix (Fin r) (Fin r) ℝ := CFC.sqrt A
  obtain ⟨hS_sym, hS_inv_sym, hS_sq, hSu, hSAS⟩ :
      Sᵀ = S ∧ (S⁻¹)ᵀ = S⁻¹ ∧ S * S = A ∧ IsUnit S.det ∧ S⁻¹ * A * S⁻¹ = 1 :=
    posDef_sqrt_whitening ((PosDef.one.smul hηB).add_posSemidef (hpsd_exp G.left_posSemidef))
  have htr (i : m) (j : n) : (S⁻¹ * ((η * B) • 1 + G.left i) * S⁻¹ * (S * G.right j * S)).trace =
      M i j + η * B * (G.right j).trace := by
    rw [show S⁻¹ * ((η * B) • 1 + G.left i) * S⁻¹ * (S * G.right j * S) =
        S⁻¹ * ((η * B) • 1 + G.left i) * (S⁻¹)ᵀ * (Sᵀ * G.right j * S) by rw [hS_inv_sym, hS_sym],
      trace_conj_inv_mul_conj hSu, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, G.trace_mul_eq i j, add_comm]
  refine ⟨⟨fun i => S⁻¹ * ((η * B) • 1 + G.left i) * S⁻¹, fun j => S * G.right j * S,
    fun i => by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hS_inv_sym] using
      ((PosSemidef.one.smul hηB.le).add (G.left_posSemidef i)).mul_mul_conjTranspose_same S⁻¹,
    fun j => by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hS_sym] using
      (G.right_posSemidef j).mul_mul_conjTranspose_same S,
    fun i j => htr i j ▸ le_add_of_nonneg_right
      (mul_nonneg hηB.le (G.right_posSemidef j).trace_nonneg),
    fun i j => htr i j ▸ add_le_add_right (mul_le_of_le_one_right hηB.le (hG_right j)) _,
    by rw [expect_matrix_eq_inv_card_smul, ← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.smul_mul,
        ← Matrix.mul_smul, ← expect_matrix_eq_inv_card_smul, Finset.expect_add_distrib,
        Fintype.expect_const, hSAS],
    fun i => ?_, fun j => ?_⟩⟩
  · have hA_lo : (η * B) • 1 + G.left i ≤ (2 * (r : ℝ) ^ 2 / η) • A := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
      have hsc : η * B + (r : ℝ) ^ 2 * B ≤ (2 * (r : ℝ) ^ 2 / η) * (η * B) := by
        rw [show (2 * (r : ℝ) ^ 2 / η) * (η * B) = 2 * (r : ℝ) ^ 2 * B by field_simp [hη0.ne']]
        nlinarith [sq_nonneg ((r : ℝ) - 1)]
      have h1 : (η * B) • 1 + G.left i ≤ (η * B + (r : ℝ) ^ 2 * B) • 1 := Matrix.le_iff.mpr <| by
        simpa only [add_smul, add_sub_add_left_eq_sub] using Matrix.le_iff.mp (hG_left i)
      have h2 : (η * B + (r : ℝ) ^ 2 * B) • (1 : Matrix (Fin r) (Fin r) ℝ) ≤
          (2 * (r : ℝ) ^ 2 / η * (η * B)) • 1 := Matrix.le_iff.mpr <| by
        rw [← sub_smul]
        exact PosSemidef.one.smul (sub_nonneg.mpr hsc)
      exact (h1.trans h2).trans <| Matrix.le_iff.mpr <| by
        simpa only [A, smul_add, smul_smul, add_sub_cancel_left] using
          (hpsd_exp G.left_posSemidef).smul (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) ^ 2 / η)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hS_inv_sym, Matrix.mul_smul,
      Matrix.smul_mul, hSAS] using conj_le_conj hA_lo S⁻¹
  · rw [Matrix.trace_mul_cycle, hS_sq]
    have hnn := (Matrix.le_iff.mp hA_hi).trace_mul_nonneg (G.right_posSemidef j)
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul] at hnn
    exact (sub_nonneg.mp hnn).trans <|
      (mul_le_of_le_one_right (by positivity) (hG_right j)).trans_eq (by ring)

/-- **LRS15 Theorem 3.3 (PSD factorization scaling)** [LeeRaghavendraSteurer2015, p. 18]. -/
theorem exists_scaledRealPsdFactorization {m n : Type*} [Fintype m] [Nonempty m]
    {M : Matrix m n ℝ} {r : ℕ} (hM_fac : HasRealPsdFactorization M r)
    {B η : ℝ} (hM_le : ∀ i j, M i j ≤ B) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    Nonempty (ScaledRealPsdFactorization M r B η) := by
  have hone : (1 : Matrix (Fin r) (Fin r) ℝ) ≤ (2 * (r : ℝ) ^ 2 / η) • 1 := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact Matrix.le_iff.mpr <|
        (Subsingleton.elim (_ - 1) (0 : Matrix (Fin 0) (Fin 0) ℝ)).symm ▸ PosSemidef.zero
    · have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
      exact Matrix.le_iff.mpr <| (show (2 * (r : ℝ) ^ 2 / η) • (1 : Matrix (Fin r) (Fin r) ℝ) - 1 =
          (2 * (r : ℝ) ^ 2 / η - 1) • 1 by rw [sub_smul, one_smul]) ▸ PosSemidef.one.smul
        (sub_nonneg.mpr ((le_div_iff₀ hη0).mpr (by nlinarith : 1 * η ≤ 2 * (r : ℝ) ^ 2)))
  by_cases hn : IsEmpty n
  · exact ⟨⟨fun _ => 1, isEmptyElim, fun _ => PosSemidef.one, isEmptyElim,
      fun _ => isEmptyElim, fun _ => isEmptyElim, Fintype.expect_one, fun _ => hone, isEmptyElim⟩⟩
  obtain ⟨j₀⟩ := not_isEmpty_iff.mp hn
  have hB : 0 ≤ B := (hM_fac.nonneg (Classical.arbitrary m) j₀).trans (hM_le _ j₀)
  obtain ⟨G, hG_left, hG_right⟩ := exists_balanced_realPsdFactorization hM_fac hB hM_le
  by_cases h0 : r = 0 ∨ B = 0
  · exact ⟨⟨fun _ => 1, fun _ => 0, fun _ => PosSemidef.one, fun _ => PosSemidef.zero,
      fun i j => by simp [eq_zero_of_psd_zero G hM_le h0 i j],
      fun i j => by simp [eq_zero_of_psd_zero G hM_le h0 i j, mul_nonneg hη0.le hB],
      Fintype.expect_one, fun _ => hone,
      fun _ => by simp [mul_nonneg hB (by positivity : 0 ≤ η + (r : ℝ) ^ 2)]⟩⟩
  push Not at h0
  exact exists_scale_positive_realPsdFactorization (Nat.pos_of_ne_zero h0.1) G
    (lt_of_le_of_ne hB (Ne.symm h0.2)) hη0 hη1 hG_left hG_right

/-! ### 3. Single-test density matrix approximation (LRS15 §4.1, pp. 24-25) -/

section Approx

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **LRS15 Lemma 4.2** [LeeRaghavendraSteurer2015, p. 24]. -/
theorem trace_mul_gibbsState_le {F Q : Matrix ι ι ℝ} (hF : F.IsHermitian)
    (hQ : IsRealDensityMatrix Q) {lam : ℝ} (hlam : 0 < lam) :
    (F * gibbsState ((-lam) • F)).trace ≤
      (F * Q).trace + realRelativeEntropy Q (uniformDensityMatrix ι) / lam := by
  have : Nonempty ι := hQ.nonempty
  have hF' : ((-lam) • F).IsHermitian := hF.smul (IsSelfAdjoint.all (-lam))
  have hX := isRealDensityMatrix_gibbsState hF'
  have hX_ent := realRelativeEntropy_uniform_nonneg hX
  rw [realRelativeEntropy_uniform_eq hX, cfc_log_gibbsState hF', Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    hX.trace_eq_one, smul_eq_mul, smul_eq_mul, mul_one, Matrix.trace_mul_comm _ F] at hX_ent
  have hgibbs := trace_mul_sub_log_le_log_trace_exp hQ hF'
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm Q F] at hgibbs
  rw [realRelativeEntropy_uniform_eq hQ, ← sub_le_iff_le_add', le_div_iff₀ hlam]
  linarith

private theorem traceNorm_ofReal_cfc {F : Matrix ι ι ℝ} (hF : F.IsHermitian) (f : ℝ → ℝ) :
    ((cfc f F).map Complex.ofReal).traceNorm = ∑ i : ι, |f (hF.eigenvalues i)| := by
  let P : Matrix ι ι ℝ := cfc (fun x => |f x|) F
  have hP_psd : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun _ _ => abs_nonneg _)
  have hPP : (ofRealHom (cfc f F))ᴴ * ofRealHom (cfc f F) = ofRealHom P * ofRealHom P := by
    rw [← Matrix.star_eq_conjTranspose, ← map_star ofRealHom, ← map_mul ofRealHom,
      ← map_mul ofRealHom, (IsSelfAdjoint.cfc : IsSelfAdjoint (cfc f F)).star_eq,
      ← cfc_mul f f F (continuousOn_spectrum_matrix F _) (continuousOn_spectrum_matrix F _),
      ← cfc_mul _ _ F (continuousOn_spectrum_matrix F _) (continuousOn_spectrum_matrix F _)]
    exact congrArg ofRealHom (cfc_congr fun x _ => (abs_mul_abs_self (f x)).symm)
  change (ofRealHom (cfc f F)).traceNorm = _
  rw [Matrix.traceNorm, hPP, CFC.sqrt_mul_self _ (ofRealHom_posSemidef hP_psd).nonneg,
    ofRealHom_trace, Complex.ofReal_re]
  simpa only [P, RCLike.re_to_real] using hF.re_trace_cfc (fun x => |f x|)

/-- Real dual trace pairing bound against Euclidean operator norm and trace norm. -/
theorem abs_trace_mul_le_opNorm_mul_traceNorm {B A : Matrix ι ι ℝ} :
    |(B * A).trace| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ * (A.map Complex.ofReal).traceNorm := by
  have hBn : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (ofRealHom B)‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => by
      let u : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => (z.ofLp i).re
      let v : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => (z.ofLp i).im
      have hsq_c (w : EuclideanSpace ℂ ι) :
          ‖w‖ ^ 2 = ∑ i, ((w.ofLp i).re ^ 2 + (w.ofLp i).im ^ 2) :=
        (EuclideanSpace.norm_sq_eq w).trans <| Finset.sum_congr rfl fun _ _ => by
          rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      have hzw : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (ofRealHom B) z‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B u‖ ^ 2 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B v‖ ^ 2 := by
        rw [hsq_c, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by
          simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, ofRealHom, u, v]
      have hz_sq : ‖z‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
        rw [hsq_c, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          ← Finset.sum_add_distrib]
      have hu := pow_le_pow_left₀ (norm_nonneg _) ((Matrix.toEuclideanCLM (𝕜 := ℝ) B).le_opNorm u) 2
      have hv := pow_le_pow_left₀ (norm_nonneg _) ((Matrix.toEuclideanCLM (𝕜 := ℝ) B).le_opNorm v) 2
      rw [mul_pow] at hu hv
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (ofRealHom B) z),
        mul_nonneg (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) B)) (norm_nonneg z)]
  rw [← Complex.ofReal_re (B * A).trace, ← ofRealHom_trace (B * A), map_mul]
  exact (abs_re_trace_mul_le_l2_opNorm_mul_traceNorm (ofRealHom B) (ofRealHom A)).trans
    (mul_le_mul_of_nonneg_right hBn (A.map Complex.ofReal).traceNorm_nonneg)

private theorem trace_mul_sub_le_two_opNorm {B Q₁ Q₂ : Matrix ι ι ℝ}
    (hQ₁ : IsRealDensityMatrix Q₁) (hQ₂ : IsRealDensityMatrix Q₂) :
    (B * (Q₁ - Q₂)).trace ≤ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ := by
  have htr {Q : Matrix ι ι ℝ} (hQ : IsRealDensityMatrix Q) :
      |(B * Q).trace| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ := by
    simpa only [show (Q.map Complex.ofReal).traceNorm = 1 by
        change (ofRealHom Q).traceNorm = 1
        rw [(ofRealHom_posSemidef hQ.posSemidef).traceNorm_eq_trace_re, ofRealHom_trace,
          Complex.ofReal_re, hQ.trace_eq_one], mul_one] using
      abs_trace_mul_le_opNorm_mul_traceNorm (B := B) (A := Q)
  rw [Matrix.mul_sub, Matrix.trace_sub]
  linarith [(abs_le.mp (htr hQ₁)).2, (abs_le.mp (htr hQ₂)).1]

private theorem sum_abs_div_sum_sub_le {κ : Type*} [Fintype κ] {a b : κ → ℝ} {c : ℝ}
    (hb : ∀ i, 0 ≤ b i) (hZa : 0 < ∑ i, a i) (hZb : 0 < ∑ i, b i)
    (herr : ∑ i, |a i - b i| ≤ c * ∑ i, a i) :
    ∑ i, |a i / (∑ j, a j) - b i / (∑ j, b j)| ≤ 2 * c := by
  set Za := ∑ i, a i
  set Zb := ∑ i, b i
  have hZZ : |Zb - Za| ≤ c * Za :=
    (Finset.sum_sub_distrib b a ▸ Finset.abs_sum_le_sum_abs _ _).trans
      (by simpa only [abs_sub_comm] using herr)
  refine ((Finset.sum_le_sum (g := fun i => |a i - b i| / Za + |Zb - Za| / (Za * Zb) * b i)
    fun i _ => (show a i / Za - b i / Zb = (a i - b i) / Za + ((Zb - Za) / (Za * Zb)) * b i by
        field_simp [hZa.ne', hZb.ne']
        ring) ▸ (abs_add_le _ _).trans_eq <| by
        rw [abs_div, abs_of_pos hZa, abs_mul, abs_div, abs_of_pos (mul_pos hZa hZb),
          abs_of_nonneg (hb i)]).trans_eq <| by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
        show |Zb - Za| / (Za * Zb) * Zb = |Zb - Za| / Za by field_simp [hZa.ne', hZb.ne']]).trans <|
    (add_le_add (div_le_div_of_nonneg_right herr hZa.le)
      (div_le_div_of_nonneg_right hZZ hZa.le)).trans_eq <| by
      field_simp [hZa.ne']
      ring

/-- **LRS15 Lemma 4.3** [LeeRaghavendraSteurer2015, p. 24]: `δ`-approx of `exp(x / 2)`. -/
theorem traceNorm_gibbsState_sub_polySqState_le [Nonempty ι] {F : Matrix ι ι ℝ}
    (hF : F.IsHermitian) {p : Polynomial ℝ} {a b δ : ℝ} (hδ1 : δ < 1)
    (heig : ∀ i : ι, hF.eigenvalues i ∈ Set.Icc a b)
    (happrox : ∀ x ∈ Set.Icc a b, |Real.exp (x / 2) - p.eval x| ≤ δ * Real.exp (x / 2)) :
    (Polynomial.aeval F p).PosDef ∧ 0 < (Polynomial.aeval F p * Polynomial.aeval F p).trace ∧
      ((gibbsState F - polySqState p F).map Complex.ofReal).traceNorm ≤ 6 * δ := by
  let ea (i : ι) := Real.exp (hF.eigenvalues i)
  let eb (i : ι) := p.eval (hF.eigenvalues i) ^ 2
  have hδ0 : 0 ≤ δ := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (happrox _ (heig (Classical.arbitrary ι)))) (Real.exp_pos _)
  have hp_pos (i : ι) : 0 < p.eval (hF.eigenvalues i) := by
    linarith [(abs_le.mp (happrox _ (heig i))).2,
      mul_pos (sub_pos.mpr hδ1) (Real.exp_pos (hF.eigenvalues i / 2))]
  have hZ_eq : (NormedSpace.exp F).trace = ∑ i, ea i := by
    simpa only [← CFC.real_exp_eq_normedSpace_exp (a := F) hF.isSelfAdjoint, RCLike.re_to_real]
      using hF.re_trace_cfc Real.exp
  have hZ'_eq : (Polynomial.aeval F p * Polynomial.aeval F p).trace = ∑ i, eb i := by
    rw [← cfc_polynomial p F hF.isSelfAdjoint, ← cfc_mul _ _ F (continuousOn_spectrum_matrix F _)
      (continuousOn_spectrum_matrix F _)]
    simpa only [eb, RCLike.re_to_real, sq] using hF.re_trace_cfc (fun x : ℝ => p.eval x * p.eval x)
  have hZ_pos : 0 < ∑ i, ea i := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ'_pos : 0 < ∑ i, eb i :=
    Finset.sum_pos (fun i _ => sq_pos_of_pos (hp_pos i)) Finset.univ_nonempty
  have hsum_err : ∑ i, |ea i - eb i| ≤ 3 * δ * ∑ i, ea i := (Finset.sum_le_sum fun i _ => by
      set t := Real.exp (hF.eigenvalues i / 2)
      have h1 := happrox _ (heig i)
      have hexp : t ^ 2 = ea i := by rw [sq, ← Real.exp_add, add_halves]
      have hmul := mul_le_mul (abs_le.mpr
        ⟨by linarith [(abs_le.mp h1).2, Real.exp_pos (hF.eigenvalues i / 2)],
         by linarith [(abs_le.mp h1).1, Real.exp_pos (hF.eigenvalues i / 2)]⟩ :
        |t + p.eval (hF.eigenvalues i)| ≤ (2 + δ) * t) h1 (abs_nonneg _) (by positivity)
      rw [← abs_mul, ← sq_sub_sq, hexp, show (2 + δ) * t * (δ * t) = δ * (2 + δ) * ea i by
        rw [← hexp]
        ring] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le)).trans_eq
    (Finset.mul_sum _ _ _).symm
  refine ⟨(cfc_polynomial p F hF.isSelfAdjoint) ▸ hF.posDef_cfc_iff.mpr hp_pos,
    hZ'_eq ▸ hZ'_pos, ?_⟩
  rw [show gibbsState F - polySqState p F =
      cfc (fun x : ℝ => Real.exp x / (∑ i, ea i) - p.eval x ^ 2 / (∑ i, eb i)) F by
    rw [gibbsState, polySqState, hZ_eq, hZ'_eq,
      ← CFC.real_exp_eq_normedSpace_exp (a := F) hF.isSelfAdjoint,
      ← cfc_polynomial p F hF.isSelfAdjoint,
      ← cfc_mul _ _ F (continuousOn_spectrum_matrix F _) (continuousOn_spectrum_matrix F _),
      ← cfc_smul (R := ℝ) _ _ F (continuousOn_spectrum_matrix F _),
      ← cfc_smul (R := ℝ) _ _ F (continuousOn_spectrum_matrix F _),
      ← cfc_sub (R := ℝ) (hf := continuousOn_spectrum_matrix F _)
        (hg := continuousOn_spectrum_matrix F _)]
    exact cfc_congr fun _ _ => by simp only [smul_eq_mul, div_eq_inv_mul, sq],
    traceNorm_ofReal_cfc hF]
  exact (sum_abs_div_sum_sub_le (fun _ => sq_nonneg _) hZ_pos hZ'_pos hsum_err).trans_eq (by ring)

/-- Truncated Taylor polynomial approximating `exp` multiplicatively on `[0, τ]`. -/
theorem exists_taylor_exp_poly {τ δ : ℝ} (hδ0 : 0 < δ)
    {k : ℕ} (hk : 8 * τ + Real.log (1 / δ) ≤ (k : ℝ)) :
    ∃ pk : Polynomial ℝ, pk.natDegree ≤ k ∧
      ∀ y ∈ Set.Icc 0 τ, |Real.exp y - pk.eval y| ≤ δ * Real.exp y := by
  by_cases hδ1 : δ ≤ 1
  · let pk : Polynomial ℝ :=
      ∑ t ∈ Finset.range (k + 1), Polynomial.C ((t.factorial : ℝ)⁻¹) * Polynomial.X ^ t
    refine ⟨pk, Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht =>
        (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_X_pow_le t).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))),
      fun y hy => ?_⟩
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
    have hk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ k)
    have hk2 : (k : ℝ) ≤ ((k + 1).succ : ℝ) := Nat.cast_le.mpr (Nat.le_add_right k 2)
    have hcb := Complex.exp_bound' (x := (y : ℂ)) (n := k + 1) <| by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy.1, div_le_iff₀ (by positivity)]
      linarith [hy.2]
    rw [← Complex.ofReal_exp, show ∑ m ∈ Finset.range (k + 1), (y : ℂ) ^ m / (m.factorial : ℂ) =
        ((pk.eval y : ℝ) : ℂ) by
          rw [show pk.eval y = Polynomial.evalRingHom y pk from rfl, map_sum]
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, Complex.ofReal_sum, Complex.ofReal_mul,
            Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, div_eq_inv_mul,
            mul_comm],
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hy.1] at hcb
    have he2 : Real.exp 2 ≤ 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have hpow := (div_le_div_of_nonneg_right (pow_le_pow_left₀
        (mul_nonneg (Real.exp_pos 2).le hy.1)
        (show Real.exp 2 * y ≤ ((k + 1 : ℕ) : ℝ) by
          nlinarith [mul_le_mul_of_nonneg_left hy.2 (Real.exp_pos 2).le,
            mul_le_mul_of_nonneg_right he2 (hy.1.trans hy.2)]) (k + 1))
        (by positivity : (0 : ℝ) ≤ (k + 1).factorial)).trans
      (Real.pow_div_factorial_le_exp (x := ((k + 1 : ℕ) : ℝ)) (Nat.cast_nonneg _) (k + 1))
    rw [mul_pow, ← Real.exp_natCast_mul, mul_div_assoc] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-((k + 1 : ℕ) : ℝ) * 2)).le
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add,
      show -((k + 1 : ℕ) : ℝ) * 2 + ((k + 1 : ℕ) : ℝ) * 2 = 0 by ring, Real.exp_zero, one_mul,
      show -((k + 1 : ℕ) : ℝ) * 2 + ((k + 1 : ℕ) : ℝ) = -(k : ℝ) + (-1) by
        rw [Nat.cast_add, Nat.cast_one]
        ring, Real.exp_add] at hmul
    have htail : y ^ (k + 1) / ((k + 1).factorial : ℝ) * 2 ≤ Real.exp (-(k : ℝ)) :=
      ((mul_le_mul_of_nonneg_right hmul zero_le_two).trans_eq (mul_assoc _ _ _)).trans
        (mul_le_of_le_one_right (Real.exp_pos _).le <| by
          rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos 1)]
          linarith [Real.exp_one_gt_d9])
    exact (hcb.trans htail).trans ((show Real.exp (-(k : ℝ)) ≤ δ by
      rw [← Real.exp_log hδ0, Real.exp_le_exp]
      rw [one_div, Real.log_inv] at hk
      linarith [hy.1.trans hy.2]).trans (le_mul_of_one_le_right hδ0.le (Real.one_le_exp hy.1)))
  · refine ⟨0, by simp, fun y _ => ?_⟩
    simp only [Polynomial.eval_zero, sub_zero, abs_of_pos (Real.exp_pos y)]
    exact le_mul_of_one_le_left (Real.exp_pos y).le (le_of_not_ge hδ1)

/-- **LRS15 Corollary 4.4** [LeeRaghavendraSteurer2015, p. 25]: trace-norm Gibbs approximation. -/
theorem exists_poly_traceNorm_gibbsState_sub_polySqState_le [Nonempty ι] {F : Matrix ι ι ℝ}
    (hF : F.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℝ,
      p.natDegree ≤ Nat.ceil (8 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) F‖ + Real.log (max 2 (6 / ε))) ∧
        (Polynomial.aeval F p).PosDef ∧ 0 < (Polynomial.aeval F p * Polynomial.aeval F p).trace ∧
        ((gibbsState F - polySqState p F).map Complex.ofReal).traceNorm ≤ ε := by
  set τ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) F‖
  set δ := min (1 / 2 : ℝ) (ε / 6)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1δ : 1 / δ = max 2 (6 / ε) := (le_total (1 / 2 : ℝ) (ε / 6)).elim
    (fun h => by
      rw [show δ = 1 / 2 from min_eq_left h, max_eq_left ((div_le_iff₀ hε).mpr (by linarith))]
      norm_num)
    (fun h => by
      rw [show δ = ε / 6 from min_eq_right h, max_eq_right ((le_div_iff₀ hε).mpr (by linarith))]
      field_simp [hε.ne'])
  obtain ⟨pk, hpk_deg, hpk_app⟩ := exists_taylor_exp_poly (τ := τ) hδ0
    (k := Nat.ceil (8 * τ + Real.log (max 2 (6 / ε)))) (by
      rw [h1δ]
      exact Nat.le_ceil _)
  let p : Polynomial ℝ :=
    Polynomial.C (Real.exp (-(τ / 2))) * pk.comp (Polynomial.C (1 / 2 : ℝ) * Polynomial.X +
      Polynomial.C (τ / 2))
  obtain ⟨hpd, hpos, htr⟩ := traceNorm_gibbsState_sub_polySqState_le hF hδ1
    (fun i => abs_le.mp (IsHermitian.abs_eigenvalues_le_opNorm hF i)) fun x hx => by
      have h1 := hpk_app ((x + τ) / 2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [show p.eval x = Real.exp (-(τ / 2)) * pk.eval ((x + τ) / 2) by
          simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
            Polynomial.eval_add, Polynomial.eval_X, one_div]
          congr 2
          ring,
        show Real.exp (x / 2) = Real.exp (-(τ / 2)) * Real.exp ((x + τ) / 2) by
          rw [← Real.exp_add]
          congr 1
          ring, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq (by ring)
  exact ⟨p, (Polynomial.natDegree_C_mul_le _ _).trans <| Polynomial.natDegree_comp_le.trans <|
      (Nat.mul_le_mul hpk_deg <| (Polynomial.natDegree_add_le _ _).trans <| max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp)).trans_eq
        (mul_one _),
    hpd, hpos, htr.trans (by linarith [min_le_right (1 / 2 : ℝ) (ε / 6)])⟩

private theorem exists_poly_approx_gibbs_scaled [Nonempty ι] {F : Matrix ι ι ℝ} (hF : F.IsHermitian)
    {c Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (hF_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) F‖ ≤ Δ)
    (hsmall : ε ≤ 6 * Δ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ Nat.ceil (8 * (|c| * Δ) + 12 * (Δ / ε)) ∧
      (Polynomial.aeval F p).PosDef ∧ 0 < (Polynomial.aeval F p * Polynomial.aeval F p).trace ∧
      ∀ B : Matrix ι ι ℝ, B.IsHermitian → ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ ≤ Δ →
        |(B * (gibbsState (c • F) - polySqState p F)).trace| ≤ ε / 2 := by
  obtain ⟨q, hq_deg, hq_pd, hq_pos, hq_tr⟩ := exists_poly_traceNorm_gibbsState_sub_polySqState_le
    (hF.smul (IsSelfAdjoint.all c)) (div_pos hε (by positivity : 0 < 2 * Δ))
  let p : Polynomial ℝ := q.comp (Polynomial.C c * Polynomial.X)
  have hp_aeval : Polynomial.aeval F p = Polynomial.aeval (c • F) q := by
    simp only [p, Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
  refine ⟨p, (Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)).trans_eq
        (mul_one _))).trans (hq_deg.trans (Nat.ceil_mono <| by
    rw [map_smul, norm_smul, Real.norm_eq_abs, show 6 / (ε / (2 * Δ)) = 12 * (Δ / ε) by
        field_simp [hε.ne', hΔ.ne']
        ring,
      max_eq_right ((mul_div_assoc' (12 : ℝ) Δ ε).symm ▸ (le_div_iff₀ hε).mpr (by linarith))]
    nlinarith [mul_le_mul_of_nonneg_left hF_norm (abs_nonneg c),
      Real.log_le_sub_one_of_pos (by positivity : 0 < 12 * (Δ / ε))])),
    hp_aeval ▸ hq_pd, hp_aeval ▸ hq_pos, fun B _ hBn => by
      rw [show polySqState p F = polySqState q (c • F) by simp only [polySqState, hp_aeval]]
      exact abs_trace_mul_le_opNorm_mul_traceNorm.trans <|
        (mul_le_mul hBn hq_tr (Matrix.traceNorm_nonneg _) hΔ.le).trans_eq (by field_simp [hΔ.ne'])⟩

/-! ### 4. Multi-test MMWU mirror descent and hypercube square approximation (LRS15 §4.2) -/

/-- Real-symmetric specialization of the Golden-Thompson inequality. -/
theorem real_trace_exp_add_le {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (NormedSpace.exp (A + B)).trace ≤ (NormedSpace.exp A * NormedSpace.exp B).trace := by
  have hgt := Matrix.trace_exp_add_le_trace_exp_mul_exp
    (ofRealHom_isHermitian hA) (ofRealHom_isHermitian hB)
  rwa [← map_add ofRealHom A B, ← ofRealHom_exp (hA.add hB), ← ofRealHom_exp hA,
    ← ofRealHom_exp hB, ← map_mul ofRealHom, ofRealHom_trace, ofRealHom_trace,
    Complex.ofReal_re, Complex.ofReal_re] at hgt

private theorem mmwu_potential_step [Nonempty ι] (Q : Matrix ι ι ℝ) {X A : Matrix ι ι ℝ}
    (hX : X.IsHermitian) (hA : A.IsHermitian) {η Δ : ℝ} (hη : 0 ≤ η) (hηΔ : η * Δ ≤ 1)
    (hAn : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ Δ) :
    (Real.log (NormedSpace.exp (X + η • A)).trace - (Q * (X + η • A)).trace) -
      (Real.log (NormedSpace.exp X).trace - (Q * X).trace) ≤
      (η * Δ) ^ 2 - η * (A * (Q - gibbsState X)).trace := by
  set W := NormedSpace.exp X
  have hW_pos : 0 < W.trace := trace_exp_pos hX
  have hηA : (η • A).IsHermitian := hA.smul (IsSelfAdjoint.all η)
  have hloew : NormedSpace.exp (η • A) ≤ (1 + (η * Δ) ^ 2) • (1 : Matrix ι ι ℝ) + η • A := by
    rw [← CFC.real_exp_eq_normedSpace_exp (a := η • A) hηA.isSelfAdjoint,
      ← cfc_comp_const_mul η Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint,
      ← hA.cfc_affine (1 + (η * Δ) ^ 2) η, hA.cfc_le_cfc_iff]
    intro i
    have habs : |hA.eigenvalues i| ≤ Δ := (IsHermitian.abs_eigenvalues_le_opNorm hA i).trans hAn
    have hsq := sq_abs (hA.eigenvalues i) ▸ pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hexp := Cslib.ForMathlib.Real.exp_neg_le_one_sub_add_sq (y := -(η * hA.eigenvalues i))
      (by linarith [mul_le_mul_of_nonneg_left (abs_le.mp habs).2 hη])
    rw [neg_neg, sub_neg_eq_add, neg_sq] at hexp
    nlinarith [sq_nonneg η]
  have hnn := (posDef_exp_of_isHermitian hX).posSemidef.trace_mul_nonneg (Matrix.le_iff.mp hloew)
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul] at hnn
  have hlin : (1 + (η * Δ) ^ 2) * W.trace + η * (W * A).trace =
      W.trace * (1 + (η * Δ) ^ 2 + η * (A * gibbsState X).trace) := by
    rw [gibbsState, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm A W]
    change _ = W.trace * (1 + (η * Δ) ^ 2 + η * (W.trace⁻¹ * (W * A).trace))
    field_simp [hW_pos.ne']
  have hlog := Real.log_le_log (trace_exp_pos (hX.add hηA)) <|
    (show (NormedSpace.exp (X + η • A)).trace ≤
        W.trace * (1 + (η * Δ) ^ 2 + η * (A * gibbsState X).trace) by
      linarith [real_trace_exp_add_le hX hηA]).trans <| mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp ((η * Δ) ^ 2 + η * (A * gibbsState X).trace)] :
        _ ≤ Real.exp _) hW_pos.le
  rw [Real.log_mul hW_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_mul_comm Q A, Matrix.mul_sub, Matrix.trace_sub]
  linarith

/-- **LRS15 Lemma 4.6** [LeeRaghavendraSteurer2015, p. 27]: sparse MMWU Gibbs approximation. -/
theorem exists_mirrorDescent_gibbs_approx {T : Set (Matrix ι ι ℝ)} {Δ ε : ℝ} (hΔ : 0 < Δ)
    (hε : 0 < ε) (hT_sym : ∀ A ∈ T, A.IsHermitian)
    (hT_norm : ∀ A ∈ T, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ Δ) {Q Q₀ : Matrix ι ι ℝ}
    (hQ : IsRealDensityMatrix Q) (hQ₀ : Q₀.PosDef) (hQ₀_tr : Q₀.trace = 1) :
    ∃ (t : ℕ) (A : Fin t → Matrix ι ι ℝ),
      t ≤ Nat.floor ((4 * Δ ^ 2 / ε ^ 2) * realRelativeEntropy Q Q₀) ∧ (∀ s, A s ∈ T) ∧
        ∀ B ∈ T, (B * (Q - gibbsState (cfc Real.log Q₀ +
            min (ε / (2 * Δ ^ 2)) (1 / Δ) • ∑ s : Fin t, A s))).trace ≤ ε := by
  classical
  have : Nonempty ι := hQ.nonempty
  by_cases hbig : 2 * Δ ≤ ε
  · exact ⟨0, Fin.elim0, Nat.zero_le _, fun s => s.elim0, fun B hB => by
      simpa only [Finset.univ_eq_empty, Finset.sum_empty, smul_zero, add_zero, gibbsState,
        exp_cfc_log_eq_self hQ₀, hQ₀_tr, inv_one, one_smul] using
        (trace_mul_sub_le_two_opNorm hQ ⟨hQ₀.posSemidef, hQ₀_tr⟩).trans
          (by linarith [hT_norm B hB])⟩
  push Not at hbig
  set η : ℝ := ε / (2 * Δ ^ 2)
  set S : ℝ := realRelativeEntropy Q Q₀
  rw [show min (ε / (2 * Δ ^ 2)) (1 / Δ) = η from
    min_eq_left ((div_le_div_iff₀ (by positivity) hΔ).mpr (by nlinarith))]
  have hη0 : 0 < η := div_pos hε (by positivity)
  have hηΔ : η * Δ ≤ 1 := (show η * Δ = ε * Δ / (2 * Δ ^ 2) by
    simp only [η, div_mul_eq_mul_div]).trans_le ((div_le_one (by positivity)).mpr (by nlinarith))
  set h : ℕ := Nat.floor ((4 * Δ ^ 2 / ε ^ 2) * S) + 1
  by_contra hnone
  push Not at hnone
  let X (a : Matrix ι ι ℝ) := cfc Real.log Q₀ + η • a
  let step (a : Matrix ι ι ℝ) :=
    if hb : ∃ B ∈ T, ε < (B * (Q - gibbsState (X a))).trace then Classical.choose hb else 0
  let acc : ℕ → Matrix ι ι ℝ := Nat.rec 0 fun _ a => a + step a
  have hsum_acc (t : ℕ) : acc t = ∑ s : Fin t, step (acc s) := Nat.rec rfl
    (fun t ih => by simp only [acc, ih, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]) t
  have hinv : ∀ t ≤ h, (∀ s : Fin t, step (acc s) ∈ T) ∧ (X (acc t)).IsHermitian ∧
      Real.log (NormedSpace.exp (X (acc t))).trace - (Q * X (acc t)).trace +
        (Q * cfc Real.log Q₀).trace ≤ -(t : ℝ) * (ε ^ 2 / (4 * Δ ^ 2)) := fun t ht => by
    induction t with
    | zero => exact ⟨fun s => s.elim0, (by simp [X, acc] : X (acc 0) = cfc Real.log Q₀).symm ▸
        (IsSelfAdjoint.cfc : (cfc Real.log Q₀).IsHermitian),
      by simp [X, acc, exp_cfc_log_eq_self hQ₀, hQ₀_tr]⟩
    | succ t ih =>
      obtain ⟨hAT, hXh, hpot⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨B0, hB0T, hB0gt⟩ := hnone t (fun s => step (acc s)) (Nat.le_of_succ_le_succ ht) hAT
      have hex : ∃ B ∈ T, ε < (B * (Q - gibbsState (X (acc t)))).trace :=
        ⟨B0, hB0T, by simpa only [X, hsum_acc t] using hB0gt⟩
      have hst : step (acc t) ∈ T ∧ ε < (step (acc t) * (Q - gibbsState (X (acc t)))).trace := by
        simpa only [step, hex, ↓reduceDIte] using Classical.choose_spec hex
      have hX_s : X (acc (t + 1)) = X (acc t) + η • step (acc t) := by
        simp only [X, acc, smul_add, add_assoc]
      have hdec := mmwu_potential_step Q hXh (hT_sym _ hst.1) hη0.le hηΔ (hT_norm _ hst.1)
      have hquad : (η * Δ) ^ 2 - η * ε = -(ε ^ 2 / (4 * Δ ^ 2)) := by
        rw [show η = ε / (2 * Δ ^ 2) from rfl]
        field_simp [hΔ.ne']
        ring
      refine ⟨fun s => Fin.lastCases hst.1 hAT s,
        hX_s ▸ hXh.add ((hT_sym _ hst.1).smul (IsSelfAdjoint.all η)), ?_⟩
      rw [hX_s, Nat.cast_add, Nat.cast_one]
      linarith [mul_lt_mul_of_pos_left hst.2 hη0]
  obtain ⟨_, hXh, hpot_h⟩ := hinv h le_rfl
  have hlt := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((4 * Δ ^ 2 / ε ^ 2) * S))
    (by positivity : 0 < ε ^ 2 / (4 * Δ ^ 2))
  rw [show (4 * Δ ^ 2 / ε ^ 2) * S * (ε ^ 2 / (4 * Δ ^ 2)) = S by field_simp [hΔ.ne', hε.ne'],
    show (Nat.floor ((4 * Δ ^ 2 / ε ^ 2) * S) : ℝ) + 1 = (h : ℝ) by simp [h],
    show S = (Q * cfc Real.log Q).trace - (Q * cfc Real.log Q₀).trace by
      simp only [S, realRelativeEntropy, Matrix.mul_sub, Matrix.trace_sub]] at hlt
  linarith [trace_mul_sub_log_le_log_trace_exp hQ hXh]

/-- **LRS15 Theorem 4.5** [LeeRaghavendraSteurer2015, p. 26]: convex-family square approximation. -/
theorem exists_poly_convex_approx {T : Set (Matrix ι ι ℝ)} {Δ ε : ℝ} (hε : 0 < ε)
    (hT_ne : T.Nonempty) (hT_conv : Convex ℝ T) (hT_sym : ∀ A ∈ T, A.IsHermitian)
    (hT_norm : ∀ A ∈ T, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ Δ) {Q : Matrix ι ι ℝ}
    (hQ : IsRealDensityMatrix Q) :
    ∃ F ∈ T, ∃ p : Polynomial ℝ,
      p.natDegree ≤ Nat.ceil (44 * (1 + realRelativeEntropy Q (uniformDensityMatrix ι)) *
          (Δ / ε)) ∧ (Polynomial.aeval F p).PosDef ∧
        0 < (Polynomial.aeval F p * Polynomial.aeval F p).trace ∧
        ∀ B ∈ T, (B * (Q - polySqState p F)).trace ≤ ε := by
  have : Nonempty ι := hQ.nonempty
  set S := realRelativeEntropy Q (uniformDensityMatrix ι)
  have hS : 0 ≤ S := realRelativeEntropy_uniform_nonneg hQ
  obtain ⟨F₀, hF₀⟩ := hT_ne
  have hone_tr : (0 : ℝ) < (aeval F₀ (1 : Polynomial ℝ) * aeval F₀ (1 : Polynomial ℝ)).trace := by
    simpa only [map_one, Matrix.mul_one, Matrix.trace_one] using
      (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card ι)
  by_cases hbig : 4 * Δ ≤ ε
  · exact ⟨F₀, hF₀, 1, by simp, by simp [PosDef.one], hone_tr, fun B hB =>
      polySqState_one F₀ ▸ (trace_mul_sub_le_two_opNorm hQ
        isRealDensityMatrix_uniformDensityMatrix).trans (by linarith [hT_norm B hB])⟩
  push Not at hbig
  have hΔ : 0 < Δ := by linarith
  obtain ⟨t, A, ht_le, hAT, happrox⟩ := exists_mirrorDescent_gibbs_approx hΔ (half_pos hε)
    hT_sym hT_norm hQ posDef_uniformDensityMatrix trace_uniformDensityMatrix
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · exact ⟨F₀, hF₀, 1, by simp, by simp [PosDef.one], hone_tr, fun B hB => polySqState_one F₀ ▸ by
      simpa only [Finset.univ_eq_empty, Finset.sum_empty, smul_zero, add_zero, gibbsState,
        exp_cfc_log_eq_self posDef_uniformDensityMatrix, trace_uniformDensityMatrix, inv_one,
        one_smul] using (happrox B hB).trans (by linarith)⟩
  let F : Matrix ι ι ℝ := ((t : ℝ)⁻¹) • ∑ s : Fin t, A s
  have hFT : F ∈ T := by
    simpa only [Finset.centerMass, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, one_smul] using hT_conv.centerMass_mem (t := Finset.univ)
        (w := fun _ : Fin t => (1 : ℝ)) (z := A) (fun _ _ => zero_le_one)
        (by simp [Nat.cast_pos.mpr ht_pos]) (fun s _ => hAT s)
  set η : ℝ := min (ε / 2 / (2 * Δ ^ 2)) (1 / Δ)
  have hη_eq : η = ε / (4 * Δ ^ 2) := (min_eq_left <| by
    rw [show ε / 2 / (2 * Δ ^ 2) = ε / (4 * Δ ^ 2) by ring, div_le_div_iff₀ (by positivity) hΔ]
    nlinarith [hbig]).trans (by ring)
  set lam : ℝ := η * t
  have hgibbs_eq : gibbsState (cfc Real.log (uniformDensityMatrix ι) + η • ∑ s : Fin t, A s) =
      gibbsState (lam • F) := by
    rw [cfc_log_uniformDensityMatrix, show η • ∑ s : Fin t, A s = lam • F by
      simp only [F, lam, smul_smul, mul_assoc,
        mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr ht_pos.ne'), mul_one],
      add_comm, gibbsState_add_smul_one]
  obtain ⟨p, hp_deg, hp_pd, hp_pos, hp_err⟩ := exists_poly_approx_gibbs_scaled (hT_sym F hFT)
    (c := lam) hΔ hε (hT_norm F hFT) (by linarith [hbig])
  refine ⟨F, hFT, p, hp_deg.trans <| Nat.ceil_mono <| by
      have ht_r := (Nat.cast_le (α := ℝ).mpr ht_le).trans
        ((Nat.floor_le (by positivity)).trans_eq (by ring : (4 * Δ ^ 2 / (ε / 2) ^ 2) * S =
          4 ^ 2 * Δ ^ 2 / ε ^ 2 * S))
      have hlamΔ : |lam| * Δ ≤ 4 * S * (Δ / ε) := by
        rw [show lam = (ε / (4 * Δ ^ 2)) * (t : ℝ) by simp only [lam, hη_eq],
          abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_r (by positivity))
          hΔ.le).trans_eq (by field_simp [hΔ.ne', hε.ne'])
      nlinarith [div_nonneg hΔ.le hε.le], hp_pd, hp_pos, fun B hB => by
    have h1 := hgibbs_eq ▸ happrox B hB
    have h2 := (abs_le.mp (hp_err B (hT_sym B hB) (hT_norm B hB))).2
    rw [show (B * (Q - polySqState p F)).trace = (B * (Q - gibbsState (lam • F))).trace +
        (B * (gibbsState (lam • F) - polySqState p F)).trace by
      rw [← Matrix.trace_add, ← Matrix.mul_add, sub_add_sub_cancel]]
    linarith⟩

/-- **LRS15 Theorems 3.4 & 4.1** [LeeRaghavendraSteurer2015, pp. 20, 24]: single-test approx. -/
theorem exists_poly_trace_mul_polySqState_le {F Q : Matrix ι ι ℝ} (hF : F.IsHermitian)
    (hQ : IsRealDensityMatrix Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℝ,
      p.natDegree ≤ Nat.ceil (44 * (1 + realRelativeEntropy Q (uniformDensityMatrix ι)) *
          (‖Matrix.toEuclideanCLM (𝕜 := ℝ) F‖ / ε)) ∧ (Polynomial.aeval F p).PosDef ∧
        0 < (Polynomial.aeval F p * Polynomial.aeval F p).trace ∧
        (F * polySqState p F).trace ≤ (F * Q).trace + ε := by
  obtain ⟨_, hG, p, hp_deg, hp_pd, hp_pos, htr⟩ := exists_poly_convex_approx hε
    (Set.singleton_nonempty (-F)) (convex_singleton _)
    (fun _ h => (Set.mem_singleton_iff.mp h) ▸ hF.neg)
    (fun _ h => by simpa only [Set.mem_singleton_iff.mp h, map_neg, norm_neg] using le_rfl) hQ
  obtain rfl : _ = -F := Set.mem_singleton_iff.mp hG
  let q : Polynomial ℝ := p.comp (-Polynomial.X)
  have hq : Polynomial.aeval F q = Polynomial.aeval (-F) p := by
    simp only [q, Polynomial.aeval_comp, map_neg, Polynomial.aeval_X]
  refine ⟨q, Polynomial.natDegree_comp_le.trans (by
      simpa only [Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one] using hp_deg),
    hq ▸ hp_pd, hq ▸ hp_pos, by
      have h1 := htr (-F) rfl
      rw [show polySqState p (-F) = polySqState q F by simp only [polySqState, hq],
        Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_sub, Matrix.trace_sub] at h1
      linarith⟩

/-- Block-diagonal quantum-classical density matrix `U_Q` [LeeRaghavendraSteurer2015, p. 15]. -/
noncomputable def qcDensityMatrix {n r : ℕ} (Q : (Fin n → Bool) → Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r × (Fin n → Bool)) (Fin r × (Fin n → Bool)) ℝ :=
  ((2 : ℝ) ^ n)⁻¹ • Matrix.blockDiagonal Q

/-- Defining formula for `qcDensityMatrix Q`. -/
@[scoped grind =]
theorem qcDensityMatrix_eq {n r : ℕ} (Q : (Fin n → Bool) → Matrix (Fin r) (Fin r) ℝ) :
    qcDensityMatrix Q = ((2 : ℝ) ^ n)⁻¹ • Matrix.blockDiagonal Q := by rfl

/-- `qcDensityMatrix 0 = 0`. -/
@[simp, scoped grind =]
theorem qcDensityMatrix_zero {n r : ℕ} :
    qcDensityMatrix (0 : (Fin n → Bool) → Matrix (Fin r) (Fin r) ℝ) = 0 := by
  simp only [qcDensityMatrix, Matrix.blockDiagonal_zero, smul_zero]

/-- Trace pairing identity `Tr(blockDiagonal Λ * U_Q) = 𝔼_x Tr(Λ(x) * Q(x))`. -/
@[simp, scoped grind =]
theorem trace_blockDiagonal_mul_qcDensityMatrix {n r : ℕ}
    (Λ Q : (Fin n → Bool) → Matrix (Fin r) (Fin r) ℝ) :
    (Matrix.blockDiagonal Λ * qcDensityMatrix Q).trace = 𝔼 x, (Λ x * Q x).trace := by
  rw [qcDensityMatrix, Matrix.mul_smul, ← Matrix.blockDiagonal_mul, Matrix.trace_smul,
    smul_eq_mul, Matrix.trace, Fintype.sum_prod_type_right, Fintype.expect_eq_sum_div_card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
    div_eq_inv_mul]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.blockDiagonal_apply_eq])

/-- `qcDensityMatrix Q` is a real density matrix when every `Q x` is PSD and `𝔼_x Tr(Q x) = 1`. -/
theorem isRealDensityMatrix_qcDensityMatrix {n r : ℕ}
    {Q : (Fin n → Bool) → Matrix (Fin r) (Fin r) ℝ} (hQ : ∀ x, (Q x).PosSemidef)
    (htr : 𝔼 x, (Q x).trace = 1) : IsRealDensityMatrix (qcDensityMatrix Q) :=
  ⟨(Matrix.posSemidef_blockDiagonal hQ).smul (by positivity), by
    simpa only [Matrix.blockDiagonal_one, Matrix.one_mul, Pi.one_apply, htr] using
      trace_blockDiagonal_mul_qcDensityMatrix (1 : (Fin n → Bool) → Matrix (Fin r) (Fin r) ℝ) Q⟩

/-- Loewner domination transfers blockwise into `qcDensityMatrix`. -/
theorem qcDensityMatrix_le_smul_uniform {n r : ℕ} {Q : (Fin n → Bool) → Matrix (Fin r) (Fin r) ℝ}
    {c : ℝ} (hle : ∀ x, Q x ≤ c • uniformDensityMatrix (Fin r)) :
    qcDensityMatrix Q ≤ c • uniformDensityMatrix (Fin r × (Fin n → Bool)) := by
  rw [show c • uniformDensityMatrix (Fin r × (Fin n → Bool)) = ((2 : ℝ) ^ n)⁻¹ •
      Matrix.blockDiagonal (fun _ : Fin n → Bool => c • uniformDensityMatrix (Fin r)) by
    ext ⟨a, x⟩ ⟨b, y⟩
    by_cases hxy : x = y <;> by_cases hab : a = b <;>
      simp only [Matrix.smul_apply, uniformDensityMatrix_apply, Matrix.blockDiagonal_apply,
        Prod.mk.injEq, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hxy, hab, and_self, and_false, false_and,
        ↓reduceIte, smul_eq_mul, mul_zero, mul_inv]
    ring, qcDensityMatrix]
  exact Matrix.le_iff.mpr <| by
    simpa only [smul_sub] using (Matrix.le_iff.mp (Matrix.blockDiagonal_mono hle)).smul
      (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹)

/-- Blockwise Euclidean operator-norm bound for a block-diagonal matrix family. -/
theorem opNorm_blockDiagonal_le {n r : ℕ} {Λ : (Fin n → Bool) → Matrix (Fin r) (Fin r) ℝ}
    {ω : ℝ} (hnorm : ∀ x, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Λ x)‖ ≤ ω) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.blockDiagonal Λ)‖ ≤ ω := by
  have hω : 0 ≤ ω := (norm_nonneg _).trans (hnorm fun _ => false)
  refine ContinuousLinearMap.opNorm_le_bound _ hω fun v =>
    le_of_sq_le_sq ?_ (mul_nonneg hω (norm_nonneg v))
  let vx (x : Fin n → Bool) : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun a => v.ofLp (a, x)
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type_right, mul_pow,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => (Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) ?_).trans_le
    ((EuclideanSpace.real_norm_sq_eq _).symm.trans_le <|
      (pow_le_pow_left₀ (norm_nonneg _) (((Matrix.toEuclideanCLM (𝕜 := ℝ) (Λ x)).le_opNorm
        (vx x)).trans (mul_le_mul_of_nonneg_right (hnorm x) (norm_nonneg _))) 2).trans_eq <| by
          simp only [mul_pow, EuclideanSpace.real_norm_sq_eq, vx])
  simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply,
    Fintype.sum_prod_type_right, vx]

/-- Degree preservation under polynomial evaluation of a matrix-valued Boolean function. -/
theorem aeval_mem_lowDegree {n r κ : ℕ} {Λ : (Fin n → Bool) → Matrix (Fin r) (Fin r) ℝ}
    (hdeg : ∀ a b, (fun x => Λ x a b) ∈ Cslib.BitString.lowDegree ℝ (Fin n) κ)
    (p : Polynomial ℝ) (a b : Fin r) :
    (fun x => Polynomial.aeval (Λ x) p a b) ∈
      Cslib.BitString.lowDegree ℝ (Fin n) (p.natDegree * κ) := by
  have hpow : ∀ m i j, (fun x => (Λ x ^ m) i j) ∈ Cslib.BitString.lowDegree ℝ (Fin n) (m * κ) :=
    Nat.rec (fun _ _ => by
      simpa only [pow_zero, Matrix.one_apply] using Cslib.BitString.const_mem_lowDegree _ _)
      fun m ih i j => by
        rw [show (fun x => (Λ x ^ (m + 1)) i j) =
            ∑ l : Fin r, (fun x => (Λ x ^ m) i l) * (fun x => Λ x l j) from funext fun x => by
              simp only [pow_succ, Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply], Nat.succ_mul]
        exact Submodule.sum_mem _ fun l _ => Cslib.BitString.mul_mem_lowDegree (ih i l) (hdeg l j)
  rw [show (fun x => Polynomial.aeval (Λ x) p a b) =
      ∑ m ∈ Finset.range (p.natDegree + 1), (p.coeff m) • (fun x => (Λ x ^ m) a b) from
    funext fun x => by
      simp only [Polynomial.aeval_eq_sum_range, Finset.sum_apply, Matrix.sum_apply,
        Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]]
  exact Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ <| Cslib.BitString.lowDegree_mono
    (Nat.mul_le_mul_right κ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))) (hpow m a b)

private theorem qc_polySqState_factor {n r : ℕ} {Λ₀ : (Fin n → Bool) → Matrix (Fin r) (Fin r) ℝ}
    {p : Polynomial ℝ} (hΛ₀_s : ∀ x, (Λ₀ x).IsHermitian)
    (hp_pd : (Polynomial.aeval (Matrix.blockDiagonal Λ₀) p).PosDef)
    (hp_pos : 0 < (Polynomial.aeval (Matrix.blockDiagonal Λ₀) p *
      Polynomial.aeval (Matrix.blockDiagonal Λ₀) p).trace) :
    ∃ R : (Fin n → Bool) → Matrix (Fin r) (Fin r) ℝ,
      (∀ x, (R x).PosSemidef) ∧ (𝔼 x, (R x * R x).trace = 1) ∧
      (∀ {κ : ℕ}, (∀ a b, (fun x => Λ₀ x a b) ∈ Cslib.BitString.lowDegree ℝ (Fin n) κ) →
        ∀ a b, (fun x => R x a b) ∈ Cslib.BitString.lowDegree ℝ (Fin n) (p.natDegree * κ)) ∧
      qcDensityMatrix (fun x => R x * R x) = polySqState p (Matrix.blockDiagonal Λ₀) := by
  have haev : Polynomial.aeval (blockDiagonal Λ₀) p =
      blockDiagonal (fun x => Polynomial.aeval (Λ₀ x) p) := by
    rw [← cfc_polynomial p _ (Matrix.IsHermitian.isSelfAdjoint
      ((blockDiagonal_conjTranspose Λ₀).trans (congrArg blockDiagonal (funext hΛ₀_s)))),
      cfc_blockDiagonal _ Λ₀ hΛ₀_s]
    exact congrArg blockDiagonal (funext fun x => cfc_polynomial p (Λ₀ x) (hΛ₀_s x).isSelfAdjoint)
  set Z := 𝔼 x, (Polynomial.aeval (Λ₀ x) p * Polynomial.aeval (Λ₀ x) p).trace
  have hZ_eq : Z = ((2 : ℝ) ^ n)⁻¹ * (Polynomial.aeval (Matrix.blockDiagonal Λ₀) p *
      Polynomial.aeval (Matrix.blockDiagonal Λ₀) p).trace := by
    simpa only [qcDensityMatrix, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← haev] using
      (trace_blockDiagonal_mul_qcDensityMatrix
        (fun x => Polynomial.aeval (Λ₀ x) p) (fun x => Polynomial.aeval (Λ₀ x) p)).symm
  have hZ_pos : 0 < Z := hZ_eq ▸ mul_pos (by positivity) hp_pos
  have hsqrt_inv : (Real.sqrt Z)⁻¹ * (Real.sqrt Z)⁻¹ = Z⁻¹ :=
    (mul_inv _ _).symm.trans (congrArg Inv.inv (Real.mul_self_sqrt hZ_pos.le))
  let R := fun x => (Real.sqrt Z)⁻¹ • Polynomial.aeval (Λ₀ x) p
  refine ⟨R, fun x => ((show (Matrix.blockDiagonal fun y => Polynomial.aeval (Λ₀ y) p).submatrix
      (fun a => (a, x)) (fun a => (a, x)) = Polynomial.aeval (Λ₀ x) p from Matrix.ext fun a b => by
        simp only [Matrix.submatrix_apply, Matrix.blockDiagonal_apply_eq]) ▸
      (haev ▸ hp_pd.posSemidef).submatrix (fun a : Fin r => (a, x))).smul
      (inv_nonneg.mpr (Real.sqrt_nonneg Z)),
    by simp only [R, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        ← mul_assoc, hsqrt_inv, ← Finset.mul_expect]
       exact inv_mul_cancel₀ hZ_pos.ne',
    fun hdeg a b => Submodule.smul_mem _ _ (aeval_mem_lowDegree hdeg p a b), ?_⟩
  rw [qcDensityMatrix, polySqState, show (Polynomial.aeval (blockDiagonal Λ₀) p *
      Polynomial.aeval (blockDiagonal Λ₀) p).trace = (2 : ℝ) ^ n * Z by
    rw [hZ_eq, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul], haev, ← blockDiagonal_mul,
    show (fun x => R x * R x) = Z⁻¹ • (fun x => Polynomial.aeval (Λ₀ x) p *
      Polynomial.aeval (Λ₀ x) p) from funext fun x => by
      simp only [R, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsqrt_inv],
    blockDiagonal_smul, smul_smul, mul_inv, mul_comm ((2 : ℝ) ^ n)⁻¹]

/-- **LRS15 Theorem 2.2** [LeeRaghavendraSteurer2015, p. 15]: hypercube low-degree square approx. -/
theorem exists_lowDegree_square_hypercube_approx {n r κ : ℕ}
    {Q : (Fin n → Bool) → Matrix (Fin r) (Fin r) ℝ} (hQ_psd : ∀ x, (Q x).PosSemidef)
    (hQ_tr : 𝔼 x, (Q x).trace = 1) {ω ε : ℝ} (hε : 0 < ε) :
    ∃ R : (Fin n → Bool) → Matrix (Fin r) (Fin r) ℝ,
      (∀ x, (R x).PosSemidef) ∧ (𝔼 x, (R x * R x).trace = 1) ∧
      (∀ a b, (fun x => R x a b) ∈ Cslib.BitString.lowDegree ℝ (Fin n)
        (Nat.ceil (44 * (1 + realRelativeEntropy (qcDensityMatrix Q)
          (uniformDensityMatrix (Fin r × (Fin n → Bool)))) * (ω / ε)) * κ)) ∧
      ∀ Λ : (Fin n → Bool) → Matrix (Fin r) (Fin r) ℝ, (∀ x, (Λ x).IsHermitian) →
        (∀ x, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Λ x)‖ ≤ ω) →
        (∀ a b, (fun x => Λ x a b) ∈ Cslib.BitString.lowDegree ℝ (Fin n) κ) →
        |𝔼 x, (Λ x * (Q x - R x * R x)).trace| ≤ ε := by
  have : Nonempty (Fin r) := not_isEmpty_iff.mp fun _ => by simp [Matrix.trace] at hQ_tr
  by_cases hω : ω < 0
  · have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (Fin.pos (Classical.arbitrary (Fin r)))
    exact ⟨fun _ => (Real.sqrt r)⁻¹ • 1, fun _ => PosSemidef.one.smul (by positivity),
      by simp [smul_smul, ← mul_inv, Real.mul_self_sqrt hr.le, hr.ne'],
      fun _ _ => Cslib.BitString.const_mem_lowDegree _ _,
      fun Λ _ hΛ_n _ => False.elim <| hω.not_ge <| (norm_nonneg _).trans (hΛ_n fun _ => false)⟩
  let T : Set (Matrix (Fin r × (Fin n → Bool)) (Fin r × (Fin n → Bool)) ℝ) :=
    {M | ∃ Λ : (Fin n → Bool) → Matrix (Fin r) (Fin r) ℝ, M = Matrix.blockDiagonal Λ ∧
      (∀ x, (Λ x).IsHermitian) ∧ (∀ x, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Λ x)‖ ≤ ω) ∧
      (∀ a b, (fun x => Λ x a b) ∈ Cslib.BitString.lowDegree ℝ (Fin n) κ)}
  have hT_conv : Convex ℝ T := by
    rintro _ ⟨Λ₁, rfl, h1s, h1n, h1d⟩ _ ⟨Λ₂, rfl, h2s, h2n, h2d⟩ a b ha hb hab
    refine ⟨a • Λ₁ + b • Λ₂, by rw [Matrix.blockDiagonal_add, Matrix.blockDiagonal_smul,
        Matrix.blockDiagonal_smul],
      fun x => ((h1s x).smul (IsSelfAdjoint.all a)).add ((h2s x).smul (IsSelfAdjoint.all b)),
      fun x => le_trans (by
          simpa only [Pi.add_apply, Pi.smul_apply, map_add, map_smul] using
            norm_add_le (a • Matrix.toEuclideanCLM (𝕜 := ℝ) (Λ₁ x))
              (b • Matrix.toEuclideanCLM (𝕜 := ℝ) (Λ₂ x))) <| by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
        nlinarith [h1n x, h2n x],
      fun i j => Submodule.add_mem _ (Submodule.smul_mem _ a (h1d i j))
        (Submodule.smul_mem _ b (h2d i j))⟩
  obtain ⟨_, ⟨Λ₀, rfl, hΛ₀_s, _, hΛ₀_d⟩, p, hp_deg, hp_pd, hp_pos, happrox⟩ :=
    exists_poly_convex_approx hε (show T.Nonempty from ⟨0, 0, Matrix.blockDiagonal_zero.symm,
        fun _ => Matrix.isHermitian_zero, fun _ => by simp [not_lt.mp hω],
        fun _ _ => Cslib.BitString.const_mem_lowDegree κ 0⟩) hT_conv
      (fun _ ⟨Λ, hM, hs, _, _⟩ => hM ▸ (Matrix.blockDiagonal_conjTranspose Λ).trans
        (congrArg Matrix.blockDiagonal (funext hs)))
      (fun _ ⟨Λ, hM, _, hn, _⟩ => hM ▸ opNorm_blockDiagonal_le hn)
      (isRealDensityMatrix_qcDensityMatrix hQ_psd hQ_tr)
  obtain ⟨R, hR_psd, hR_tr, hR_deg, hqc_R⟩ := qc_polySqState_factor hΛ₀_s hp_pd hp_pos
  have hside (Λ) (hmem : Matrix.blockDiagonal Λ ∈ T) :
      𝔼 x, (Λ x * (Q x - R x * R x)).trace ≤ ε := by
    simpa only [← hqc_R, Matrix.mul_sub, Matrix.trace_sub, trace_blockDiagonal_mul_qcDensityMatrix,
      ← Finset.expect_sub_distrib] using happrox (Matrix.blockDiagonal Λ) hmem
  refine ⟨R, hR_psd, hR_tr,
    fun a b => Cslib.BitString.lowDegree_mono (Nat.mul_le_mul_right κ hp_deg) (hR_deg hΛ₀_d a b),
    fun Λ hΛ_s hΛ_n hΛ_d => abs_le.mpr ⟨?_, hside Λ ⟨Λ, rfl, hΛ_s, hΛ_n, hΛ_d⟩⟩⟩
  have hneg := hside (-Λ) ⟨-Λ, rfl, fun x => (hΛ_s x).neg,
    fun x => by simpa only [Pi.neg_apply, map_neg, norm_neg] using hΛ_n x,
    fun a b => Submodule.neg_mem _ (hΛ_d a b)⟩
  simp only [Pi.neg_apply, Matrix.neg_mul, Matrix.trace_neg, Finset.expect_neg_distrib] at hneg
  linarith

end Approx

/-! ### 5. Boundary and non-vacuity witnesses -/

example : IsRealDensityMatrix (uniformDensityMatrix (Fin 1)) :=
  isRealDensityMatrix_uniformDensityMatrix
example : gibbsState (0 : Matrix (Fin 2) (Fin 2) ℝ) = uniformDensityMatrix (Fin 2) := by simp
example : realRelativeEntropy (uniformDensityMatrix (Fin 2)) (uniformDensityMatrix (Fin 2)) = 0 :=
  by simp
example : Nonempty (ScaledRealPsdFactorization (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1) :=
  exists_scaledRealPsdFactorization (hasRealPsdFactorization_iff.mpr
    ⟨⟨0, 0, fun _ => .zero, fun _ => .zero, fun _ _ => by simp⟩⟩) (fun _ _ => le_rfl)
    zero_lt_one le_rfl

end Cslib.ForMathlib.Matrix
