/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyConvexity
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix Functional Calculus, Lieb's Concavity Theorem, and Operator Monotonicity

This module develops Hermitian matrix exponential and logarithm calculus and proves Lieb's
concavity theorem and operator monotonicity of the matrix logarithm under standard Lean axioms,
building on joint convexity of Umegaki relative entropy
(`Cslib.Quantum.relativeEntropy_sum_smul_le`):

- `matExp`, `matLog`: matrix exponential and logarithm via Hermitian continuous functional
  calculus (`cfc`).
- `klein_inequality`: trace inequality `Tr(A - B) ≤ D(A ‖ B)` for `A ⪰ 0`, `B ≻ 0`.
- `gibbs_variational_le`, `gibbs_variational_eq`: variational characterization of
  `Tr exp(H + log A)`.
- `lieb_concavity`: Lieb's concavity theorem via relative-entropy duality.
- `trace_matExp_mono`, `matLog_mono`: trace monotonicity of matrix exponential and operator
  monotonicity of matrix logarithm.

## References

* [E. H. Lieb, *Convex trace functions and the Wigner–Yanase–Dyson conjecture*][Lieb1973]
* [M. B. Ruskai, *Another short and elementary proof of strong subadditivity of quantum
  entropy*][Ruskai2007]
* [J. A. Tropp, *User-Friendly Tail Bounds for Sums of Random Matrices*][Tropp2012]
-/

public section

namespace Cslib.Probability

open Cslib.Quantum Finset Matrix MeasureTheory
open scoped BigOperators ComplexOrder

section Helpers

variable {ι : Type*}

/-- Real scalar multiple of a Hermitian complex matrix is Hermitian. -/
theorem isHermitian_real_smul {A : Matrix ι ι ℂ} (c : ℝ) (hA : A.IsHermitian) :
    (c • A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, star_trivial, hA.eq]

/-- Finite sum of Hermitian complex matrices is Hermitian. -/
theorem isHermitian_finset_sum {κ : Type*} (s : Finset κ) (f : κ → Matrix ι ι ℂ)
    (hf : ∀ k ∈ s, (f k).IsHermitian) : (∑ k ∈ s, f k).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun k hk ↦ (hf k hk).eq

/-- Positive real multiple of a positive definite complex matrix is positive definite. -/
theorem posDef_real_smul [Finite ι] {A : Matrix ι ι ℂ} {c : ℝ} (hc : 0 < c) (hA : A.PosDef) :
    (c • A).PosDef := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨isHermitian_real_smul c hA.1, fun x hx ↦ ?_⟩
  have hmul : (c • A) *ᵥ x = (c : ℂ) • (A *ᵥ x) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, Complex.real_smul,
      smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [hmul, dotProduct_smul, smul_eq_mul]
  have hpos := hA.2 hx
  rw [Complex.pos_iff] at hpos ⊢
  refine ⟨?_, ?_⟩
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hc hpos.1
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← hpos.2,
      mul_zero]

/-- `SupportLE A B` holds automatically whenever `B` is positive definite. -/
private theorem supportLE_of_posDef [Fintype ι] {A B : Matrix ι ι ℂ} (hB : B.PosDef) :
    SupportLE A B := by
  intro v hv
  have h0 : v = 0 := by
    by_contra hne
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hne
    rw [hv, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [h0, Matrix.mulVec_zero]

private theorem diagonal_const_eq_smul_one [DecidableEq ι] (c : ℂ) :
    Matrix.diagonal (fun _ : ι ↦ c) = c • (1 : Matrix ι ι ℂ) := by
  ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply]

end Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix exponential `cfc Real.exp A` for Hermitian matrices. -/
@[expose] noncomputable def matExp (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc Real.exp A

/-- Matrix logarithm `cfc Real.log A` for positive definite matrices. -/
@[expose] noncomputable def matLog (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc Real.log A

/-- Functional-calculus formula for `matExp`. -/
theorem matExp_eq_cfc (A : Matrix ι ι ℂ) : matExp A = cfc Real.exp A := by rfl

/-- Functional-calculus formula for `matLog`. -/
theorem matLog_eq_cfc (A : Matrix ι ι ℂ) : matLog A = cfc Real.log A := by rfl

/-! ### Spectral calculus lemmas for `matExp` and `matLog` -/

/-- Spectral decomposition of `cfc f A` for a Hermitian complex matrix `A`. -/
theorem cfc_eq_conj_diagonal {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i ↦ ((f (hA.eigenvalues i) : ℝ) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [hA.cfc_eq f]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Function.comp_def,
    Matrix.star_eq_conjTranspose]
  rfl

private theorem self_eq_cfc_id {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = cfc (fun x : ℝ ↦ x) A := by
  rw [cfc_eq_conj_diagonal hA]
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
    using hA.spectral_theorem

private theorem cfc_const_real {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (r : ℝ) :
    cfc (fun _ : ℝ ↦ r) A = r • (1 : Matrix ι ι ℂ) := by
  rw [cfc_eq_conj_diagonal hA, diagonal_const_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, ← Matrix.star_eq_conjTranspose, ← Unitary.coe_star,
    Unitary.coe_mul_star_self hA.eigenvectorUnitary]
  ext i j
  simp [Complex.real_smul]

private theorem cfc_mul_cfc {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc f A * cfc g A = cfc (fun x ↦ f x * g x) A := by
  rw [cfc_eq_conj_diagonal hA f, cfc_eq_conj_diagonal hA g, cfc_eq_conj_diagonal hA]
  calc _ = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
        (Matrix.diagonal (fun i ↦ ((f (hA.eigenvalues i) : ℝ) : ℂ)) *
          ((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix ι ι ℂ)) *
          Matrix.diagonal (fun i ↦ ((g (hA.eigenvalues i) : ℝ) : ℂ))) *
        (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by simp [Matrix.mul_assoc]
    _ = _ := by
        rw [← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self hA.eigenvectorUnitary,
          Matrix.mul_one,
          Matrix.diagonal_mul_diagonal]
        simp [Complex.ofReal_mul]

private theorem cfc_mul_cfc_eq_one {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (hfg : ∀ i, f (hA.eigenvalues i) * g (hA.eigenvalues i) = 1) :
    cfc f A * cfc g A = 1 := by
  rw [cfc_mul_cfc hA f g, cfc_eq_conj_diagonal hA]
  have hdiag : Matrix.diagonal
      (fun i ↦ ((f (hA.eigenvalues i) * g (hA.eigenvalues i) : ℝ) : ℂ)) = 1 := by
    simp [hfg, Matrix.diagonal_one]
  rw [hdiag, Matrix.mul_one, ← Matrix.star_eq_conjTranspose, ← Unitary.coe_star,
    Unitary.coe_mul_star_self hA.eigenvectorUnitary]

private theorem quadForm_cfc_re {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) (v : ι → ℂ) :
    (star v ⬝ᵥ cfc f A *ᵥ v).re =
      ∑ i, Complex.normSq (((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v) i) *
        f (hA.eigenvalues i) := by
  rw [cfc_eq_conj_diagonal hA f]
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  have h1 : star v ⬝ᵥ (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ
      (Matrix.diagonal (fun i ↦ ((f (hA.eigenvalues i) : ℝ) : ℂ)) *ᵥ
        ((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v)) =
      star ((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v) ⬝ᵥ
      (Matrix.diagonal (fun i ↦ ((f (hA.eigenvalues i) : ℝ) : ℂ)) *ᵥ
        ((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v)) := by
    rw [Matrix.dotProduct_mulVec]
    congr 1; ext i
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h1]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, mul_left_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul,
    Complex.ofReal_re, mul_comm]

/-- Trace of `cfc f A` for Hermitian `A` equals `∑ i, f (eigenvalues i)`. -/
theorem trace_cfc_re {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace.re = ∑ i, f (hA.eigenvalues i) := by
  rw [cfc_eq_conj_diagonal hA f, Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose,
    Unitary.coe_star_mul_self hA.eigenvectorUnitary,
    Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  simp

/-- `cfc f A` is Hermitian whenever `A` is Hermitian. -/
theorem isHermitian_cfc {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).IsHermitian := by
  rw [cfc_eq_conj_diagonal hA f]
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  simp [Matrix.diagonal_apply]

/-- `cfc f A` is positive definite when `f` is positive on all eigenvalues of Hermitian `A`. -/
private theorem posDef_cfc {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i, 0 < f (hA.eigenvalues i)) : (cfc f A).PosDef := by
  rw [cfc_eq_conj_diagonal hA f]
  have hdiag : (Matrix.diagonal fun i ↦ ((f (hA.eigenvalues i) : ℝ) : ℂ)).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    exact_mod_cast hf i
  have hinj : Function.Injective (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ.mulVec := by
    intro v₁ v₂ hv
    have h1 := congrArg ((hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ ·) hv
    simpa [Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose] using h1
  simpa only [Matrix.conjTranspose_conjTranspose] using hdiag.conjTranspose_mul_mul_same hinj

/-- `cfc f A` is positive semidefinite when `f ≥ 0` on all eigenvalues of Hermitian `A`. -/
private theorem posSemidef_cfc {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (cfc f A).PosSemidef := by
  rw [cfc_eq_conj_diagonal hA f]
  have hdiag : (Matrix.diagonal fun i ↦ ((f (hA.eigenvalues i) : ℝ) : ℂ)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast hf i
  simpa only [Matrix.conjTranspose_conjTranspose] using
    hdiag.conjTranspose_mul_mul_same (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ

/-- `cfc f A ⪯ cfc g A` whenever `f ≤ g` on all eigenvalues of Hermitian `A`. -/
theorem posSemidef_cfc_sub {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (hfg : ∀ i, f (hA.eigenvalues i) ≤ g (hA.eigenvalues i)) :
    (cfc g A - cfc f A).PosSemidef := by
  have hsub : cfc g A - cfc f A = cfc (fun x ↦ g x - f x) A := by
    rw [cfc_eq_conj_diagonal hA g, cfc_eq_conj_diagonal hA f, cfc_eq_conj_diagonal hA,
      ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [hsub]
  exact posSemidef_cfc hA fun i ↦ sub_nonneg.mpr (hfg i)

/-- `matExp A` is positive definite for any Hermitian `A`. -/
theorem posDef_matExp {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (matExp A).PosDef :=
  posDef_cfc hA fun _ ↦ Real.exp_pos _

/-- `matLog (matExp A) = A` for any Hermitian `A`. -/
theorem matLog_matExp {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : matLog (matExp A) = A := by
  have hcomp : cfc Real.log (cfc Real.exp A) = cfc (fun x ↦ Real.log (Real.exp x)) A := by
    refine (cfc_comp Real.log Real.exp A (ha := hA) (hf := Real.continuous_exp.continuousOn)
      (hg := ?_)).symm
    exact Real.continuousOn_log.mono fun y hy ↦ by
      rcases hy with ⟨x, _, rfl⟩; exact (Real.exp_pos x).ne'
  unfold matLog matExp
  rw [hcomp]
  have hid : cfc (fun x ↦ Real.log (Real.exp x)) A = cfc id A :=
    cfc_congr fun x _ ↦ Real.log_exp x
  rw [hid]
  exact cfc_id ℝ A

/-- `matExp (matLog A) = A` for any positive definite `A`. -/
theorem matExp_matLog {A : Matrix ι ι ℂ} (hA : A.PosDef) : matExp (matLog A) = A := by
  have hAh : A.IsHermitian := hA.isHermitian
  have hlog_cont : ContinuousOn Real.log (spectrum ℝ A) :=
    Real.continuousOn_log.mono fun x hx ↦ by
      rw [hAh.spectrum_real_eq_range_eigenvalues] at hx
      rcases hx with ⟨i, rfl⟩
      exact (hA.eigenvalues_pos i).ne'
  have hcomp : cfc Real.exp (cfc Real.log A) = cfc (fun x ↦ Real.exp (Real.log x)) A :=
    (cfc_comp Real.exp Real.log A (ha := hAh)
      (hg := Real.continuous_exp.continuousOn) (hf := hlog_cont)).symm
  unfold matExp matLog
  rw [hcomp]
  have hid : cfc (fun x ↦ Real.exp (Real.log x)) A = cfc (id : ℝ → ℝ) A := by
    refine cfc_congr fun x hx ↦ ?_
    rw [hAh.spectrum_real_eq_range_eigenvalues] at hx
    rcases hx with ⟨i, rfl⟩
    exact Real.exp_log (hA.eigenvalues_pos i)
  rw [hid]
  exact cfc_id ℝ A

/-- `matExp (c • 1) = (exp c : ℂ) • 1`. -/
theorem matExp_real_smul_one (c : ℝ) :
    matExp (c • (1 : Matrix ι ι ℂ)) = ((Real.exp c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  have hH : (c • (1 : Matrix ι ι ℂ)).IsHermitian :=
    isHermitian_real_smul c Matrix.isHermitian_one
  have heig : ∀ i, hH.eigenvalues i = c := by
    intro i
    have hmem : hH.eigenvalues i ∈ spectrum ℝ (c • (1 : Matrix ι ι ℂ)) :=
      hH.eigenvalues_mem_spectrum_real i
    have hspec : hH.eigenvalues i = c := by
      have hvec := hH.mulVec_eigenvectorBasis i
      have hsmul : (c • (1 : Matrix ι ι ℂ)) *ᵥ (hH.eigenvectorBasis i).ofLp =
          ((c : ℝ) : ℂ) • (hH.eigenvectorBasis i).ofLp := by
        ext j
        simp [Matrix.mulVec, dotProduct, Matrix.one_apply, Complex.real_smul]
      rw [hsmul] at hvec
      have hne : (hH.eigenvectorBasis i).ofLp ≠ 0 := by
        intro h0
        have h1 := hH.eigenvectorBasis.orthonormal.1 i
        have : ‖hH.eigenvectorBasis i‖ = 0 := by
          rw [PiLp.norm_eq_of_L2]; simp [h0]
        linarith
      rcases Function.ne_iff.mp hne with ⟨j, hj⟩
      have hcoord := congrFun hvec j
      simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul] at hcoord
      have hC : ((c : ℝ) : ℂ) = ((hH.eigenvalues i : ℝ) : ℂ) :=
        mul_right_cancel₀ hj hcoord
      exact (Complex.ofReal_injective hC).symm
    exact hspec
  unfold matExp
  rw [cfc_eq_conj_diagonal hH Real.exp]
  have hdiag : Matrix.diagonal (fun i ↦ ((Real.exp (hH.eigenvalues i) : ℝ) : ℂ)) =
      ((Real.exp c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    simp_rw [heig]
    exact diagonal_const_eq_smul_one _
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Matrix.star_eq_conjTranspose,
    ← Unitary.coe_star, Unitary.coe_mul_star_self hH.eigenvectorUnitary]

/-! ### Klein's inequality, Gibbs variational formula, and Lieb's concavity theorem -/

/-- Klein's inequality: for `A ⪰ 0` and `B ≻ 0`, `\Tr(A - B) ≤ D(A ‖ B)`. -/
theorem klein_inequality {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosDef) :
    A.trace.re - B.trace.re ≤ relativeEntropyReal A B := by
  have hAh := hA.isHermitian
  have hBh := hB.isHermitian
  rw [relativeEntropyReal_eq_sum_eigenbasis hAh hBh]
  let W : Matrix ι ι ℂ := (hAh.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
    (hBh.eigenvectorUnitary : Matrix ι ι ℂ)
  let w (i j : ι) : ℝ := Complex.normSq (W i j)
  have hrow : ∀ i, ∑ j, w i j = 1 := sum_eigenbasis_overlap_row hAh hBh
  have hcol : ∀ j, ∑ i, w i j = 1 := by
    intro j
    have hW : Wᴴ * W = 1 := by
      simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (hAh.eigenvectorUnitary : Matrix ι ι ℂ)
          (hAh.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ (hBh.eigenvectorUnitary : Matrix ι ι ℂ),
        show (hAh.eigenvectorUnitary : Matrix ι ι ℂ) *
          (hAh.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 1
          from Unitary.coe_mul_star_self hAh.eigenvectorUnitary,
        Matrix.one_mul]
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hBh.eigenvectorUnitary
    have hdiag := congrFun (congrFun hW j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
    have hre := congrArg Complex.re hdiag
    simp only [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have htrA : A.trace.re = ∑ i, hAh.eigenvalues i := by
    have := trace_cfc_re hAh id
    rwa [cfc_id ℝ A] at this
  have htrB : B.trace.re = ∑ j, hBh.eigenvalues j := by
    have := trace_cfc_re hBh id
    rwa [cfc_id ℝ B] at this
  have hLHS : A.trace.re - B.trace.re =
      ∑ i, ∑ j, (hAh.eigenvalues i - hBh.eigenvalues j) * w i j := by
    rw [htrA, htrB]
    have h1 : (∑ i, hAh.eigenvalues i) = ∑ i, ∑ j, hAh.eigenvalues i * w i j := by
      refine Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, hrow i, mul_one]
    have h2 : (∑ j, hBh.eigenvalues j) = ∑ i, ∑ j, hBh.eigenvalues j * w i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, hcol j, mul_one]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hLHS]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
  have ha : 0 ≤ hAh.eigenvalues i := hA.eigenvalues_nonneg i
  have hb : 0 < hBh.eigenvalues j := hB.eigenvalues_pos j
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · rw [← ha0]; linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hb hapos)
    rw [Real.log_div hb.ne' hapos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hapos.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hapos.ne', mul_one] at hmul
    linarith

/-- Gibbs variational inequality: for Hermitian `H`, `A ≻ 0`, and `Y ⪰ 0`,
`\Tr(Y H) + \Tr Y - D(Y ‖ A) ≤ \Tr \exp(H + \log A)`. -/
theorem gibbs_variational_le {H A Y : Matrix ι ι ℂ} (hH : H.IsHermitian) (hA : A.PosDef)
    (hY : Y.PosSemidef) :
    (Y * H).trace.re + Y.trace.re - relativeEntropyReal Y A ≤
      (matExp (H + matLog A)).trace.re := by
  have hHL : (H + matLog A).IsHermitian := hH.add (isHermitian_cfc hA.isHermitian Real.log)
  set B := matExp (H + matLog A)
  have hB : B.PosDef := posDef_matExp hHL
  have hlogB : matLog B = H + matLog A := matLog_matExp hHL
  have hrel : relativeEntropyReal Y B = relativeEntropyReal Y A - (Y * H).trace.re := by
    unfold relativeEntropyReal
    change (Y * (matLog Y - matLog B)).trace.re =
      (Y * (matLog Y - matLog A)).trace.re - (Y * H).trace.re
    rw [hlogB, show matLog Y - (H + matLog A) = (matLog Y - matLog A) - H by abel,
      Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  linarith [klein_inequality hY hB]

/-- Equality case of the Gibbs variational formula at `Y = \exp(H + \log A)`. -/
theorem gibbs_variational_eq {H A : Matrix ι ι ℂ} (hH : H.IsHermitian) (hA : A.PosDef) :
    let Y := matExp (H + matLog A)
    (Y * H).trace.re + Y.trace.re - relativeEntropyReal Y A = Y.trace.re := by
  dsimp only
  have hHL : (H + matLog A).IsHermitian := hH.add (isHermitian_cfc hA.isHermitian Real.log)
  set Y := matExp (H + matLog A)
  have hlogY : matLog Y = H + matLog A := matLog_matExp hHL
  have hrel : relativeEntropyReal Y A = (Y * H).trace.re := by
    unfold relativeEntropyReal
    change (Y * (matLog Y - matLog A)).trace.re = (Y * H).trace.re
    rw [hlogY, add_sub_cancel_right]
  linarith

/-- Lieb's concavity theorem via joint convexity of Umegaki relative entropy:
for any Hermitian `H`, finite nonnegative weights summing to `1`, and positive definite `A k`,
`\sum_k w_k \Tr \exp(H + \log A_k) ≤ \Tr \exp(H + \log(\sum_k w_k A_k))`. -/
theorem lieb_concavity {κ : Type*} [Fintype κ] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (A : κ → Matrix ι ι ℂ) (hA : ∀ k, (A k).PosDef) :
    ∑ k, w k * (matExp (H + matLog (A k))).trace.re ≤
      (matExp (H + matLog (∑ k, w k • A k))).trace.re := by
  classical
  let Y (k : κ) := matExp (H + matLog (A k))
  have hHL (k : κ) : (H + matLog (A k)).IsHermitian :=
    hH.add (isHermitian_cfc (hA k).isHermitian Real.log)
  have hYpd (k : κ) : (Y k).PosDef := posDef_matExp (hHL k)
  let Ybar := ∑ k, w k • Y k
  let Abar := ∑ k, w k • A k
  have hYbar : Ybar.PosSemidef := posSemidef_sum _ fun k _ ↦ (hYpd k).posSemidef.smul (hw k)
  have hAbar : Abar.PosDef := by
    have hne : ∃ k₀, 0 < w k₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ k, w k ≤ 0 := Finset.sum_nonpos fun k _ ↦ hall k
      linarith
    rcases hne with ⟨k₀, hk₀⟩
    have hsum_eq : Abar = w k₀ • A k₀ + ∑ k ∈ Finset.univ.erase k₀, w k • A k :=
      (Finset.add_sum_erase Finset.univ (fun k ↦ w k • A k) (Finset.mem_univ k₀)).symm
    rw [hsum_eq]
    have h1 : (w k₀ • A k₀).PosDef := posDef_real_smul hk₀ (hA k₀)
    have h2 : (∑ k ∈ Finset.univ.erase k₀, w k • A k).PosSemidef :=
      posSemidef_sum _ fun k _ ↦ (hA k).posSemidef.smul (hw k)
    exact h1.add_posSemidef h2
  have hconv := relativeEntropy_sum_smul_le w hw Y A (fun k ↦ (hYpd k).posSemidef)
    (fun k ↦ (hA k).posSemidef)
  rw [relativeEntropy_of_supportLE (supportLE_of_posDef hAbar)] at hconv
  have hconvR : relativeEntropyReal Ybar Abar ≤ ∑ k, w k * relativeEntropyReal (Y k) (A k) := by
    have hrhs : (∑ k, (w k : WithTop ℝ) * relativeEntropy (Y k) (A k)) =
        ((∑ k, w k * relativeEntropyReal (Y k) (A k) : ℝ) : WithTop ℝ) := by
      rw [WithTop.coe_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [relativeEntropy_of_supportLE (supportLE_of_posDef (hA k)), WithTop.coe_mul]
    rw [hrhs, WithTop.coe_le_coe] at hconv
    exact hconv
  have hlin1 : (Ybar * H).trace.re = ∑ k, w k * (Y k * H).trace.re := by
    simp only [Ybar, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  have hlin2 : Ybar.trace.re = ∑ k, w k * (Y k).trace.re := by
    simp only [Ybar, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  have hLHS : ∑ k, w k * (Y k).trace.re =
      (Ybar * H).trace.re + Ybar.trace.re - ∑ k, w k * relativeEntropyReal (Y k) (A k) := by
    rw [hlin1, hlin2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heq := gibbs_variational_eq hH (hA k)
    dsimp only at heq
    have hscaled := congrArg (w k * ·) heq
    linarith
  linarith [gibbs_variational_le hH hAbar hYbar]

/-- Trace monotonicity of `matExp`: if `H₁ ⪯ H₂`, then `\Tr \exp H₁ ≤ \Tr \exp H₂`. -/
theorem trace_matExp_mono {H₁ H₂ : Matrix ι ι ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hle : (H₂ - H₁).PosSemidef) : (matExp H₁).trace.re ≤ (matExp H₂).trace.re := by
  have h1pd : (1 : Matrix ι ι ℂ).PosDef := Matrix.PosDef.one
  have hlog1 : matLog (1 : Matrix ι ι ℂ) = 0 := by
    have h0 : matExp (0 : Matrix ι ι ℂ) = 1 := by
      have := matExp_real_smul_one (ι := ι) 0
      simpa using this
    rw [← h0, matLog_matExp Matrix.isHermitian_zero]
  have heq := gibbs_variational_eq hH₁ h1pd
  dsimp only at heq
  rw [hlog1, add_zero] at heq
  have hgibbs := gibbs_variational_le hH₂ h1pd (posDef_matExp hH₁).posSemidef
  rw [hlog1, add_zero] at hgibbs
  have htr_diff : 0 ≤ (matExp H₁ * (H₂ - H₁)).trace.re :=
    (Complex.nonneg_iff.mp ((posDef_matExp hH₁).posSemidef.trace_mul_nonneg hle)).1
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at htr_diff
  linarith

/-! ### Operator monotonicity of `matLog` -/

/-- Matrix inverse reverses the Loewner order on positive definite matrices:
`0 ≺ A ⪯ B → B⁻¹ ⪯ A⁻¹`. -/
theorem posDef_inv_anti {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : (B - A).PosSemidef) : (A⁻¹ - B⁻¹).PosSemidef := by
  set Bmh : Matrix ι ι ℂ := cfc (fun x ↦ (Real.sqrt x)⁻¹) B
  set Bph : Matrix ι ι ℂ := cfc Real.sqrt B
  have hBmh_h : Bmh.IsHermitian := isHermitian_cfc hB.isHermitian _
  have hBmh_inv : Bmh * Bph = 1 :=
    cfc_mul_cfc_eq_one hB.isHermitian fun i ↦
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hB.eigenvalues_pos i)).ne'
  have hBph_inv : Bph * Bmh = 1 :=
    cfc_mul_cfc_eq_one hB.isHermitian fun i ↦
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (hB.eigenvalues_pos i)).ne'
  have hB_eq : B = Bph * Bph := by
    dsimp only [Bph]
    rw [cfc_mul_cfc hB.isHermitian, cfc_eq_conj_diagonal hB.isHermitian]
    conv_lhs => rw [self_eq_cfc_id hB.isHermitian, cfc_eq_conj_diagonal hB.isHermitian]
    congr 2; ext i j
    simp [Matrix.diagonal_apply, -Complex.ofReal_mul, Real.mul_self_sqrt (hB.eigenvalues_pos i).le]
  have hBB : Bmh * B * Bmh = 1 := by
    calc Bmh * B * Bmh = (Bmh * Bph) * (Bph * Bmh) := by rw [hB_eq]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hBmh_inv, hBph_inv, Matrix.mul_one]
  set M := Bmh * A * Bmh
  have hM_pd : M.PosDef := by
    have hMeq : M = Bmhᴴ * A * Bmh := by rw [hBmh_h.eq]
    rw [hMeq]
    refine hA.conjTranspose_mul_mul_same fun v₁ v₂ hv ↦ ?_
    have h1 := congrArg (Bph *ᵥ ·) hv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hBph_inv, Matrix.one_mulVec,
      Matrix.one_mulVec] at h1
    exact h1
  have hM_le_one : (1 - M).PosSemidef := by
    have heq : 1 - M = Bmhᴴ * (B - A) * Bmh := by
      rw [hBmh_h.eq, Matrix.mul_sub, Matrix.sub_mul, hBB]
    rw [heq]
    exact hAB.conjTranspose_mul_mul_same Bmh
  have hM_eig_le : ∀ i, hM_pd.isHermitian.eigenvalues i ≤ 1 := by
    intro i
    let v := (hM_pd.isHermitian.eigenvectorBasis i : EuclideanSpace ℂ ι).ofLp
    have hv_norm : dotProduct (star v) v = 1 := by
      have h1 := hM_pd.isHermitian.eigenvectorBasis.orthonormal.1 i
      rw [PiLp.norm_eq_of_L2] at h1
      have hsq : ∑ j, ‖v j‖ ^ 2 = 1 := by
        have := congrArg (· ^ 2) h1
        rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _), one_pow] at this
        exact this
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_sum, hsq, Complex.ofReal_one]
    have hge := hM_le_one.re_dotProduct_nonneg v
    simp only [RCLike.re_to_complex, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      Complex.sub_re, hv_norm, Complex.one_re] at hge
    have heig : (dotProduct (star v) (M *ᵥ v)).re = hM_pd.isHermitian.eigenvalues i := by
      have hv_eig := hM_pd.isHermitian.mulVec_eigenvectorBasis i
      change (dotProduct (star v) (M *ᵥ v)).re = _
      rw [hv_eig, dotProduct_smul, hv_norm, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one]
    linarith
  have hMinv : M⁻¹ = cfc (fun x : ℝ ↦ x⁻¹) M := by
    refine Matrix.inv_eq_right_inv ?_
    conv_lhs => arg 1; rw [self_eq_cfc_id hM_pd.isHermitian]
    exact cfc_mul_cfc_eq_one hM_pd.isHermitian fun i ↦
      mul_inv_cancel₀ (hM_pd.eigenvalues_pos i).ne'
  have hMinv_ge_one : (M⁻¹ - 1).PosSemidef := by
    have hone : (1 : Matrix ι ι ℂ) = cfc (fun _ : ℝ ↦ (1 : ℝ)) M := by
      simpa using (cfc_const_real hM_pd.isHermitian 1).symm
    rw [hMinv, hone]
    exact posSemidef_cfc_sub hM_pd.isHermitian fun i ↦
      (one_le_inv₀ (hM_pd.eigenvalues_pos i)).mpr (hM_eig_le i)
  have hAinv : Bmh * M⁻¹ * Bmh = A⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    have hM_mul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr (by
      have hdp := hM_pd.det_pos
      intro h0
      rw [h0] at hdp
      exact lt_irrefl 0 hdp))
    calc A * (Bmh * M⁻¹ * Bmh) = (Bph * Bmh) * A * (Bmh * M⁻¹ * Bmh) := by
          rw [hBph_inv, Matrix.one_mul]
      _ = Bph * ((Bmh * A * Bmh) * M⁻¹) * Bmh := by simp [Matrix.mul_assoc]
      _ = Bph * 1 * Bmh := by rw [hM_mul]
      _ = 1 := by rw [Matrix.mul_one, hBph_inv]
  have hBinv : Bmh * Bmh = B⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc B * (Bmh * Bmh) = (Bph * Bph) * (Bmh * Bmh) := by rw [← hB_eq]
      _ = Bph * (Bph * Bmh) * Bmh := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hBph_inv, Matrix.mul_one, hBph_inv]
  have hfinal : A⁻¹ - B⁻¹ = Bmhᴴ * (M⁻¹ - 1) * Bmh := by
    rw [hBmh_h.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hAinv, hBinv]
  rw [hfinal]
  exact hMinv_ge_one.conjTranspose_mul_mul_same Bmh

/-- Spectral quadratic form of `(t + 1)⁻¹ I - (t I + X)⁻¹` for positive definite `X` and `t ≥ 0`. -/
private theorem quadForm_resolvent_eq {X : Matrix ι ι ℂ} (hX : X.PosDef) (v : ι → ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    (star v ⬝ᵥ (((t + 1)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) -
      (t • (1 : Matrix ι ι ℂ) + X)⁻¹) *ᵥ v).re =
    ∑ i, Complex.normSq (((hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v) i) *
      ((t + 1)⁻¹ - (t + hX.isHermitian.eigenvalues i)⁻¹) := by
  have hinv : (t • (1 : Matrix ι ι ℂ) + X)⁻¹ = cfc (fun x : ℝ ↦ (t + x)⁻¹) X := by
    refine Matrix.inv_eq_right_inv ?_
    have htX : t • (1 : Matrix ι ι ℂ) + X = cfc (fun x : ℝ ↦ t + x) X := by
      rw [← cfc_const_real hX.isHermitian t]
      conv_lhs => arg 2; rw [self_eq_cfc_id hX.isHermitian]
      rw [cfc_eq_conj_diagonal hX.isHermitian, cfc_eq_conj_diagonal hX.isHermitian,
        cfc_eq_conj_diagonal hX.isHermitian, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply]; split_ifs <;> simp
    rw [htX]
    exact cfc_mul_cfc_eq_one hX.isHermitian fun i ↦
      mul_inv_cancel₀ (add_pos_of_nonneg_of_pos ht (hX.eigenvalues_pos i)).ne'
  have hres : ((t + 1)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) - (t • (1 : Matrix ι ι ℂ) + X)⁻¹ =
      cfc (fun x : ℝ ↦ (t + 1)⁻¹ - (t + x)⁻¹) X := by
    rw [hinv, ← cfc_const_real hX.isHermitian (t + 1)⁻¹, cfc_eq_conj_diagonal hX.isHermitian,
      cfc_eq_conj_diagonal hX.isHermitian, cfc_eq_conj_diagonal hX.isHermitian,
      ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> simp
  rw [hres]
  exact quadForm_cfc_re hX.isHermitian _ v

/-- Operator monotonicity of `matLog`: if `0 ≺ A ⪯ B`, then `\log A ⪯ \log B`. -/
theorem matLog_mono {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : (B - A).PosSemidef) : (matLog B - matLog A).PosSemidef := by
  have hBh := isHermitian_cfc hB.isHermitian Real.log
  have hAh := isHermitian_cfc hA.isHermitian Real.log
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hBh.sub hAh, fun v ↦ ?_⟩
  rw [Complex.nonneg_iff]
  have hHerm : (matLog B - matLog A).IsHermitian := hBh.sub hAh
  have him : (star v ⬝ᵥ (matLog B - matLog A) *ᵥ v).im = 0 := by
    have hconj := congrArg Complex.im (hHerm.star_dotProduct_mulVec_comm v v)
    simp only [Complex.star_def, Complex.conj_im] at hconj
    linarith
  refine ⟨?_, him.symm⟩
  have hlim : ∀ (X : Matrix ι ι ℂ) (hX : X.PosDef),
      Filter.Tendsto
        (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R,
          (star v ⬝ᵥ (((t + 1)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) -
            (t • (1 : Matrix ι ι ℂ) + X)⁻¹) *ᵥ v).re)
        Filter.atTop (nhds (star v ⬝ᵥ matLog X *ᵥ v).re) := by
    intro X hX
    let c (i : ι) : ℝ :=
      Complex.normSq (((hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v) i)
    have hquad_log : (star v ⬝ᵥ matLog X *ᵥ v).re =
        ∑ i, c i * Real.log (hX.isHermitian.eigenvalues i) :=
      quadForm_cfc_re hX.isHermitian Real.log v
    have hint_eq : ∀ R : ℝ, 0 ≤ R →
        (∫ t in (0 : ℝ)..R,
          (star v ⬝ᵥ (((t + 1)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) -
            (t • (1 : Matrix ι ι ℂ) + X)⁻¹) *ᵥ v).re) =
        ∑ i, c i * (Real.log (hX.isHermitian.eigenvalues i) +
          Real.log ((R + 1) / (R + hX.isHermitian.eigenvalues i))) := by
      intro R hR
      have hcongr : ∫ t in (0 : ℝ)..R,
          (star v ⬝ᵥ (((t + 1)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) -
            (t • (1 : Matrix ι ι ℂ) + X)⁻¹) *ᵥ v).re =
          ∫ t in (0 : ℝ)..R, ∑ i, c i * ((t + 1)⁻¹ - (t + hX.isHermitian.eigenvalues i)⁻¹) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hR] at ht
        exact quadForm_resolvent_eq hX v ht.1
      rw [hcongr]
      have hterm_int : ∀ i : ι,
          IntervalIntegrable
            (fun t : ℝ ↦ c i * ((t + 1)⁻¹ - (t + hX.isHermitian.eigenvalues i)⁻¹))
            volume 0 R ∧
          (∫ t in (0 : ℝ)..R, c i * ((t + 1)⁻¹ - (t + hX.isHermitian.eigenvalues i)⁻¹)) =
            c i * (Real.log (hX.isHermitian.eigenvalues i) +
              Real.log ((R + 1) / (R + hX.isHermitian.eigenvalues i))) := by
        intro i
        have hlam : 0 < hX.isHermitian.eigenvalues i := hX.eigenvalues_pos i
        have hcont : ContinuousOn (fun t : ℝ ↦ (t + 1)⁻¹ - (t + hX.isHermitian.eigenvalues i)⁻¹)
            (Set.uIcc 0 R) := by
          rw [Set.uIcc_of_le hR]
          refine ContinuousOn.sub ?_ ?_
          · exact (continuous_id.add continuous_const).continuousOn.inv₀ fun t ht ↦ by
              dsimp only [Pi.add_apply, id_eq]; linarith [ht.1]
          · exact (continuous_id.add continuous_const).continuousOn.inv₀ fun t ht ↦ by
              dsimp only [Pi.add_apply, id_eq]; linarith [ht.1]
        have hi_int : IntervalIntegrable
            (fun t : ℝ ↦ (t + 1)⁻¹ - (t + hX.isHermitian.eigenvalues i)⁻¹) volume 0 R :=
          hcont.intervalIntegrable
        refine ⟨hi_int.const_mul (c i), ?_⟩
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) R,
            HasDerivAt (fun s ↦ Real.log (s + 1) - Real.log (s + hX.isHermitian.eigenvalues i))
              ((t + 1)⁻¹ - (t + hX.isHermitian.eigenvalues i)⁻¹) t := by
          intro t ht
          rw [Set.uIcc_of_le hR] at ht
          have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) (1 / (t + 1)) t := by
            have hd := (hasDerivAt_id t).add_const (1 : ℝ)
            simpa using hd.log (by dsimp only [id_eq]; linarith [ht.1])
          have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (s + hX.isHermitian.eigenvalues i))
              (1 / (t + hX.isHermitian.eigenvalues i)) t := by
            have hd := (hasDerivAt_id t).add_const (hX.isHermitian.eigenvalues i)
            simpa using hd.log (by dsimp only [id_eq]; linarith [ht.1])
          have hsub := h1.sub h2
          rw [one_div, one_div] at hsub
          exact hsub
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi_int]
        rw [zero_add, zero_add, Real.log_one, zero_sub,
          Real.log_div (by linarith) (by linarith)]
        ring
      rw [intervalIntegral.integral_finsetSum fun i _ ↦ (hterm_int i).1]
      refine Finset.sum_congr rfl fun i _ ↦ (hterm_int i).2
    rw [hquad_log]
    have hlim_sum : Filter.Tendsto
        (fun R : ℝ ↦ ∑ i, c i * (Real.log (hX.isHermitian.eigenvalues i) +
          Real.log ((R + 1) / (R + hX.isHermitian.eigenvalues i))))
        Filter.atTop (nhds (∑ i, c i * Real.log (hX.isHermitian.eigenvalues i))) := by
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      have hlam : 0 < hX.isHermitian.eigenvalues i := hX.eigenvalues_pos i
      have hfrac : Filter.Tendsto (fun R : ℝ ↦ (R + 1) / (R + hX.isHermitian.eigenvalues i))
          Filter.atTop (nhds 1) := by
        have hrew : (fun R : ℝ ↦ (R + 1) / (R + hX.isHermitian.eigenvalues i)) =ᶠ[Filter.atTop]
            (fun R : ℝ ↦ (1 + R⁻¹) / (1 + hX.isHermitian.eigenvalues i * R⁻¹)) := by
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
          field_simp [hR.ne']
        refine Filter.Tendsto.congr' hrew.symm ?_
        have h1 : Filter.Tendsto (fun R : ℝ ↦ 1 + R⁻¹) Filter.atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add tendsto_inv_atTop_zero
        have h2 : Filter.Tendsto (fun R : ℝ ↦ 1 + hX.isHermitian.eigenvalues i * R⁻¹)
            Filter.atTop (nhds (1 + hX.isHermitian.eigenvalues i * 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
        have hdiv := h1.div h2 (by norm_num)
        simp only [add_zero, mul_zero, div_one] at hdiv
        exact hdiv
      have hlog1 : Filter.Tendsto
          (fun R : ℝ ↦ Real.log ((R + 1) / (R + hX.isHermitian.eigenvalues i)))
          Filter.atTop (nhds (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hfrac
      rw [Real.log_one] at hlog1
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.add hlog1)
    refine hlim_sum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    exact (hint_eq R hR).symm
  have hle_int : ∀ᶠ R : ℝ in Filter.atTop,
      (∫ t in (0 : ℝ)..R,
        (star v ⬝ᵥ (((t + 1)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) -
          (t • (1 : Matrix ι ι ℂ) + A)⁻¹) *ᵥ v).re) ≤
      (∫ t in (0 : ℝ)..R,
        (star v ⬝ᵥ (((t + 1)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) -
          (t • (1 : Matrix ι ι ℂ) + B)⁻¹) *ᵥ v).re) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    have hpt : ∀ t ∈ Set.uIcc (0 : ℝ) R,
        (star v ⬝ᵥ (((t + 1)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) -
          (t • (1 : Matrix ι ι ℂ) + A)⁻¹) *ᵥ v).re ≤
        (star v ⬝ᵥ (((t + 1)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) -
          (t • (1 : Matrix ι ι ℂ) + B)⁻¹) *ᵥ v).re := by
      intro t ht
      rw [Set.uIcc_of_le hR] at ht
      have htA : (t • (1 : Matrix ι ι ℂ) + A).PosDef := by
        rw [add_comm]; exact hA.add_posSemidef (Matrix.PosSemidef.one.smul ht.1)
      have htB : (t • (1 : Matrix ι ι ℂ) + B).PosDef := by
        rw [add_comm]; exact hB.add_posSemidef (Matrix.PosSemidef.one.smul ht.1)
      have htAB : ((t • (1 : Matrix ι ι ℂ) + B) - (t • (1 : Matrix ι ι ℂ) + A)).PosSemidef := by
        simpa [add_sub_add_left_eq_sub] using hAB
      have hanti := (posDef_inv_anti htA htB htAB).re_dotProduct_nonneg v
      simp only [RCLike.re_to_complex, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
        at hanti ⊢
      linarith
    have hint : ∀ (X : Matrix ι ι ℂ) (hX : X.PosDef),
        IntervalIntegrable (fun t : ℝ ↦
          (star v ⬝ᵥ (((t + 1)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) -
            (t • (1 : Matrix ι ι ℂ) + X)⁻¹) *ᵥ v).re) volume 0 R := by
      intro X hX
      have hcont : ContinuousOn (fun t : ℝ ↦
          ∑ i, Complex.normSq (((hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v) i) *
            ((t + 1)⁻¹ - (t + hX.isHermitian.eigenvalues i)⁻¹)) (Set.uIcc 0 R) := by
        rw [Set.uIcc_of_le hR]
        refine continuousOn_finsetSum Finset.univ fun i _ ↦
          ContinuousOn.mul continuousOn_const (ContinuousOn.sub ?_ ?_)
        · exact (continuous_id.add continuous_const).continuousOn.inv₀ fun t ht ↦ by
            dsimp only [Pi.add_apply, id_eq]; linarith [ht.1]
        · exact (continuous_id.add continuous_const).continuousOn.inv₀ fun t ht ↦ by
            dsimp only [Pi.add_apply, id_eq]; linarith [ht.1, hX.eigenvalues_pos i]
      refine hcont.intervalIntegrable.congr fun t ht ↦ ?_
      rw [Set.uIoc_of_le hR] at ht
      exact (quadForm_resolvent_eq hX v ht.1.le).symm
    exact intervalIntegral.integral_mono_on hR (hint A hA) (hint B hB) (fun t ht ↦
      hpt t (by rwa [Set.uIcc_of_le hR]))
  have hle_fin := le_of_tendsto_of_tendsto (hlim A hA) (hlim B hB) hle_int
  simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  linarith

end Cslib.Probability
