/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import CslibFrontier.Probability.MatrixCalculus
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith

/-!
# Klein's Inequality, Trace-Exponential Monotonicity, and Lieb's Concavity over `ℝ`

Transfers Klein's inequality, trace-exponential Loewner monotonicity, and Lieb's concavity theorem
[Lieb1973], [Ruskai2007], [Tropp2012] from complex Hermitian matrices
(`CslibFrontier.Probability.MatrixCalculus`) to real symmetric matrices (`Matrix ι ι ℝ`) using
Mathlib's `NormedSpace.exp` and `CFC.log` directly via the continuous `ℝ`-`StarAlgHom`
`Matrix.map Complex.ofReal`, and proves the matrix log-cosh bound needed for matrix Azuma/Freedman
martingales.

## Main results

* `Matrix.posDef_exp_of_isHermitian`: `NormedSpace.exp A ≻ 0` for real symmetric `A`.
* `Matrix.trace_mul_sub_log_add_one_le_trace_exp`: Klein's inequality over `ℝ`,
  `Tr(A (M - log A + 1)) ≤ Tr(exp M)` [Lieb1973], [Ruskai2007].
* `Matrix.trace_exp_mono_of_le`: Loewner monotonicity `P ≤ Q → Tr(exp P) ≤ Tr(exp Q)` [Tropp2012].
* `Matrix.trace_exp_add_log_sum_le`: Lieb's concavity theorem over `ℝ`,
  `∑ k, w k * Tr(exp(H + log (B k))) ≤ Tr(exp(H + log(∑ k, w k • B k)))` [Lieb1973], [Tropp2012].
* `Matrix.trace_exp_add_log_midpoint_le`: midpoint specialization of Lieb's concavity theorem.
* `Matrix.log_midpoint_exp_neg_le_sq_div_two`: matrix log-cosh bound
  `log((exp A + exp (-A)) / 2) ≤ (1 / 2) • A ^ 2` [Tropp2012].

## References

* [E. H. Lieb, *Convex trace functions and the Wigner–Yanase–Dyson conjecture*][Lieb1973]
* [M. B. Ruskai, *Another short and elementary proof of strong subadditivity of quantum
  entropy*][Ruskai2007]
* [J. A. Tropp, *User-Friendly Tail Bounds for Sums of Random Matrices*][Tropp2012]
-/

public section

namespace Matrix

open Finset Cslib.Probability
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

section RealToComplex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise coercion `Matrix ι ι ℝ →⋆ₐ[ℝ] Matrix ι ι ℂ`. -/
private def ofRealStarAlgHom : Matrix ι ι ℝ →⋆ₐ[ℝ] Matrix ι ι ℂ where
  toFun A := A.map Complex.ofReal
  map_one' := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  map_mul' A B := by
    ext i j
    simp [Matrix.mul_apply]
  map_zero' := by
    ext i j
    simp
  map_add' A B := by
    ext i j
    simp
  commutes' r := by
    ext i j
    by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one, h]
  map_star' A := by
    ext i j
    simp [Matrix.star_eq_conjTranspose]

private theorem ofRealStarAlgHom_continuous : Continuous (ofRealStarAlgHom (ι := ι)) :=
  (ofRealStarAlgHom (ι := ι)).toLinearMap.continuous_of_finiteDimensional

private theorem ofRealStarAlgHom_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (ofRealStarAlgHom A).IsHermitian := by
  change star (ofRealStarAlgHom A) = ofRealStarAlgHom A
  rw [← map_star]
  exact congrArg ofRealStarAlgHom hA

private theorem ofRealStarAlgHom_trace_re (A : Matrix ι ι ℝ) :
    (ofRealStarAlgHom A).trace.re = A.trace := by
  simp [ofRealStarAlgHom, Matrix.trace]

private theorem ofRealStarAlgHom_quadForm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (v : ι → ℂ) :
    star v ⬝ᵥ ofRealStarAlgHom A *ᵥ v =
      (((Complex.re ∘ v) ⬝ᵥ A *ᵥ (Complex.re ∘ v) +
        (Complex.im ∘ v) ⬝ᵥ A *ᵥ (Complex.im ∘ v) : ℝ) : ℂ) := by
  have hsym : ∀ i j, A j i = A i j := fun i j => congrFun (congrFun hA.eq i) j
  have hcross : (Complex.re ∘ v) ⬝ᵥ A *ᵥ (Complex.im ∘ v) =
      (Complex.im ∘ v) ⬝ᵥ A *ᵥ (Complex.re ∘ v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Function.comp_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j i]
    ring
  apply Complex.ext
  · simp only [dotProduct, Matrix.mulVec, ofRealStarAlgHom, StarAlgHom.coe_mk, Matrix.map_apply,
      Pi.star_apply, Complex.star_def, Complex.re_sum, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Finset.mul_sum,
      Function.comp_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · simp only [dotProduct, Matrix.mulVec, ofRealStarAlgHom, StarAlgHom.coe_mk, Matrix.map_apply,
      Pi.star_apply, Complex.star_def, Complex.im_sum, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, add_zero, zero_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    have him : ∑ i, ∑ j, ((v i).re * (A i j * (v j).im) + -((v i).im * (A i j * (v j).re))) =
        (Complex.re ∘ v) ⬝ᵥ A *ᵥ (Complex.im ∘ v) -
          (Complex.im ∘ v) ⬝ᵥ A *ᵥ (Complex.re ∘ v) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Function.comp_apply,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using
      him.trans (sub_eq_zero.mpr hcross)

private theorem ofRealStarAlgHom_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    (ofRealStarAlgHom A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨ofRealStarAlgHom_isHermitian hA.1, fun v => ?_⟩
  rw [ofRealStarAlgHom_quadForm hA.1 v]
  have h1 : 0 ≤ (Complex.re ∘ v) ⬝ᵥ A *ᵥ (Complex.re ∘ v) := by simpa using hA.2 (Complex.re ∘ v)
  have h2 : 0 ≤ (Complex.im ∘ v) ⬝ᵥ A *ᵥ (Complex.im ∘ v) := by simpa using hA.2 (Complex.im ∘ v)
  exact_mod_cast add_nonneg h1 h2

private theorem ofRealStarAlgHom_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (ofRealStarAlgHom A).PosDef := by
  have hApsd := Matrix.posSemidef_iff_dotProduct_mulVec.mp hA.posSemidef
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨ofRealStarAlgHom_isHermitian hA.1, fun v hv => ?_⟩
  rw [ofRealStarAlgHom_quadForm hA.1 v]
  have hre_or_im : Complex.re ∘ v ≠ 0 ∨ Complex.im ∘ v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv
    ext i
    exact Complex.ext (congrFun hall.1 i) (congrFun hall.2 i)
  have hpos : 0 < (Complex.re ∘ v) ⬝ᵥ A *ᵥ (Complex.re ∘ v) +
      (Complex.im ∘ v) ⬝ᵥ A *ᵥ (Complex.im ∘ v) := by
    rcases hre_or_im with hre | him
    · exact add_pos_of_pos_of_nonneg (by simpa using hA.2 hre) (by simpa using hApsd.2 _)
    · exact add_pos_of_nonneg_of_pos (by simpa using hApsd.2 _) (by simpa using hA.2 him)
  exact_mod_cast hpos

private theorem ofRealStarAlgHom_cfc {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ A)) :
    ofRealStarAlgHom (cfc f A) = cfc f (ofRealStarAlgHom A) :=
  StarAlgHom.map_cfc (ofRealStarAlgHom (ι := ι)) f A hf ofRealStarAlgHom_continuous
    hA.isSelfAdjoint (ofRealStarAlgHom_isHermitian hA).isSelfAdjoint

private theorem ofRealStarAlgHom_exp {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ofRealStarAlgHom (NormedSpace.exp A) = matExp (ofRealStarAlgHom A) := by
  rw [← CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint, matExp_eq_cfc]
  exact ofRealStarAlgHom_cfc hA Real.exp Real.continuous_exp.continuousOn

private theorem ofRealStarAlgHom_log {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ofRealStarAlgHom (CFC.log A) = matLog (ofRealStarAlgHom A) := by
  rw [CFC.log, matLog_eq_cfc]
  refine ofRealStarAlgHom_cfc hA.isHermitian Real.log (Real.continuousOn_log.mono fun x hx => ?_)
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  rcases hx with ⟨i, rfl⟩
  exact (hA.eigenvalues_pos i).ne'

end RealToComplex

section TraceExpResults

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `NormedSpace.exp A` is positive definite for every real symmetric matrix `A`. -/
theorem posDef_exp_of_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (NormedSpace.exp A).PosDef := by
  rw [← CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint, hA.cfc_eq, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  simpa only [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using
    (posDef_diagonal_iff.mpr fun _ => Real.exp_pos _).mul_mul_conjTranspose_same
      (B := (hA.eigenvectorUnitary : Matrix ι ι ℝ))
      (Matrix.vecMul_injective_iff_isUnit.mpr Unitary.isUnit_coe)

/-- **Klein's inequality** over `ℝ` [Lieb1973], [Ruskai2007]: for `A ≻ 0` and real symmetric `M`,
`Tr(A * (M - log A + 1)) ≤ Tr(exp M)`. -/
theorem trace_mul_sub_log_add_one_le_trace_exp {A M : Matrix ι ι ℝ}
    (hA : A.PosDef) (hM : M.IsHermitian) :
    (A * (M - CFC.log A + 1)).trace ≤ (NormedSpace.exp M).trace := by
  have hAℂ : (ofRealStarAlgHom A).PosSemidef := ofRealStarAlgHom_posSemidef hA.posSemidef
  have hMℂ : (ofRealStarAlgHom M).IsHermitian := ofRealStarAlgHom_isHermitian hM
  have hklein := klein_inequality hAℂ (posDef_matExp hMℂ)
  change (ofRealStarAlgHom A).trace.re - (matExp (ofRealStarAlgHom M)).trace.re ≤
    (ofRealStarAlgHom A *
      (matLog (ofRealStarAlgHom A) - matLog (matExp (ofRealStarAlgHom M)))).trace.re at hklein
  rw [matLog_matExp hMℂ, ← ofRealStarAlgHom_log hA, ← map_sub, ← map_mul,
    ofRealStarAlgHom_trace_re, ← ofRealStarAlgHom_exp hM, ofRealStarAlgHom_trace_re,
    ofRealStarAlgHom_trace_re] at hklein
  have hlhs : (A * (M - CFC.log A + 1)).trace = A.trace - (A * (CFC.log A - M)).trace := by
    rw [show A * (M - CFC.log A + 1) = A - A * (CFC.log A - M) by
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one]
      abel, Matrix.trace_sub]
  linarith

/-- **Trace-exponential Loewner monotonicity** over `ℝ` [Tropp2012]: if `P` is real symmetric and
`P ≤ Q` in Loewner order, then `Tr(exp P) ≤ Tr(exp Q)`. -/
theorem trace_exp_mono_of_le {P Q : Matrix ι ι ℝ} (hP : P.IsHermitian) (hPQ : P ≤ Q) :
    (NormedSpace.exp P).trace ≤ (NormedSpace.exp Q).trace := by
  have hsub : (Q - P).PosSemidef := Matrix.le_iff.mp hPQ
  have hQ : Q.IsHermitian := by simpa [sub_add_cancel] using hsub.isHermitian.add hP
  have hsubℂ : (ofRealStarAlgHom Q - ofRealStarAlgHom P).PosSemidef := by
    rw [← map_sub]
    exact ofRealStarAlgHom_posSemidef hsub
  have hmono := trace_matExp_mono (ofRealStarAlgHom_isHermitian hP)
    (ofRealStarAlgHom_isHermitian hQ) hsubℂ
  simpa only [← ofRealStarAlgHom_exp hP, ← ofRealStarAlgHom_exp hQ,
    ofRealStarAlgHom_trace_re] using hmono

/-- **Lieb's concavity theorem** over `ℝ` [Lieb1973], [Tropp2012]: for real symmetric `H`, finite
nonnegative weights `w` summing to `1`, and positive definite `B k`,
`∑ k, w k * Tr(exp(H + log (B k))) ≤ Tr(exp(H + log(∑ k, w k • B k)))`. -/
theorem trace_exp_add_log_sum_le {κ : Type*} [Fintype κ] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (B : κ → Matrix ι ι ℝ) (hB : ∀ k, (B k).PosDef) :
    ∑ k, w k * (NormedSpace.exp (H + CFC.log (B k))).trace ≤
      (NormedSpace.exp (H + CFC.log (∑ k, w k • B k))).trace := by
  classical
  have hBsum : (∑ k, w k • B k).PosDef := by
    have hne : ∃ k₀, 0 < w k₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ k, w k ≤ 0 := Finset.sum_nonpos fun k _ => hall k
      linarith
    rcases hne with ⟨k₀, hk₀⟩
    rw [← Finset.add_sum_erase Finset.univ (fun k => w k • B k) (Finset.mem_univ k₀)]
    exact ((hB k₀).smul hk₀).add_posSemidef
      (posSemidef_sum _ fun k _ => (hB k).posSemidef.smul (hw k))
  have hlieb := lieb_concavity (ofRealStarAlgHom_isHermitian hH) w hw hsum
    (fun k => ofRealStarAlgHom (B k)) (fun k => ofRealStarAlgHom_posDef (hB k))
  have hterm (k : κ) :
      (matExp (ofRealStarAlgHom H + matLog (ofRealStarAlgHom (B k)))).trace.re =
        (NormedSpace.exp (H + CFC.log (B k))).trace := by
    have hHk : (H + CFC.log (B k)).IsHermitian :=
      hH.add (IsSelfAdjoint.log : (CFC.log (B k)).IsHermitian)
    rw [← ofRealStarAlgHom_log (hB k), ← map_add, ← ofRealStarAlgHom_exp hHk,
      ofRealStarAlgHom_trace_re]
  have hrhs :
      (matExp (ofRealStarAlgHom H + matLog (∑ k, w k • ofRealStarAlgHom (B k)))).trace.re =
        (NormedSpace.exp (H + CFC.log (∑ k, w k • B k))).trace := by
    have hmap : ∑ k, w k • ofRealStarAlgHom (B k) = ofRealStarAlgHom (∑ k, w k • B k) := by
      simp [map_sum, map_smul]
    have hHsum : (H + CFC.log (∑ k, w k • B k)).IsHermitian :=
      hH.add (IsSelfAdjoint.log : (CFC.log (∑ k, w k • B k)).IsHermitian)
    rw [hmap, ← ofRealStarAlgHom_log hBsum, ← map_add, ← ofRealStarAlgHom_exp hHsum,
      ofRealStarAlgHom_trace_re]
  simpa only [hterm, hrhs] using hlieb

/-- **Midpoint specialization of Lieb's concavity theorem** over `ℝ` [Lieb1973], [Tropp2012]:
for real symmetric `H` and positive definite `B₀, B₁`,
`(1 / 2) * (Tr(exp(H + log B₀)) + Tr(exp(H + log B₁))) ≤ Tr(exp(H + log((1 / 2) • (B₀ + B₁))))`. -/
theorem trace_exp_add_log_midpoint_le {H B₀ B₁ : Matrix ι ι ℝ}
    (hH : H.IsHermitian) (hB₀ : B₀.PosDef) (hB₁ : B₁.PosDef) :
    (1 / 2 : ℝ) * ((NormedSpace.exp (H + CFC.log B₀)).trace +
        (NormedSpace.exp (H + CFC.log B₁)).trace) ≤
      (NormedSpace.exp (H + CFC.log ((1 / 2 : ℝ) • (B₀ + B₁)))).trace := by
  have h := trace_exp_add_log_sum_le hH (fun _ : Bool => (1 / 2 : ℝ))
    (fun _ => by norm_num) (by norm_num) (fun b => cond b B₁ B₀)
    (fun b => by cases b <;> assumption)
  simpa [Fintype.sum_bool, smul_add, mul_add, add_comm] using h

/-- **Log-cosh matrix inequality** over `ℝ` [Tropp2012]: `(exp A + exp (-A)) / 2 ≻ 0` and
`log((exp A + exp (-A)) / 2) ≤ (1 / 2) • A ^ 2`. -/
theorem log_midpoint_exp_neg_le_sq_div_two {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ((1 / 2 : ℝ) • (NormedSpace.exp A + NormedSpace.exp (-A))).PosDef ∧
      CFC.log ((1 / 2 : ℝ) • (NormedSpace.exp A + NormedSpace.exp (-A))) ≤ (1 / 2 : ℝ) • A ^ 2 := by
  let X := (1 / 2 : ℝ) • (NormedSpace.exp A + NormedSpace.exp (-A))
  refine ⟨((posDef_exp_of_isHermitian hA).add (posDef_exp_of_isHermitian hA.neg)).smul
    (by norm_num), ?_⟩
  have hX_cfc : X = cfc Real.cosh A := by
    rw [show X = (1 / 2 : ℝ) • (cfc Real.exp A + cfc (fun u : ℝ => Real.exp (-u)) A) by
        dsimp only [X]
        rw [← CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint,
          ← CFC.real_exp_eq_normedSpace_exp hA.neg.isSelfAdjoint, ← cfc_comp_neg Real.exp A],
      ← cfc_add (R := ℝ) A Real.exp _, ← cfc_smul (R := ℝ) (1 / 2 : ℝ) _ A]
    exact cfc_congr fun _ _ => by
      simp only [Real.cosh_eq, smul_eq_mul]
      ring
  have hlog_cfc : CFC.log X = cfc (fun u : ℝ => Real.log (Real.cosh u)) A := by
    rw [CFC.log, hX_cfc, ← cfc_comp' Real.log Real.cosh A (Real.continuousOn_log.mono fun _
      ⟨u, _, hu⟩ => hu ▸ (Real.cosh_pos u).ne')]
  have hsq_cfc : (1 / 2 : ℝ) • A ^ 2 = cfc (fun u : ℝ => (1 / 2 : ℝ) * u ^ 2) A := by
    rw [← cfc_pow_id (R := ℝ) A 2 hA.isSelfAdjoint, ← cfc_smul (R := ℝ) (1 / 2 : ℝ) _ A]
    rfl
  rw [Matrix.le_iff, hlog_cfc, hsq_cfc, ← cfc_sub (R := ℝ) _ _ A (by fun_prop)
      (ContinuousOn.log Real.continuous_cosh.continuousOn fun u _ => (Real.cosh_pos u).ne'),
    ← nonneg_iff_posSemidef]
  exact cfc_nonneg fun u _ => by
    linarith [(Real.log_le_iff_le_exp (Real.cosh_pos u)).mpr (Real.cosh_le_exp_half_sq u)]

end TraceExpResults

end Matrix
