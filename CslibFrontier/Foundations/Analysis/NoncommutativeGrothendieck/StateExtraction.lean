/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.MatrixSpectral
public import CslibFrontier.Foundations.Quantum.DensityMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Hahn–Banach state extraction duality on Hermitian matrix algebras

This module defines real-linear trace functionals on
finite-dimensional complex Hermitian matrix algebras `selfAdjoint (Matrix m m ℂ)`, establishes
Riesz trace representation and positive-semidefinite cone self-duality, and proves the Hahn–Banach
density-matrix extraction theorem (`exists_density_dominance_of_sum_sq_le`): if a real bilinear
form `W` on Hermitian matrices satisfies `|∑ k, W (A k) (B k)| ≤ C` whenever `∑ k, (A k)^2 ≤ 1`
and `∑ k, (B k)^2 ≤ 1`, then there exist density matrices `ρ` and `σ` such that
`|W A B| ≤ C * √(Re Tr(ρ A²)) * √(Re Tr(σ B²))` for all Hermitian `A, B`.

## Main definitions

* `Cslib.Analysis.Grothendieck.hermTraceFunctional`: the `ℝ`-linear functional `H ↦ Re Tr(R H)` on
  `selfAdjoint (Matrix m m ℂ)`.

## Main results

* `Cslib.Analysis.Grothendieck.exists_hermitian_trace_repr`,
  `Cslib.Analysis.Grothendieck.hermTraceFunctional_injective`,
  `Cslib.Analysis.Grothendieck.hermTraceFunctional_posSemidef_iff`: existence, uniqueness, and
  positive-semidefinite self-duality of the Hermitian trace representation.
* `Cslib.Analysis.Grothendieck.re_trace_posSemidef_mul_sq_nonneg`: nonnegativity of `Re Tr(D H²)`
  for positive semidefinite `D` and Hermitian `H`.
* `Cslib.Analysis.Grothendieck.exists_density_dominance_of_sum_sq_le`: geometric Hahn–Banach
  extraction of dominating density matrices `ρ` and `σ`.

## References

* [G. Pisier, *Grothendieck's Theorem for Noncommutative C*-Algebras, with an Appendix on
  Grothendieck's Constants*][Pisier1978] (locator not verified against primary text).
* [U. Haagerup, *The Grothendieck Inequality for Bilinear Forms on C*-Algebras*][Haagerup1985]
  (locator not verified against primary text).
* [G. Pisier, *Grothendieck's Theorem, Past and Present*][Pisier2012] (locator not verified
  against primary text).
-/

public section

namespace Cslib.Analysis.Grothendieck

open Finset Matrix Cslib.Quantum
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

section StateExtraction

private theorem conjTranspose_single_one {m : Type*} [DecidableEq m] (i j : m) :
    (Matrix.single i j (1 : ℂ))ᴴ = Matrix.single j i (1 : ℂ) := by
  ext a b
  simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]

private theorem selfAdjoint_coe_sum {m ι : Type*} (s : Finset ι)
    (f : ι → selfAdjoint (Matrix m m ℂ)) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddSubgroup.coe_add, ih]

private theorem selfAdjoint_coe_smul {m : Type*} (r : ℝ) (H : selfAdjoint (Matrix m m ℂ)) :
    (r • H).val = (r : ℂ) • H.val := by
  ext i j
  exact Complex.real_smul

/-- For positive semidefinite `D` and Hermitian `H`, `0 ≤ Re Tr(D H²)`. -/
theorem re_trace_posSemidef_mul_sq_nonneg {p : Type*} [Fintype p]
    {D : Matrix p p ℂ} (hD : D.PosSemidef) (H : selfAdjoint (Matrix p p ℂ)) :
    0 ≤ (D * (H.val * H.val)).trace.re := by
  have hH2 : (H.val * H.val).PosSemidef := by
    simpa only [show H.valᴴ = H.val from H.property] using posSemidef_conjTranspose_mul_self H.val
  exact (Complex.nonneg_iff.mp (hD.trace_mul_nonneg hH2)).1

/-- The real-linear trace functional `H ↦ Re Tr(R H)` on Hermitian matrices. -/
@[expose] def hermTraceFunctional {m : Type*} [Fintype m] (R : Matrix m m ℂ) :
    selfAdjoint (Matrix m m ℂ) →ₗ[ℝ] ℝ where
  toFun H := (R * H.val).trace.re
  map_add' H₁ H₂ := by
    rw [AddSubgroup.coe_add, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  map_smul' r H := by
    rw [selfAdjoint_coe_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul]

private noncomputable def hermReBasis {m : Type*} [DecidableEq m] (i j : m) :
    selfAdjoint (Matrix m m ℂ) :=
  ⟨((1 / 2 : ℝ) : ℂ) • (Matrix.single i j (1 : ℂ) + Matrix.single j i (1 : ℂ)), by
    rw [selfAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, conjTranspose_add, conjTranspose_single_one,
      conjTranspose_single_one, add_comm]⟩

private noncomputable def hermImBasis {m : Type*} [DecidableEq m] (i j : m) :
    selfAdjoint (Matrix m m ℂ) :=
  ⟨((1 / 2 : ℝ) : ℂ) • (Complex.I • Matrix.single i j (1 : ℂ) -
      Complex.I • Matrix.single j i (1 : ℂ)), by
    rw [selfAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_single_one, conjTranspose_single_one, Complex.star_def, Complex.conj_I,
      neg_smul, neg_smul, sub_neg_eq_add]
    congr 1; abel⟩

private theorem sum_ite_coord {m : Type*} [Fintype m] [DecidableEq m] (p q : m) (g : m → m → ℂ) :
    (∑ i : m, ∑ j : m, if i = p ∧ j = q then g i j else 0) = g p q := by
  rw [Finset.sum_eq_single p (fun i _ hip => sum_eq_zero fun j _ => by simp [hip])
    (fun h => absurd (mem_univ p) h)]
  rw [Finset.sum_eq_single q (fun j _ hjq => by simp [hjq]) (fun h => absurd (mem_univ q) h)]
  simp

private theorem herm_eq_sum_basis {m : Type*} [Fintype m] [DecidableEq m]
    (H : selfAdjoint (Matrix m m ℂ)) :
    H = ∑ i : m, ∑ j : m,
      ((H.val i j).re • hermReBasis i j + (H.val i j).im • hermImBasis i j) := by
  have hH : H.val.IsHermitian := H.property
  apply Subtype.ext; ext p q
  simp only [selfAdjoint_coe_sum, AddSubgroup.coe_add, selfAdjoint_coe_smul,
    Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, hermReBasis, hermImBasis,
    smul_eq_mul, Matrix.sub_apply, Matrix.single_apply, sum_add_distrib]
  have hre_sym : (H.val q p).re = (H.val p q).re := by
    simpa using congrArg Complex.re (hH.apply p q)
  have him_sym : (H.val q p).im = -(H.val p q).im := by
    have h := congrArg Complex.im (hH.apply p q)
    simp only [Complex.star_def, Complex.conj_im] at h; linarith
  have hsum_re : (∑ i : m, ∑ j : m,
      ((H.val i j).re : ℂ) * (((1 / 2 : ℝ) : ℂ) *
        ((if i = p ∧ j = q then (1 : ℂ) else 0) +
          (if j = p ∧ i = q then (1 : ℂ) else 0)))) = ((H.val p q).re : ℂ) := by
    have hsp (i j : m) : ((H.val i j).re : ℂ) * (((1 / 2 : ℝ) : ℂ) *
          ((if i = p ∧ j = q then (1 : ℂ) else 0) + (if j = p ∧ i = q then (1 : ℂ) else 0))) =
        (if i = p ∧ j = q then ((H.val i j).re : ℂ) * ((1 / 2 : ℝ) : ℂ) else 0) +
        (if i = q ∧ j = p then ((H.val i j).re : ℂ) * ((1 / 2 : ℝ) : ℂ) else 0) := by
      simp only [and_comm (a := i = q)]; split_ifs <;> ring
    simp_rw [hsp, sum_add_distrib, sum_ite_coord, hre_sym]; push_cast; ring
  have hsum_im : (∑ i : m, ∑ j : m,
      ((H.val i j).im : ℂ) * (((1 / 2 : ℝ) : ℂ) *
        (Complex.I * (if i = p ∧ j = q then (1 : ℂ) else 0) -
          Complex.I * (if j = p ∧ i = q then (1 : ℂ) else 0)))) =
      ((H.val p q).im : ℂ) * Complex.I := by
    have hsp (i j : m) : ((H.val i j).im : ℂ) * (((1 / 2 : ℝ) : ℂ) *
          (Complex.I * (if i = p ∧ j = q then (1 : ℂ) else 0) -
            Complex.I * (if j = p ∧ i = q then (1 : ℂ) else 0))) =
        (if i = p ∧ j = q then ((H.val i j).im : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.I else 0) -
        (if i = q ∧ j = p then ((H.val i j).im : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.I else 0) := by
      simp only [and_comm (a := i = q)]; split_ifs <;> ring
    simp_rw [hsp, sum_sub_distrib, sum_ite_coord, him_sym]; push_cast; ring
  rw [hsum_re, hsum_im, Complex.re_add_im]

/-- Every `ℝ`-linear functional on Hermitian matrices is represented by `H ↦ (R * H).trace.re`
for a Hermitian matrix `R`. -/
theorem exists_hermitian_trace_repr {m : Type*} [Fintype m]
    (φ : selfAdjoint (Matrix m m ℂ) →ₗ[ℝ] ℝ) :
    ∃ R : Matrix m m ℂ, R.IsHermitian ∧
      ∀ H : selfAdjoint (Matrix m m ℂ), φ H = (R * H.val).trace.re := by
  classical
  let R : Matrix m m ℂ :=
    Matrix.of fun q p => (φ (hermReBasis p q) : ℂ) - (φ (hermImBasis p q) : ℂ) * Complex.I
  have hR_herm : R.IsHermitian := by
    ext p q
    simp only [Matrix.conjTranspose_apply, R, Matrix.of_apply, Complex.star_def, map_sub, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, sub_neg_eq_add]
    have hre : hermReBasis p q = hermReBasis q p := Subtype.ext (by simp [hermReBasis, add_comm])
    have him : hermImBasis p q = -hermImBasis q p :=
      Subtype.ext (by simp only [hermImBasis, AddSubgroup.coe_neg, ← smul_neg, neg_sub])
    rw [hre, him, map_neg]; push_cast; ring
  refine ⟨R, hR_herm, fun H => ?_⟩
  conv_lhs => rw [herm_eq_sum_basis H]
  simp only [map_sum, map_add, map_smul, smul_eq_mul, Matrix.trace, Complex.re_sum, Matrix.diag,
    Matrix.mul_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [R, Matrix.of_apply, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

private theorem posSemidef_of_forall_trace_pureState_nonneg {m : Type*} [Fintype m]
    {R : Matrix m m ℂ} (hR : R.IsHermitian)
    (h : ∀ v : EuclideanSpace ℂ m, 0 ≤ (R * pureState v).trace.re) : R.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hR, fun x => ?_⟩
  let v : EuclideanSpace ℂ m := WithLp.toLp 2 x
  have htr : (R * pureState v).trace = star x ⬝ᵥ (R *ᵥ x) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState_apply, dotProduct, mulVec,
      Pi.star_apply, mul_sum, v]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hself : star (star x ⬝ᵥ (R *ᵥ x)) = star x ⬝ᵥ (R *ᵥ x) := by
    conv_lhs => rw [star_dotProduct, star_star, star_mulVec, hR.eq, ← dotProduct_mulVec]
  have him : (star x ⬝ᵥ (R *ᵥ x)).im = 0 := by
    have := congrArg Complex.im hself
    simp only [Complex.star_def, Complex.conj_im] at this; linarith
  exact Complex.nonneg_iff.mpr ⟨by rw [← htr]; exact h v, him.symm⟩

/-- **Uniqueness of Hermitian trace representation**: two Hermitian matrices inducing the same
`hermTraceFunctional` are equal. -/
theorem hermTraceFunctional_injective {m : Type*} [Fintype m] {R₁ R₂ : Matrix m m ℂ}
    (hR₁ : R₁.IsHermitian) (hR₂ : R₂.IsHermitian)
    (heq : hermTraceFunctional R₁ = hermTraceFunctional R₂) :
    R₁ = R₂ := by
  let D : Matrix m m ℂ := R₁ - R₂
  have hD : D.IsHermitian := hR₁.sub hR₂
  have hre0 : (D * D).trace.re = 0 := by
    have h : (R₁ * D).trace.re = (R₂ * D).trace.re := congrArg (fun f => f ⟨D, hD⟩) heq
    have hsub : (D * D).trace.re = (R₁ * D).trace.re - (R₂ * D).trace.re := by
      simp only [D, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    linarith
  have hpsd : (Dᴴ * D).PosSemidef := posSemidef_conjTranspose_mul_self D
  have htr0 : (Dᴴ * D).trace = 0 :=
    Complex.ext (by rwa [hD.eq]) (Complex.nonneg_iff.mp hpsd.trace_nonneg).2.symm
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr0)

/-- **Self-duality of the positive semidefinite cone**: a Hermitian matrix `R` is positive
semidefinite if and only if `Re Tr(R H) ≥ 0` for every positive semidefinite `H`. -/
theorem hermTraceFunctional_posSemidef_iff {m : Type*} [Fintype m] {R : Matrix m m ℂ}
    (hR : R.IsHermitian) :
    R.PosSemidef ↔ ∀ H : selfAdjoint (Matrix m m ℂ), H.val.PosSemidef →
      0 ≤ hermTraceFunctional R H :=
  ⟨fun hR_psd _ hH => (Complex.nonneg_iff.mp (hR_psd.trace_mul_nonneg hH)).1,
   fun h => posSemidef_of_forall_trace_pureState_nonneg hR fun v =>
     h ⟨pureState v, (posSemidef_pureState v).isHermitian⟩ (posSemidef_pureState v)⟩

private theorem isOpen_posDef_sub_herm {m : Type*} [Finite m] [DecidableEq m] [Nonempty m]
    (t : ℝ) :
    IsOpen {H : selfAdjoint (Matrix m m ℂ) | ((t : ℂ) • (1 : Matrix m m ℂ) - H.val).PosDef} := by
  let _ : Fintype m := Fintype.ofFinite m
  rw [Metric.isOpen_iff]
  intro H hH
  let M : Matrix m m ℂ := (t : ℂ) • (1 : Matrix m m ℂ) - H.val
  have hM : M.PosDef := hH
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty hM.isHermitian.eigenvalues
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ => hM.eigenvalues_pos i
  refine ⟨δ, hδ_pos, fun K hK => ?_⟩
  have hdist : ‖K.val - H.val‖ < δ := by simpa [Subtype.dist_eq, dist_eq_norm] using hK
  have hKH : (K.val - H.val).IsHermitian := (show K.val.IsHermitian from K.property).sub H.property
  have hM_ge : (δ : ℂ) • (1 : Matrix m m ℂ) ≤ M := by
    rw [Matrix.le_iff]
    have hsub : M - (δ : ℂ) • (1 : Matrix m m ℂ) = cfc (fun s : ℝ => s - δ) M := by
      rw [cfc_sub (f := fun s : ℝ => s) (g := fun _ : ℝ => δ)
          (hf := continuousOn_id) (hg := continuousOn_const),
        cfc_id' ℝ M (ha := hM.isHermitian.isSelfAdjoint),
        cfc_const δ M (ha := hM.isHermitian.isSelfAdjoint),
        Algebra.algebraMap_eq_smul_one]
      ext i j
      simp [Complex.real_smul]
    rw [hsub, hM.isHermitian.cfc_eq]
    simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose]
    exact (Matrix.posSemidef_diagonal_iff.mpr fun i =>
      Complex.zero_le_real.mpr (sub_nonneg.mpr (Finset.inf'_le _ (mem_univ i))))
      |>.mul_mul_conjTranspose_same _
  have hKH_lt : ((δ : ℂ) • (1 : Matrix m m ℂ) - (K.val - H.val)).PosDef := by
    have hdiff : (δ : ℂ) • (1 : Matrix m m ℂ) - (K.val - H.val) =
        cfc (fun s : ℝ => δ - s) (K.val - H.val) := by
      rw [cfc_sub (f := fun _ : ℝ => δ) (g := fun s : ℝ => s)
          (hf := continuousOn_const) (hg := continuousOn_id),
        cfc_const δ (K.val - H.val) (ha := hKH.isSelfAdjoint),
        cfc_id' ℝ (K.val - H.val) (ha := hKH.isSelfAdjoint),
        Algebra.algebraMap_eq_smul_one]
      ext i j
      simp [Complex.real_smul]
    rw [hdiff, hKH.cfc_eq]
    simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose]
    have hdiag : (diagonal (fun i => ((δ - hKH.eigenvalues i : ℝ) : ℂ))).PosDef :=
      Matrix.posDef_diagonal_iff.mpr fun i => Complex.zero_lt_real.mpr <| sub_pos.mpr <|
        (le_abs_self _).trans_lt ((abs_eigenvalues_le_opNorm hKH i).trans_lt hdist)
    refine hdiag.mul_mul_conjTranspose_same fun v₁ v₂ hv => ?_
    have h1 := congrArg (· ᵥ* star (hKH.eigenvectorUnitary : Matrix m m ℂ)) hv
    simpa only [Matrix.vecMul_vecMul, Unitary.mul_star_self_of_mem hKH.eigenvectorUnitary.property,
      Matrix.vecMul_one] using h1
  rw [Set.mem_ofPred_eq, show (t : ℂ) • (1 : Matrix m m ℂ) - K.val =
    ((δ : ℂ) • 1 - (K.val - H.val)) + (M - (δ : ℂ) • 1) by simp only [M]; abel]
  exact hKH_lt.add_posSemidef (Matrix.le_iff.mp hM_ge)

/-! ### Single-factor helpers for Hahn–Banach state extraction -/

private theorem nonneg_and_rescale_sum_sq {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
    {r : ℕ} (A : Fin r → selfAdjoint (Matrix p p ℂ)) {t ε : ℝ} (hε : 0 < ε)
    (ht : ∑ k : Fin r, (A k).val * (A k).val ≤ (t : ℂ) • 1) :
    0 ≤ t ∧ ∑ k : Fin r, ((√(t + ε))⁻¹ • A k).val * ((√(t + ε))⁻¹ • A k).val ≤ 1 := by
  have ht_nn : 0 ≤ t := by
    have h0 : (0 : Matrix p p ℂ) ≤ ∑ k : Fin r, (A k).val * (A k).val :=
      Matrix.nonneg_iff_posSemidef.mpr <| Matrix.posSemidef_sum univ fun k _ => by
        simpa only [show (A k).valᴴ = (A k).val from (A k).property] using
          posSemidef_conjTranspose_mul_self (A k).val
    have htr := (Matrix.le_iff.mp (h0.trans ht)).trace_nonneg
    rw [sub_zero, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Complex.nonneg_iff] at htr
    exact nonneg_of_mul_nonneg_left (by simpa using htr.1) (by positivity)
  refine ⟨ht_nn, ?_⟩
  have hrew : ∑ k : Fin r, ((√(t + ε))⁻¹ • A k).val * ((√(t + ε))⁻¹ • A k).val =
      (((t + ε)⁻¹ : ℝ) : ℂ) • ∑ k : Fin r, (A k).val * (A k).val := by
    rw [smul_sum]; refine sum_congr rfl fun k _ => ?_
    rw [selfAdjoint_coe_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      ← sq, inv_pow, Real.sq_sqrt (by linarith)]
  have hle : ∑ k : Fin r, (A k).val * (A k).val ≤ ((t + ε : ℝ) : ℂ) • (1 : Matrix p p ℂ) :=
    ht.trans <| Matrix.le_iff.mpr <| by
      rw [← sub_smul, ← Complex.ofReal_sub, show t + ε - t = ε by ring]
      exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hε.le)
  have hpsd := (Matrix.le_iff.mp hle).smul (a := (((t + ε)⁻¹ : ℝ) : ℂ))
    (Complex.zero_le_real.mpr (by positivity))
  have hinv : (((t + ε)⁻¹ : ℝ) : ℂ) * ((t + ε : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith), Complex.ofReal_one]
  rw [smul_sub, smul_smul, hinv, one_smul] at hpsd
  rwa [hrew, Matrix.le_iff]

private theorem posDef_convex_step {p : Type*} [DecidableEq p]
    {H₁ H₂ : selfAdjoint (Matrix p p ℂ)} {a₁ a₂ u v : ℝ}
    (ha₁ : ((a₁ : ℂ) • (1 : Matrix p p ℂ) - H₁.val).PosDef)
    (ha₂ : ((a₂ : ℂ) • (1 : Matrix p p ℂ) - H₂.val).PosDef)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    (((u * a₁ + v * a₂ : ℝ) : ℂ) • (1 : Matrix p p ℂ) - (u • H₁ + v • H₂).val).PosDef := by
  have heq : ((u * a₁ + v * a₂ : ℝ) : ℂ) • (1 : Matrix p p ℂ) - (u • H₁ + v • H₂).val =
      ((u : ℂ) • ((a₁ : ℂ) • 1 - H₁.val)) + ((v : ℂ) • ((a₂ : ℂ) • 1 - H₂.val)) := by
    rw [AddSubgroup.coe_add, selfAdjoint_coe_smul, selfAdjoint_coe_smul]
    push_cast; simp only [add_smul, smul_sub, smul_smul]; abel
  rw [heq]
  rcases eq_or_lt_of_le hu with rfl | hu'
  · rw [show v = 1 by linarith]; simpa using ha₂
  · rcases eq_or_lt_of_le hv with rfl | hv'
    · rw [show u = 1 by linarith]; simpa using ha₁
    · exact (ha₁.smul (Complex.zero_lt_real.mpr hu')).add (ha₂.smul (Complex.zero_lt_real.mpr hv'))

private theorem isDensityMatrix_traceInv_smul {p : Type*} [Fintype p] {R : Matrix p p ℂ}
    (hR : R.PosSemidef) (hpos : 0 < R.trace.re) :
    IsDensityMatrix (((R.trace.re⁻¹ : ℝ) : ℂ) • R) := by
  refine ⟨hR.smul (Complex.zero_le_real.mpr (by positivity)), ?_⟩
  set r : ℝ := R.trace.re
  have htr : R.trace = (r : ℂ) :=
    Complex.ext rfl (by simp [(Complex.nonneg_iff.mp hR.trace_nonneg).2.symm])
  rw [Matrix.trace_smul, smul_eq_mul, htr, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne',
    Complex.ofReal_one]

private theorem posSemidef_of_neg_ray_bound {p : Type*} [Fintype p] {R : Matrix p p ℂ} {u : ℝ}
    (hR : R.IsHermitian)
    (hbound : ∀ (P : selfAdjoint (Matrix p p ℂ)) (lam : ℝ), P.val.PosSemidef → 0 < lam →
      (R * (-(lam • P)).val).trace.re < u) :
    R.PosSemidef := by
  refine posSemidef_of_forall_trace_pureState_nonneg hR fun v => ?_
  by_contra hlt; push Not at hlt
  let P : selfAdjoint (Matrix p p ℂ) := ⟨pureState v, (posSemidef_pureState v).isHermitian⟩
  let lam : ℝ := (|u| + 1) / (-(R * pureState v).trace.re)
  have hlt_u := hbound P lam (posSemidef_pureState v) (div_pos (by positivity) (by linarith))
  have hval : (R * (-(lam • P)).val).trace.re = |u| + 1 := by
    rw [AddSubgroup.coe_neg, selfAdjoint_coe_smul, Matrix.mul_neg, Matrix.mul_smul,
      Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul, Complex.neg_re, Complex.re_ofReal_mul]
    dsimp only [P, lam]; field_simp [hlt.ne]
  linarith [le_abs_self u]

private theorem mul_sqrt_bound_of_scaled {w C a b : ℝ} (hC : 0 ≤ C)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hscaled : ∀ lam : ℝ, 0 < lam → w ≤ (C / 2) * (lam ^ 2 * a + lam⁻¹ ^ 2 * b)) :
    w ≤ C * √a * √b := by
  have hzero {x : ℝ} (hx : 0 ≤ x)
      (h : ∀ t : ℝ, 0 < t → w ≤ (C / 2) * (t * x)) : w ≤ 0 := by
    by_contra hpos; push Not at hpos
    have hbd := h (w / (C * x + 1)) (by positivity)
    have hlt : (C / 2) * (w / (C * x + 1) * x) < w := by
      rw [show (C / 2) * (w / (C * x + 1) * x) = w * (C * x / (2 * (C * x + 1))) by
        field_simp [show C * x + 1 ≠ 0 by positivity]]
      exact mul_lt_of_lt_one_right hpos ((div_lt_one (by positivity)).mpr (by nlinarith))
    linarith
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa using hzero hb fun t ht => by
      simpa [inv_pow, Real.sq_sqrt ht.le] using hscaled (√t)⁻¹ (by positivity)
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simpa using hzero ha fun t ht => by
        simpa [Real.sq_sqrt ht.le] using hscaled (√t) (Real.sqrt_pos.mpr ht)
    · have hbd := hscaled √(√b / √a) (by positivity)
      have hna : √a ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
      have hnb : √b ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
      rw [Real.sq_sqrt (by positivity), inv_pow, Real.sq_sqrt (by positivity), inv_div] at hbd
      have h1 : √b / √a * a = √a * √b := by
        rw [div_mul_eq_mul_div, div_eq_iff hna]; linear_combination -√b * Real.mul_self_sqrt ha
      have h2 : √a / √b * b = √a * √b := by
        rw [div_mul_eq_mul_div, div_eq_iff hnb]; linear_combination -√a * Real.mul_self_sqrt hb
      rw [h1, h2] at hbd; linarith

private theorem herm_unit_scale {p : Type*} [Fintype p] [DecidableEq p]
    (H : selfAdjoint (Matrix p p ℂ)) :
    0 < (‖H.val‖ + 1)⁻¹ ∧ ((‖H.val‖ + 1)⁻¹ • H).val * ((‖H.val‖ + 1)⁻¹ • H).val ≤ 1 := by
  have hs : 0 < (‖H.val‖ + 1)⁻¹ := inv_pos.mpr (by positivity)
  refine ⟨hs, hermitian_sq_le_one_of_norm_le_one ((‖H.val‖ + 1)⁻¹ • H).property ?_⟩
  rw [selfAdjoint_coe_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  exact inv_mul_le_one_of_le₀ (by linarith) (by positivity)

private def hermSq {p : Type*} [Fintype p] (A : selfAdjoint (Matrix p p ℂ)) :
    selfAdjoint (Matrix p p ℂ) :=
  ⟨A.val * A.val, by
    rw [selfAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_mul,
      show A.valᴴ = A.val from A.property]⟩

private theorem convex_proj_hermSq {E p : Type*} [AddCommGroup E] [Module ℝ E] [Fintype p]
    {ι : Type*} (S' : Finset ι) (w : ι → ℝ) (z : ι → E) {x : E}
    (hw0 : ∀ i ∈ S', 0 ≤ w i) (hw1 : ∑ i ∈ S', w i = 1) (hx : S'.centerMass w z = x)
    (proj : E →ₗ[ℝ] selfAdjoint (Matrix p p ℂ))
    (C₀ : Fin S'.card → selfAdjoint (Matrix p p ℂ))
    (hcz : ∀ k, proj (z (S'.equivFin.symm k).val) = hermSq (C₀ k)) :
    ∑ k : Fin S'.card,
      (√(w (S'.equivFin.symm k).val) • C₀ k).val * (√(w (S'.equivFin.symm k).val) • C₀ k).val =
        (proj x).val := by
  have hp : proj x = ∑ i ∈ S', w i • proj (z i) := by
    simpa [Finset.centerMass, hw1, map_sum] using congrArg proj hx.symm
  rw [hp, selfAdjoint_coe_sum, ← Finset.sum_coe_sort S']
  refine Fintype.sum_equiv S'.equivFin.symm _ _ fun k => ?_
  rw [selfAdjoint_coe_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hw0 _ (S'.equivFin.symm k).property), hcz k, selfAdjoint_coe_smul]
  rfl

private theorem posDef_sub_neg_smul {p : Type*} [DecidableEq p] {c lam : ℝ}
    (hc : 0 < c) (P : selfAdjoint (Matrix p p ℂ)) (hP : P.val.PosSemidef) (hlam : 0 ≤ lam) :
    (((c : ℝ) : ℂ) • (1 : Matrix p p ℂ) - (-(lam • P)).val).PosDef := by
  rw [AddSubgroup.coe_neg, selfAdjoint_coe_smul, sub_neg_eq_add]
  exact (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hc)).add_posSemidef
    (hP.smul (Complex.zero_le_real.mpr hlam))

private theorem posDef_shift_one {p : Type*} [DecidableEq p] (c : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    (((c + δ : ℝ) : ℂ) • (1 : Matrix p p ℂ) -
      (c • (⟨1, Matrix.isHermitian_one⟩ : selfAdjoint (Matrix p p ℂ))).val).PosDef := by
  rw [selfAdjoint_coe_smul, ← sub_smul, ← Complex.ofReal_sub, add_sub_cancel_left]
  exact Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hδ)

private theorem posSemidef_eq_zero_of_trace_re_zero {p : Type*} [Fintype p]
    {M : Matrix p p ℂ} (hM : M.PosSemidef) (hM0 : M.trace.re = 0) : M = 0 := by
  classical
  simpa using (hM.trace_mul_eq_zero_iff Matrix.PosSemidef.one).mp <| by
    simpa using Complex.ext hM0 (Complex.nonneg_iff.mp hM.trace_nonneg).2.symm

private theorem trace_smul_sq_re {p : Type*} [Fintype p] (D : Matrix p p ℂ)
    (H : selfAdjoint (Matrix p p ℂ)) (s : ℝ) :
    (D * ((s • H).val * (s • H).val)).trace.re = s ^ 2 * (D * (H.val * H.val)).trace.re := by
  rw [selfAdjoint_coe_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    smul_smul, ← Complex.ofReal_mul, ← sq, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private theorem pos_and_hom_of_sum_sq_le [Nonempty m] [Nonempty n]
    (W : selfAdjoint (Matrix m m ℂ) →ₗ[ℝ] selfAdjoint (Matrix n n ℂ) →ₗ[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hW0 : ¬ ∀ A B, W A B = 0)
    (hsum : ∀ (r : ℕ) (A : Fin r → selfAdjoint (Matrix m m ℂ))
        (B : Fin r → selfAdjoint (Matrix n n ℂ)),
      (∑ k : Fin r, (A k).val * (A k).val) ≤ 1 →
      (∑ k : Fin r, (B k).val * (B k).val) ≤ 1 →
      |∑ k : Fin r, W (A k) (B k)| ≤ C) :
    0 < C ∧ ∀ (r : ℕ) (A : Fin r → selfAdjoint (Matrix m m ℂ))
      (B : Fin r → selfAdjoint (Matrix n n ℂ)) (t₁ t₂ : ℝ),
      (∑ k : Fin r, (A k).val * (A k).val) ≤ (t₁ : ℂ) • 1 →
      (∑ k : Fin r, (B k).val * (B k).val) ≤ (t₂ : ℂ) • 1 →
      ∑ k : Fin r, W (A k) (B k) ≤ (C / 2) * (t₁ + t₂) := by
  have hC_pos : 0 < C := hC.lt_of_ne' fun h0 => hW0 fun A B => by
    subst h0
    have h := hsum 1 (fun _ => (‖A.val‖ + 1)⁻¹ • A) (fun _ => (‖B.val‖ + 1)⁻¹ • B)
      (by rw [Finset.univ_unique, Finset.sum_singleton]; exact (herm_unit_scale A).2)
      (by rw [Finset.univ_unique, Finset.sum_singleton]; exact (herm_unit_scale B).2)
    rw [Finset.univ_unique, Finset.sum_singleton, map_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul,
      smul_eq_mul, abs_nonpos_iff, mul_eq_zero, mul_eq_zero] at h
    exact (h.resolve_left (herm_unit_scale B).1.ne').resolve_left (herm_unit_scale A).1.ne'
  refine ⟨hC_pos, fun r A B t₁ t₂ ht₁ ht₂ => ?_⟩
  suffices h_eps : ∀ ε : ℝ, 0 < ε → ∑ k : Fin r, W (A k) (B k) ≤ (C / 2) * (t₁ + t₂ + 2 * ε) by
    by_contra hlt; push Not at hlt
    have hbd := h_eps ((∑ k, W (A k) (B k) - (C / 2) * (t₁ + t₂)) / (2 * C))
      (div_pos (sub_pos.mpr hlt) (by positivity))
    have hc : (C / 2) * (2 * ((∑ k, W (A k) (B k) - (C / 2) * (t₁ + t₂)) / (2 * C))) =
        (∑ k, W (A k) (B k) - (C / 2) * (t₁ + t₂)) / 2 := by field_simp [hC_pos.ne']
    linarith
  intro ε hε
  obtain ⟨ht₁_nn, hA'⟩ := nonneg_and_rescale_sum_sq A hε ht₁
  obtain ⟨ht₂_nn, hB'⟩ := nonneg_and_rescale_sum_sq B hε ht₂
  set u₁ := √(t₁ + ε); set u₂ := √(t₂ + ε)
  have hu : 0 < u₁ ∧ 0 < u₂ := ⟨Real.sqrt_pos.mpr (by linarith), Real.sqrt_pos.mpr (by linarith)⟩
  have hbd := (le_abs_self _).trans (hsum r (fun k => u₁⁻¹ • A k) (fun k => u₂⁻¹ • B k) hA' hB')
  have hsc : ∑ k : Fin r, W (u₁⁻¹ • A k) (u₂⁻¹ • B k) = (u₁⁻¹ * u₂⁻¹) * ∑ k, W (A k) (B k) := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by simp [smul_eq_mul]; ring
  rw [hsc] at hbd
  have hmul : ∑ k, W (A k) (B k) ≤ u₁ * u₂ * C := by
    have := mul_le_mul_of_nonneg_left hbd (mul_pos hu.1 hu.2).le
    rwa [← mul_assoc, show u₁ * u₂ * (u₁⁻¹ * u₂⁻¹) = 1 by field_simp [hu.1.ne', hu.2.ne'],
      one_mul] at this
  have ham : u₁ * u₂ ≤ (t₁ + t₂ + 2 * ε) / 2 := by
    nlinarith [sq_nonneg (u₁ - u₂), Real.sq_sqrt (show 0 ≤ t₁ + ε by linarith),
      Real.sq_sqrt (show 0 ≤ t₂ + ε by linarith)]
  exact hmul.trans ((mul_le_mul_of_nonneg_right ham hC).trans_eq (by ring))

private theorem exists_separating_trace_pair [Nonempty m] [Nonempty n]
    (W : selfAdjoint (Matrix m m ℂ) →ₗ[ℝ] selfAdjoint (Matrix n n ℂ) →ₗ[ℝ] ℝ)
    {C : ℝ} (hC_pos : 0 < C)
    (hhom : ∀ (r : ℕ) (A : Fin r → selfAdjoint (Matrix m m ℂ))
        (B : Fin r → selfAdjoint (Matrix n n ℂ)) (t₁ t₂ : ℝ),
      (∑ k : Fin r, (A k).val * (A k).val) ≤ (t₁ : ℂ) • 1 →
      (∑ k : Fin r, (B k).val * (B k).val) ≤ (t₂ : ℂ) • 1 →
      ∑ k : Fin r, W (A k) (B k) ≤ (C / 2) * (t₁ + t₂)) :
    ∃ (R : Matrix m m ℂ) (S : Matrix n n ℂ) (u : ℝ),
      R.IsHermitian ∧ S.IsHermitian ∧
      (∀ (H : selfAdjoint (Matrix m m ℂ)) (K : selfAdjoint (Matrix n n ℂ)) (t₁ t₂ : ℝ),
        ((t₁ : ℂ) • (1 : Matrix m m ℂ) - H.val).PosDef →
        ((t₂ : ℂ) • (1 : Matrix n n ℂ) - K.val).PosDef →
        t₁ + t₂ < 2 / C → (R * H.val).trace.re + (S * K.val).trace.re < u) ∧
      (∀ A B, 1 ≤ W A B →
        u ≤ (R * (A.val * A.val)).trace.re + (S * (B.val * B.val)).trace.re) := by
  let E := selfAdjoint (Matrix m m ℂ) × selfAdjoint (Matrix n n ℂ)
  let s : Set E := {p | ∃ t₁ t₂ : ℝ, ((t₁ : ℂ) • (1 : Matrix m m ℂ) - p.1.val).PosDef ∧
    ((t₂ : ℂ) • (1 : Matrix n n ℂ) - p.2.val).PosDef ∧ t₁ + t₂ < 2 / C}
  let gen : Set E := {p | ∃ A B, 1 ≤ W A B ∧ p = (hermSq A, hermSq B)}
  have hs_conv : Convex ℝ s := by
    rintro ⟨H₁, K₁⟩ ⟨a₁, b₁, ha₁, hb₁, hab₁⟩ ⟨H₂, K₂⟩ ⟨a₂, b₂, ha₂, hb₂, hab₂⟩ u v hu hv huv
    refine ⟨u * a₁ + v * a₂, u * b₁ + v * b₂, posDef_convex_step ha₁ ha₂ hu hv huv,
      posDef_convex_step hb₁ hb₂ hu hv huv, ?_⟩
    have hsum : u * (2 / C) + v * (2 / C) = 2 / C := by rw [← add_mul, huv, one_mul]
    rcases eq_or_lt_of_le hu with rfl | hu'
    · rw [show v = 1 by linarith]
      linarith
    · linarith [mul_lt_mul_of_pos_left hab₁ hu', mul_le_mul_of_nonneg_left hab₂.le hv]
  have hs_open : IsOpen s := by
    refine isOpen_iff_mem_nhds.mpr fun ⟨H, K⟩ ⟨t₁, t₂, h₁, h₂, ht⟩ => ?_
    refine Filter.mem_of_superset
      (prod_mem_nhds ((isOpen_posDef_sub_herm t₁).mem_nhds h₁)
        ((isOpen_posDef_sub_herm t₂).mem_nhds h₂)) ?_
    rintro ⟨H', K'⟩ ⟨h₁', h₂'⟩
    exact ⟨t₁, t₂, h₁', h₂', ht⟩
  have hdisj : Disjoint s (convexHull ℝ gen) := by
    rw [Set.disjoint_left]
    rintro p ⟨t₁, t₂, ht₁, ht₂, hsumt⟩ hpt
    rcases _root_.convexHull_eq _ |>.subset hpt with ⟨ι', S', w, z, hw0, hw1, hz, hpz⟩
    let e := S'.equivFin
    have hsp (k : Fin S'.card) :=
      Classical.choose_spec (Classical.choose_spec (hz _ (e.symm k).property))
    let A₀ (k : Fin S'.card) := Classical.choose (hz _ (e.symm k).property)
    let B₀ (k : Fin S'.card) := Classical.choose (Classical.choose_spec (hz _ (e.symm k).property))
    let A (k : Fin S'.card) := √(w (e.symm k).val) • A₀ k
    let B (k : Fin S'.card) := √(w (e.symm k).val) • B₀ k
    have hWge : 1 ≤ ∑ k : Fin S'.card, W (A k) (B k) := by
      have hw1' : (∑ k : Fin S'.card, w (e.symm k).val) = 1 :=
        (Fintype.sum_equiv e.symm _ (fun x : S' => w x.val) fun _ => rfl).trans
          ((Finset.sum_attach S' w).trans hw1)
      rw [← hw1']
      refine sum_le_sum fun k _ => ?_
      have hwn : 0 ≤ w (e.symm k).val := hw0 _ (e.symm k).property
      simp only [A, B, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc,
        Real.mul_self_sqrt hwn]
      exact le_mul_of_one_le_right hwn (hsp k).1
    have hbd := hhom S'.card A B t₁ t₂
      (by
        rw [convex_proj_hermSq S' w z hw0 hw1 hpz (LinearMap.fst ℝ _ _) A₀
          fun k => congrArg Prod.fst (hsp k).2, Matrix.le_iff]
        exact ht₁.posSemidef)
      (by
        rw [convex_proj_hermSq S' w z hw0 hw1 hpz (LinearMap.snd ℝ _ _) B₀
          fun k => congrArg Prod.snd (hsp k).2, Matrix.le_iff]
        exact ht₂.posSemidef)
    have hlt := mul_lt_mul_of_pos_left hsumt (show (0 : ℝ) < C / 2 by positivity)
    rw [show (C / 2) * (2 / C) = 1 by field_simp [hC_pos.ne']] at hlt
    linarith
  obtain ⟨f, u, hfs, hft⟩ :=
    geometric_hahn_banach_open hs_conv hs_open (convex_convexHull ℝ gen) hdisj
  obtain ⟨R, hRh, hRe⟩ := exists_hermitian_trace_repr (f.toLinearMap.comp (LinearMap.inl ℝ _ _))
  obtain ⟨S, hSh, hSe⟩ := exists_hermitian_trace_repr (f.toLinearMap.comp (LinearMap.inr ℝ _ _))
  have hfe (H) (K) : f (H, K) = (R * H.val).trace.re + (S * K.val).trace.re := by
    rw [show (H, K) = (H, 0) + (0, K) by ext <;> simp, map_add, ← hRe H, ← hSe K]
    rfl
  exact ⟨R, S, u, hRh, hSh,
    fun H K t₁ t₂ h₁ h₂ ht => hfe H K ▸ hfs (H, K) ⟨t₁, t₂, h₁, h₂, ht⟩,
    fun A B hW => hfe (hermSq A) (hermSq B) ▸ hft _ (subset_convexHull ℝ gen ⟨A, B, hW, rfl⟩)⟩

private theorem normalize_separating_pair
    {R : Matrix m m ℂ} {S : Matrix n n ℂ} {C u : ℝ}
    (hC_pos : 0 < C) (hRh : R.IsHermitian) (hSh : S.IsHermitian)
    (hfs : ∀ (H : selfAdjoint (Matrix m m ℂ)) (K : selfAdjoint (Matrix n n ℂ)) (t₁ t₂ : ℝ),
      ((t₁ : ℂ) • (1 : Matrix m m ℂ) - H.val).PosDef →
      ((t₂ : ℂ) • (1 : Matrix n n ℂ) - K.val).PosDef →
      t₁ + t₂ < 2 / C → (R * H.val).trace.re + (S * K.val).trace.re < u)
    (hex : ∃ (A : selfAdjoint (Matrix m m ℂ)) (B : selfAdjoint (Matrix n n ℂ)),
      u ≤ (R * (A.val * A.val)).trace.re + (S * (B.val * B.val)).trace.re) :
    0 < u ∧ 0 < R.trace.re ∧ R.trace.re = S.trace.re ∧ R.trace.re ≤ (C / 2) * u ∧
      IsDensityMatrix (((R.trace.re⁻¹ : ℝ) : ℂ) • R) ∧
      IsDensityMatrix (((S.trace.re⁻¹ : ℝ) : ℂ) • S) := by
  have hc : 0 < 1 / (2 * C) := by positivity
  have hhalf_lt : 1 / (2 * C) + 1 / (2 * C) < 2 / C := by
    have heq : 1 / (2 * C) + 1 / (2 * C) = 1 / C := by
      field_simp [hC_pos.ne']
      ring
    rw [heq]
    exact div_lt_div_of_pos_right one_lt_two hC_pos
  have h0m : (((1 / (2 * C) : ℝ) : ℂ) • (1 : Matrix m m ℂ) -
      (0 : selfAdjoint (Matrix m m ℂ)).val).PosDef := by
    rw [AddSubgroup.coe_zero, sub_zero]
    exact Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hc)
  have h0n : (((1 / (2 * C) : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
      (0 : selfAdjoint (Matrix n n ℂ)).val).PosDef := by
    rw [AddSubgroup.coe_zero, sub_zero]
    exact Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hc)
  have hu_pos : 0 < u := by
    simpa only [AddSubgroup.coe_zero, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re,
      add_zero] using hfs 0 0 _ _ h0m h0n hhalf_lt
  have hR_psd : R.PosSemidef := posSemidef_of_neg_ray_bound hRh fun P lam hP hlam => by
    simpa only [AddSubgroup.coe_zero, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re,
      add_zero] using hfs (-(lam • P)) 0 _ _ (posDef_sub_neg_smul hc P hP hlam.le) h0n hhalf_lt
  have hS_psd : S.PosSemidef := posSemidef_of_neg_ray_bound hSh fun P lam hP hlam => by
    simpa only [AddSubgroup.coe_zero, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re,
      zero_add] using hfs 0 (-(lam • P)) _ _ h0m (posDef_sub_neg_smul hc P hP hlam.le) hhalf_lt
  have htr_bd (a b : ℝ) (hab : a + b < 2 / C) : a * R.trace.re + b * S.trace.re ≤ u := by
    set δ := (2 / C - (a + b)) / 4
    have hδ : 0 < δ := div_pos (sub_pos.mpr hab) (by norm_num)
    have h := (hfs (a • ⟨1, Matrix.isHermitian_one⟩) (b • ⟨1, Matrix.isHermitian_one⟩)
      (a + δ) (b + δ) (posDef_shift_one a hδ) (posDef_shift_one b hδ) (by dsimp [δ]; linarith)).le
    rwa [selfAdjoint_coe_smul, selfAdjoint_coe_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h
  have htr_eq : R.trace.re = S.trace.re := by
    by_contra hne
    have hd : R.trace.re - S.trace.re ≠ 0 := sub_ne_zero.mpr hne
    have h := htr_bd ((|u| + 1) / (R.trace.re - S.trace.re))
      (-((|u| + 1) / (R.trace.re - S.trace.re))) (by rw [add_neg_cancel]; positivity)
    have hc' : (|u| + 1) / (R.trace.re - S.trace.re) * R.trace.re +
        -((|u| + 1) / (R.trace.re - S.trace.re)) * S.trace.re = |u| + 1 := by
      field_simp [hd]
      ring
    linarith [le_abs_self u]
  have hR_pos : 0 < R.trace.re :=
    ((Complex.nonneg_iff.mp hR_psd.trace_nonneg).1).lt_of_ne' fun h0 => by
      obtain ⟨A, B, hle⟩ := hex
      simp only [posSemidef_eq_zero_of_trace_re_zero hR_psd h0,
        posSemidef_eq_zero_of_trace_re_zero hS_psd (htr_eq.symm.trans h0), Matrix.zero_mul,
        Matrix.trace_zero, Complex.zero_re, add_zero] at hle
      linarith
  have htr_le : R.trace.re ≤ (C / 2) * u := by
    have h2C : (2 / C) * R.trace.re ≤ u := by
      by_contra hlt
      push Not at hlt
      set ε := ((2 / C) * R.trace.re - u) / (2 * R.trace.re)
      have hε : 0 < ε := div_pos (by linarith) (by positivity)
      have h := htr_bd (2 / C - ε) 0 (by linarith)
      have hc' : (2 / C - ε) * R.trace.re =
          (2 / C) * R.trace.re - ((2 / C) * R.trace.re - u) / 2 := by
        dsimp [ε]
        field_simp [hR_pos.ne']
      linarith
    simpa [← mul_assoc, show (C / 2) * (2 / C) = 1 by field_simp [hC_pos.ne']] using
      mul_le_mul_of_nonneg_left h2C (show (0 : ℝ) ≤ C / 2 by positivity)
  exact ⟨hu_pos, hR_pos, htr_eq, htr_le, isDensityMatrix_traceInv_smul hR_psd hR_pos,
    isDensityMatrix_traceInv_smul hS_psd (htr_eq ▸ hR_pos)⟩

omit [DecidableEq m] [DecidableEq n] in
private theorem abs_bilin_le_add_of_separating_pair
    (W : selfAdjoint (Matrix m m ℂ) →ₗ[ℝ] selfAdjoint (Matrix n n ℂ) →ₗ[ℝ] ℝ)
    {C u : ℝ} {R : Matrix m m ℂ} {S : Matrix n n ℂ}
    (hu_pos : 0 < u) (hR_pos : 0 < R.trace.re) (htr_eq : R.trace.re = S.trace.re)
    (htr_le : R.trace.re ≤ (C / 2) * u)
    (hρ : IsDensityMatrix (((R.trace.re⁻¹ : ℝ) : ℂ) • R))
    (hσ : IsDensityMatrix (((S.trace.re⁻¹ : ℝ) : ℂ) • S))
    (hft : ∀ A B, 1 ≤ W A B →
      u ≤ (R * (A.val * A.val)).trace.re + (S * (B.val * B.val)).trace.re)
    (A : selfAdjoint (Matrix m m ℂ)) (B : selfAdjoint (Matrix n n ℂ)) :
    |W A B| ≤ (C / 2) *
      (((((R.trace.re⁻¹ : ℝ) : ℂ) • R) * (A.val * A.val)).trace.re +
        ((((S.trace.re⁻¹ : ℝ) : ℂ) • S) * (B.val * B.val)).trace.re) := by
  set ρ : Matrix m m ℂ := ((R.trace.re⁻¹ : ℝ) : ℂ) • R
  set σ : Matrix n n ℂ := ((S.trace.re⁻¹ : ℝ) : ℂ) • S
  have hnnA := re_trace_posSemidef_mul_sq_nonneg hρ.posSemidef A
  have hnnB := re_trace_posSemidef_mul_sq_nonneg hσ.posSemidef B
  have hC_nn : 0 ≤ C := by nlinarith
  by_cases hWab : W A B = 0
  · rw [hWab, abs_zero]
    positivity
  have hpos : 0 < |W A B| := abs_pos.mpr hWab
  let sgn : ℝ := if 0 ≤ W A B then 1 else -1
  have hsgn : sgn ^ 2 = 1 ∧ sgn * W A B = |W A B| := by
    dsimp [sgn]
    split_ifs with h
    · exact ⟨by norm_num, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨by norm_num, by rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]⟩
  have hge := hft ((sgn * √(|W A B|⁻¹)) • A) (√(|W A B|⁻¹) • B) <| by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [show √(|W A B|⁻¹) * (sgn * √(|W A B|⁻¹) * W A B) =
      (sgn * W A B) * (√(|W A B|⁻¹) * √(|W A B|⁻¹)) by ring,
      hsgn.2, Real.mul_self_sqrt (by positivity), mul_inv_cancel₀ hpos.ne']
  rw [trace_smul_sq_re, trace_smul_sq_re, mul_pow, hsgn.1, one_mul,
    Real.sq_sqrt (by positivity)] at hge
  have hRρ : (R * (A.val * A.val)).trace.re = R.trace.re * (ρ * (A.val * A.val)).trace.re := by
    simp [ρ, Matrix.trace_smul, mul_inv_cancel_left₀ hR_pos.ne']
  have hSσ : (S * (B.val * B.val)).trace.re = R.trace.re * (σ * (B.val * B.val)).trace.re := by
    simp [σ, ← htr_eq, Matrix.trace_smul, mul_inv_cancel_left₀ hR_pos.ne']
  have hge2 : u * 1 ≤ u * (|W A B|⁻¹ * (C / 2) *
      ((ρ * (A.val * A.val)).trace.re + (σ * (B.val * B.val)).trace.re)) :=
    calc u * 1 ≤ |W A B|⁻¹ * R.trace.re *
          ((ρ * (A.val * A.val)).trace.re + (σ * (B.val * B.val)).trace.re) := by
          rw [hRρ, hSσ] at hge
          linarith
      _ ≤ |W A B|⁻¹ * ((C / 2) * u) *
          ((ρ * (A.val * A.val)).trace.re + (σ * (B.val * B.val)).trace.re) := by gcongr
      _ = _ := by ring
  have h1 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hge2 hu_pos) hpos.le
  simpa [← mul_assoc, mul_inv_cancel₀ hpos.ne'] using h1

/-- **Hahn–Banach state extraction duality** for Hermitian matrix bilinear forms: if every finite
family of Hermitian matrices `(A_k, B_k)` with `∑ A_k^2 ≤ 1` and `∑ B_k^2 ≤ 1` satisfies
`|∑ W(A_k, B_k)| ≤ C`, then there exist density matrices `ρ, σ` such that
`|W(A, B)| ≤ C * √(Re Tr(ρ A²)) * √(Re Tr(σ B²))` for all Hermitian `A, B`. -/
theorem exists_density_dominance_of_sum_sq_le [Nonempty m] [Nonempty n]
    (W : selfAdjoint (Matrix m m ℂ) →ₗ[ℝ] selfAdjoint (Matrix n n ℂ) →ₗ[ℝ] ℝ)
    {C : ℝ}
    (hsum : ∀ (r : ℕ) (A : Fin r → selfAdjoint (Matrix m m ℂ))
        (B : Fin r → selfAdjoint (Matrix n n ℂ)),
      (∑ k : Fin r, (A k).val * (A k).val) ≤ 1 →
      (∑ k : Fin r, (B k).val * (B k).val) ≤ 1 →
      |∑ k : Fin r, W (A k) (B k)| ≤ C) :
    ∃ (ρ : Matrix m m ℂ) (σ : Matrix n n ℂ),
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧
      ∀ (A : selfAdjoint (Matrix m m ℂ)) (B : selfAdjoint (Matrix n n ℂ)),
        |W A B| ≤ C * √((ρ * (A.val * A.val)).trace.re) * √((σ * (B.val * B.val)).trace.re) := by
  have hC : 0 ≤ C := by
    have h0 := hsum 0 Fin.elim0 Fin.elim0
      (by simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
        Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one : (1 : Matrix m m ℂ).PosSemidef))
      (by simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
        Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one : (1 : Matrix n n ℂ).PosSemidef))
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, abs_zero] using h0
  by_cases hW0 : ∀ A B, W A B = 0
  · refine ⟨(Fintype.card m : ℂ)⁻¹ • 1, (Fintype.card n : ℂ)⁻¹ • 1,
      isDensityMatrix_invCard_smul_one, isDensityMatrix_invCard_smul_one, fun A B => ?_⟩
    rw [hW0 A B, abs_zero]
    positivity
  obtain ⟨hC_pos, hhom⟩ := pos_and_hom_of_sum_sq_le W hC hW0 hsum
  obtain ⟨R, S, u, hRh, hSh, hfs, hft⟩ := exists_separating_trace_pair W hC_pos hhom
  obtain ⟨A₀, B₀, hW₀⟩ : ∃ A B, W A B ≠ 0 := by
    push Not at hW0
    exact hW0
  obtain ⟨hu_pos, hR_pos, htr_eq, htr_le, hρ, hσ⟩ :=
    normalize_separating_pair hC_pos hRh hSh hfs ⟨(W A₀ B₀)⁻¹ • A₀, B₀, hft _ _ <| by
      simp [smul_eq_mul, inv_mul_cancel₀ hW₀]⟩
  refine ⟨((R.trace.re⁻¹ : ℝ) : ℂ) • R, ((S.trace.re⁻¹ : ℝ) : ℂ) • S, hρ, hσ,
    fun A B => mul_sqrt_bound_of_scaled hC
      (re_trace_posSemidef_mul_sq_nonneg hρ.posSemidef A)
      (re_trace_posSemidef_mul_sq_nonneg hσ.posSemidef B) fun lam hlam => ?_⟩
  have h := abs_bilin_le_add_of_separating_pair W hu_pos hR_pos htr_eq htr_le hρ hσ hft
    (lam • A) (lam⁻¹ • B)
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hlam.ne', one_mul, trace_smul_sq_re, trace_smul_sq_re] at h
  exact h

end StateExtraction

end Cslib.Analysis.Grothendieck
