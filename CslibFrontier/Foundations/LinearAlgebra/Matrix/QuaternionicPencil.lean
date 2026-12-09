/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.RealStable
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.QuaternionicMatrix
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multivariate Quaternionic Pencils, Real Stability, and Complex-Rank-Two Multiaffinity

Lifts `qdet(χ(B₀ + ∑ᵢ xᵢ Hᵢ))` to a real multivariate polynomial `qdetMvPoly B₀ H`, proves real
stability under positive-definite imaginary pencils, shows `IsTopX0` monicity for `H₀ = I`, and
establishes the degree-`≤ 1` multiaffine bound for `quatOuter u u` (whose symplectic image `chiMat`
has complex rank `≤ 2`).

## Main definitions

* `Cslib.QuatMatrix.chiPencil`, `Cslib.QuatMatrix.qdetMvPoly`: complex pencil and real polynomial.
* `Cslib.QuatMatrix.IsTopX0`: `X₀`-monic degree-`D` polynomial shape.

## Main results

* `Cslib.QuatMatrix.aeval_qdetMvPoly`, `Cslib.QuatMatrix.eval_qdetMvPoly`,
  `Cslib.QuatMatrix.isRealStable_qdetMvPoly`: real coefficients, evaluation, and real stability.
* `Cslib.QuatMatrix.isTopX0_qdetMvPoly_cons_one`, `Cslib.QuatMatrix.mvLine_zero_of_isTopX0`:
  monic degree-`D` extraction along `X₀`.
* `Cslib.QuatMatrix.qdetMvPoly_deg_le_one`: multiaffinity (`deg ≤ 1`) for `chiMat (quatOuter u u)`
  (complex rank `≤ 2`).
-/

public section

namespace Cslib.QuatMatrix

open _root_.Matrix Finset Polynomial MvPolynomial Cslib.RealStable
open scoped BigOperators ComplexOrder

section MultivariateQdet

/-- Complex symplectic matrix pencil `χ(B₀) + ∑ᵢ Xᵢ • χ(Hᵢ)` over `ℂ[X₀, ..., X_{N-1}]`. -/
@[expose] noncomputable def chiPencil {D N : ℕ}
    (B₀ : Matrix (Fin D) (Fin D) (Quaternion ℝ))
    (H : Fin N → Matrix (Fin D) (Fin D) (Quaternion ℝ)) :
    Matrix (Fin (2 * D)) (Fin (2 * D)) (MvPolynomial (Fin N) ℂ) :=
  (chiMat B₀).map MvPolynomial.C +
    ∑ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) ℂ) • (chiMat (H i)).map MvPolynomial.C

private theorem map_reMvPoly_add_I_smul_imMvPoly {N : ℕ} (P : MvPolynomial (Fin N) ℂ) :
    MvPolynomial.map (algebraMap ℝ ℂ)
        (∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m).re) +
      Complex.I • MvPolynomial.map (algebraMap ℝ ℂ)
        (∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m).im) = P := by
  rw [map_sum, map_sum, smul_sum, ← sum_add_distrib]
  conv_rhs => rw [P.as_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [MvPolynomial.map_monomial, MvPolynomial.smul_monomial, Complex.coe_algebraMap,
    ← map_add, smul_eq_mul]
  rw [mul_comm Complex.I _]
  exact congrArg (MvPolynomial.monomial m) (Complex.re_add_im (P.coeff m))

private theorem isQuatHerm_neg {D : ℕ} {A : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hA : IsQuatHerm A) : IsQuatHerm (-A) := by
  ext1 i j
  have := congrFun (congrFun hA i) j
  simpa [quatConjTrans] using congrArg Neg.neg this

private theorem alternating_chiPencil {D N : ℕ} {B₀ : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    {H : Fin N → Matrix (Fin D) (Fin D) (Quaternion ℝ)} (hB₀ : IsQuatHerm B₀)
    (hH : ∀ i, IsQuatHerm (H i)) :
    (Matrix.stdSkew (R := MvPolynomial (Fin N) ℂ) D * chiPencil B₀ H)ᵀ =
      -(Matrix.stdSkew (R := MvPolynomial (Fin N) ℂ) D * chiPencil B₀ H) ∧
      ∀ k, (Matrix.stdSkew (R := MvPolynomial (Fin N) ℂ) D * chiPencil B₀ H) k k = 0 := by
  have hbase := alternating_map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin N) ℂ)
    (stdSkew_mul_chiMat_alternating hB₀)
  let J := Matrix.stdSkew (R := MvPolynomial (Fin N) ℂ) D
  suffices hsum : ∀ s : Finset (Fin N),
      let M := (chiMat B₀).map MvPolynomial.C +
        ∑ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin N) ℂ) • (chiMat (H i)).map MvPolynomial.C
      (J * M)ᵀ = -(J * M) ∧ ∀ k, (J * M) k k = 0 from hsum univ
  intro s; classical
  induction s using Finset.induction_on with
  | empty => simpa [J] using hbase
  | insert a s ha ih =>
    have ha_alt := alternating_smul (MvPolynomial.X a)
      (alternating_map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin N) ℂ)
        (stdSkew_mul_chiMat_alternating (hH a)))
    dsimp only; rw [sum_insert ha, ← add_assoc]
    simpa [J, add_comm, add_left_comm, add_assoc] using alternating_add ih ha_alt

/-- Real-valued multivariate lift of `qdet (χ(B₀) + ∑ᵢ xᵢ χ(Hᵢ))`. -/
@[expose] noncomputable def qdetMvPoly {D N : ℕ}
    (B₀ : Matrix (Fin D) (Fin D) (Quaternion ℝ))
    (H : Fin N → Matrix (Fin D) (Fin D) (Quaternion ℝ)) : MvPolynomial (Fin N) ℝ :=
  let P := qdet (chiPencil B₀ H)
  ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m).re

theorem map_qdetMvPoly_eq_qdet {D N : ℕ} {B₀ : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    {H : Fin N → Matrix (Fin D) (Fin D) (Quaternion ℝ)} (hB₀ : IsQuatHerm B₀)
    (hH : ∀ i, IsQuatHerm (H i)) :
    MvPolynomial.map (algebraMap ℝ ℂ) (qdetMvPoly B₀ H) = qdet (chiPencil B₀ H) := by
  let P := qdet (chiPencil B₀ H)
  let imP : MvPolynomial (Fin N) ℝ := ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m).im
  have him0 : imP = 0 := by
    refine MvPolynomial.funext fun x => ?_
    let φ : MvPolynomial (Fin N) ℂ →+* ℂ :=
      MvPolynomial.eval₂Hom (RingHom.id ℂ) fun i => (x i : ℂ)
    have hP_eval : φ P = qdet (chiMat (B₀ + ∑ i : Fin N, x i • H i)) := by
      dsimp only [P]; rw [← qdet_map φ]; congr 1
      ext a b; simp [chiPencil, φ, chiMat_add, chiMat_sum, chiMat_smul]
    have hHerm : IsQuatHerm (B₀ + ∑ i : Fin N, x i • H i) :=
      isQuatHerm_add hB₀ (isQuatHerm_sum univ fun i _ => isQuatHerm_smul (x i) (hH i))
    have him : (φ P).im = 0 := hP_eval ▸ qdet_im_zero_of_isQuatHerm hHerm
    have hsplit := congrArg (fun q => Complex.im (φ q)) (map_reMvPoly_add_I_smul_imMvPoly P)
    have hev (q : MvPolynomial (Fin N) ℝ) :
        φ (MvPolynomial.map (algebraMap ℝ ℂ) q) = ((MvPolynomial.eval x q : ℝ) : ℂ) := by
      simpa [φ, MvPolynomial.eval_map, MvPolynomial.aeval_def] using aeval_ofReal_eq q x
    rw [map_add, show Complex.I • MvPolynomial.map (algebraMap ℝ ℂ) imP =
      MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) imP from
        smul_eq_C_mul _ _, map_mul, hev, hev,
      show φ (MvPolynomial.C Complex.I) = Complex.I by simp [φ]] at hsplit
    simpa [him] using hsplit
  have hm := map_reMvPoly_add_I_smul_imMvPoly P
  change MvPolynomial.map (algebraMap ℝ ℂ) (qdetMvPoly B₀ H) +
    Complex.I • MvPolynomial.map (algebraMap ℝ ℂ) imP = P at hm
  rw [him0, map_zero, smul_zero, add_zero] at hm
  exact hm

theorem aeval_qdetMvPoly {D N : ℕ} {B₀ : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    {H : Fin N → Matrix (Fin D) (Fin D) (Quaternion ℝ)} (hB₀ : IsQuatHerm B₀)
    (hH : ∀ i, IsQuatHerm (H i)) (z : Fin N → ℂ) :
    MvPolynomial.aeval z (qdetMvPoly B₀ H) =
      qdet (chiMat B₀ + ∑ i : Fin N, z i • chiMat (H i)) := by
  let φ : MvPolynomial (Fin N) ℂ →+* ℂ := MvPolynomial.eval₂Hom (RingHom.id ℂ) z
  have haev : MvPolynomial.aeval z (qdetMvPoly B₀ H) =
      φ (MvPolynomial.map (algebraMap ℝ ℂ) (qdetMvPoly B₀ H)) := by
    rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map]; rfl
  rw [haev, map_qdetMvPoly_eq_qdet hB₀ hH, ← qdet_map φ]; congr 1
  ext a b; simp [chiPencil, φ]

theorem eval_qdetMvPoly {D N : ℕ} {B₀ : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    {H : Fin N → Matrix (Fin D) (Fin D) (Quaternion ℝ)} (hB₀ : IsQuatHerm B₀)
    (hH : ∀ i, IsQuatHerm (H i)) (x : Fin N → ℝ) :
    ((MvPolynomial.eval x (qdetMvPoly B₀ H) : ℝ) : ℂ) =
      qdet (chiMat (B₀ + ∑ i : Fin N, x i • H i)) := by
  rw [← aeval_ofReal_eq, aeval_qdetMvPoly hB₀ hH, chiMat_add, chiMat_sum]
  congr 2; exact sum_congr rfl fun i _ => (chiMat_smul (x i) (H i)).symm

private theorem qdet_pencil_eval_ne_zero {D N : ℕ} {B₀ : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    {H : Fin N → Matrix (Fin D) (Fin D) (Quaternion ℝ)} (hB₀ : IsQuatHerm B₀)
    (hH : ∀ i, IsQuatHerm (H i)) (hPSD : ∀ i, (chiMat (H i)).PosSemidef)
    (hPD : (∑ i : Fin N, chiMat (H i)).PosDef) (z : Fin N → ℂ) (hz : ∀ i, 0 < (z i).im) :
    MvPolynomial.aeval z (qdetMvPoly B₀ H) ≠ 0 := fun h0 => by
  rw [aeval_qdetMvPoly hB₀ hH] at h0
  let X : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ := chiMat B₀ + ∑ i : Fin N, z i • chiMat (H i)
  have hXalt : (Matrix.stdSkew (R := ℂ) D * X)ᵀ = -(Matrix.stdSkew (R := ℂ) D * X) ∧
      ∀ k, (Matrix.stdSkew (R := ℂ) D * X) k k = 0 := by
    let ψ : MvPolynomial (Fin N) ℂ →+* ℂ := MvPolynomial.eval₂Hom (RingHom.id ℂ) z
    have hmap : (chiPencil B₀ H).map ψ = X := by ext a b; simp [chiPencil, X, ψ]
    rw [← hmap]; exact alternating_map ψ (alternating_chiPencil hB₀ hH)
  have hdet : X.det = 0 := by
    rw [← qdet_sq_eq_det_of_alternating hXalt.1 hXalt.2, h0, zero_pow two_ne_zero]
  obtain ⟨v, hv0, hXv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hqf0 : (star v ⬝ᵥ X *ᵥ v).im = 0 := by simp [hXv]
  have himB : (star v ⬝ᵥ chiMat B₀ *ᵥ v).im = 0 := by
    have hst : star (star v ⬝ᵥ chiMat B₀ *ᵥ v) = star v ⬝ᵥ chiMat B₀ *ᵥ v := by
      simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, map_sum, map_mul,
        Complex.conj_conj, Finset.mul_sum]
      rw [Finset.sum_comm]; refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      have hij : (starRingEnd ℂ) (chiMat B₀ j i) = chiMat B₀ i j := hB₀.isHermitian.apply i j
      rw [hij]; ring
    exact Complex.conj_eq_iff_im.mp hst
  have hqf : star v ⬝ᵥ X *ᵥ v = star v ⬝ᵥ chiMat B₀ *ᵥ v +
      ∑ i : Fin N, z i * (star v ⬝ᵥ chiMat (H i) *ᵥ v) := by
    dsimp only [X]
    simp only [Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hre_sum : 0 < ∑ i : Fin N, (star v ⬝ᵥ chiMat (H i) *ᵥ v).re := by
    have heq : ∑ i : Fin N, (star v ⬝ᵥ chiMat (H i) *ᵥ v).re =
        (star v ⬝ᵥ (∑ i : Fin N, chiMat (H i)) *ᵥ v).re := by
      simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    rw [heq]; exact hPD.re_dotProduct_pos hv0
  have hex : ∃ i₀ : Fin N, 0 < (star v ⬝ᵥ chiMat (H i₀) *ᵥ v).re := by
    by_contra hnone; push Not at hnone
    have := Finset.sum_nonpos (s := (univ : Finset (Fin N))) fun i _ => hnone i
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have hsum_pos : 0 < ∑ i : Fin N, (z i).im * (star v ⬝ᵥ chiMat (H i) *ᵥ v).re :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hz i).le ((hPSD i).re_dotProduct_nonneg v))
      ⟨i₀, mem_univ i₀, mul_pos (hz i₀) hi₀⟩
  have him_pos : 0 < (star v ⬝ᵥ X *ᵥ v).im := by
    rw [hqf, Complex.add_im, himB, zero_add, Complex.im_sum]
    refine lt_of_lt_of_le hsum_pos (le_of_eq (sum_congr rfl fun i _ => ?_))
    have him_i : (star v ⬝ᵥ chiMat (H i) *ᵥ v).im = 0 :=
      (RCLike.nonneg_iff.mp ((hPSD i).dotProduct_mulVec_nonneg v)).2
    rw [Complex.mul_im, him_i, mul_zero, zero_add]
  linarith

theorem isRealStable_qdetMvPoly {D N : ℕ} {B₀ : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    {H : Fin N → Matrix (Fin D) (Fin D) (Quaternion ℝ)} (hB₀ : IsQuatHerm B₀)
    (hH : ∀ i, IsQuatHerm (H i)) (hPSD : ∀ i, (chiMat (H i)).PosSemidef)
    (hPD : (∑ i : Fin N, chiMat (H i)).PosDef) :
    (∀ z : Fin N → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.aeval z (qdetMvPoly B₀ H) ≠ 0) ∧
      (qdetMvPoly B₀ H).IsRealStable ∧ qdetMvPoly B₀ H ≠ 0 := by
  have huh := qdet_pencil_eval_ne_zero hB₀ hH hPSD hPD
  have hne : qdetMvPoly B₀ H ≠ 0 := fun h0 => by
    have := huh (fun _ => Complex.I) (fun _ => by simp); simp [h0] at this
  exact ⟨huh, Or.inr huh, hne⟩

end MultivariateQdet

section SliceCoefficientsAndRankTwo

private noncomputable def mvSliceCoeff {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (k : Fin N) (d : ℕ) :
    MvPolynomial (Fin N) ℝ :=
  ∑ m ∈ p.support with m k = d, MvPolynomial.monomial (m.erase k) (p.coeff m)

private theorem eval_mvSliceCoeff {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (k : Fin N) (d : ℕ)
    (x : Fin N → ℝ) :
    MvPolynomial.eval x (mvSliceCoeff p k d) = (mvLine p k x).coeff d := by
  rw [mvLine_eq_sum_monomial]; change _ = (Polynomial.lcoeff ℝ d) _; rw [map_sum]
  dsimp only [mvSliceCoeff]; rw [map_sum, Finset.sum_filter]
  refine sum_congr rfl fun m _ => ?_
  change _ = (Polynomial.C _ * Polynomial.X ^ m k).coeff d
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m k = d
  · rw [ite_eq_left hm, ite_eq_left hm.symm, MvPolynomial.eval_monomial]; congr 1
    dsimp only [Finsupp.prod]
    have hsub : (m.erase k).support ⊆ Finset.univ.erase k := fun j hj => Finset.mem_erase.mpr
      ⟨fun h => by subst h; simp [Finsupp.mem_support_iff] at hj, mem_univ j⟩
    rw [prod_congr rfl fun j hj => by
      have hjk : j ≠ k := (Finset.mem_erase.mp (hsub hj)).1
      rw [Finsupp.erase_ne hjk]]
    exact Finset.prod_subset hsub fun j hj1 hj2 => by
      have : (m.erase k) j = 0 := Finsupp.notMem_support_iff.mp hj2
      rw [Finsupp.erase_ne (Finset.ne_of_mem_erase hj1)] at this
      simp [this]
  · rw [ite_eq_right hm, ite_eq_right (Ne.symm hm)]

private theorem coeff_mvSliceCoeff {N : ℕ} (p : MvPolynomial (Fin N) ℝ) {k : Fin N} {d : ℕ}
    {m₀ : Fin N →₀ ℕ} (hm₀ : m₀ k = d) :
    (mvSliceCoeff p k d).coeff (m₀.erase k) = if m₀ ∈ p.support then p.coeff m₀ else 0 := by
  classical
  dsimp only [mvSliceCoeff]; rw [MvPolynomial.coeff_sum]
  have heq : ∀ m ∈ p.support.filter (fun m => m k = d),
      (MvPolynomial.monomial (m.erase k) (p.coeff m)).coeff (m₀.erase k) =
      if m = m₀ then p.coeff m₀ else 0 := fun m hm => by
    have hmk : m k = d := (mem_filter.mp hm).2
    rw [MvPolynomial.coeff_monomial]
    by_cases hmeq : m = m₀
    · subst hmeq; simp
    · have hne : m.erase k ≠ m₀.erase k := fun h => hmeq (Finsupp.ext fun j => by
        by_cases hj : j = k
        · subst hj; rw [hmk, hm₀]
        · have := congrArg (fun f : Fin N →₀ ℕ => f j) h; simpa [Finsupp.erase_ne hj] using this)
      simp [hne, hmeq]
  rw [Finset.sum_congr rfl heq, Finset.sum_ite_eq']
  by_cases h1 : m₀ ∈ p.support <;> simp [h1, hm₀]

private theorem mem_support_le_of_mvLine_natDegree_le {N : ℕ}
    {p : MvPolynomial (Fin N) ℝ} (k : Fin N)
    (d₀ : ℕ) (hdeg : ∀ x : Fin N → ℝ, (mvLine p k x).natDegree ≤ d₀) :
    ∀ m ∈ p.support, m k ≤ d₀ := fun m hm => by
  by_contra hgt; push Not at hgt
  have hslice0 : mvSliceCoeff p k (m k) = 0 := MvPolynomial.funext fun x => by
    rw [eval_mvSliceCoeff, map_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg x) hgt)
  have hc := congrArg (fun q : MvPolynomial (Fin N) ℝ => q.coeff (m.erase k)) hslice0
  rw [coeff_mvSliceCoeff p rfl, ite_eq_left hm] at hc
  exact (MvPolynomial.mem_support_iff.mp hm) (by simpa using hc)

/-- Real polynomial predicate: monic `X₀ ^ D` plus terms of strictly smaller `X₀`-degree. -/
@[expose] def IsTopX0 {N : ℕ} (D : ℕ) (p : MvPolynomial (Fin (N + 1)) ℝ) : Prop :=
  ∃ R : MvPolynomial (Fin (N + 1)) ℝ, p = MvPolynomial.X 0 ^ D + R ∧
    ∀ m ∈ R.support, m 0 < D

private theorem mvLine_cons_one_eq_qdetCharPoly {D M : ℕ}
    {B₀ : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    {H : Fin M → Matrix (Fin D) (Fin D) (Quaternion ℝ)} (hB₀ : IsQuatHerm B₀)
    (hH : ∀ i, IsQuatHerm (H i)) (x : Fin (M + 1) → ℝ) :
    mvLine (qdetMvPoly B₀ (Fin.cons 1 H)) 0 x =
      qdetCharPoly (-(B₀ + ∑ i : Fin M, x i.succ • H i)) := by
  let H' : Fin (M + 1) → Matrix (Fin D) (Fin D) (Quaternion ℝ) := Fin.cons 1 H
  have hH' : ∀ i : Fin (M + 1), IsQuatHerm (H' i) := Fin.cases (isQuatHerm_one D) hH
  let A := -(B₀ + ∑ i : Fin M, x i.succ • H i)
  have hA : IsQuatHerm A := isQuatHerm_neg (isQuatHerm_add hB₀
    (isQuatHerm_sum univ fun i _ => isQuatHerm_smul (x i.succ) (hH i)))
  refine Polynomial.funext fun t => Complex.ofReal_injective ?_
  rw [eval_mvLine, eval_qdetMvPoly hB₀ hH', (qdetCharPoly_spec hA).2.2.2.2.2 t]
  congr 1; simp only [Function.update, Fin.sum_univ_succ, H', Fin.cons_zero, Fin.cons_succ,
    Fin.succ_ne_zero, chiMat_add, chiMat_sum, chiMat_smul, chiMat_one]
  have hneg : chiMat A = -(chiMat B₀ + ∑ i : Fin M, (x i.succ : ℂ) • chiMat (H i)) := by
    ext a b; dsimp only [A]
    rw [← neg_one_smul ℝ, chiMat_smul, chiMat_add, chiMat_sum]
    simp [chiMat_smul]
  rw [hneg]; ext a b; simp [sub_eq_add_neg, add_left_comm]

theorem isTopX0_qdetMvPoly_cons_one {D M : ℕ} {B₀ : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    {H : Fin M → Matrix (Fin D) (Fin D) (Quaternion ℝ)} (hB₀ : IsQuatHerm B₀)
    (hH : ∀ i, IsQuatHerm (H i)) :
    IsTopX0 D (qdetMvPoly B₀ (Fin.cons 1 H)) := by
  let p := qdetMvPoly B₀ (Fin.cons 1 H)
  have hline := mvLine_cons_one_eq_qdetCharPoly hB₀ hH
  have hA (x : Fin (M + 1) → ℝ) : IsQuatHerm (-(B₀ + ∑ i : Fin M, x i.succ • H i)) :=
    isQuatHerm_neg (isQuatHerm_add hB₀
      (isQuatHerm_sum univ fun i _ => isQuatHerm_smul (x i.succ) (hH i)))
  have hdeg : ∀ m ∈ p.support, m 0 ≤ D := mem_support_le_of_mvLine_natDegree_le 0 D fun x => by
    rw [hline x, (qdetCharPoly_spec (hA x)).2.2.1]
  have hsliceD : mvSliceCoeff p 0 D = 1 := MvPolynomial.funext fun x => by
    rw [eval_mvSliceCoeff, hline x, map_one]
    have hsp := qdetCharPoly_spec (hA x)
    have hlc := hsp.2.1.1.leadingCoeff
    rw [Polynomial.leadingCoeff, hsp.2.2.1] at hlc; exact hlc
  refine ⟨p - MvPolynomial.X 0 ^ D, by ring, fun m hm => ?_⟩
  by_contra hlt; push Not at hlt
  have hm_eq : m 0 = D := by
    have hsub : m ∈ p.support ∨
        m ∈ (MvPolynomial.X 0 ^ D : MvPolynomial (Fin (M + 1)) ℝ).support := by
      by_contra hnone; push Not at hnone
      refine (MvPolynomial.mem_support_iff.mp hm) ?_
      change (MvPolynomial.coeffAddMonoidHom m) (p - MvPolynomial.X 0 ^ D) = 0
      rw [map_sub, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeffAddMonoidHom_apply,
        MvPolynomial.notMem_support_iff.mp hnone.1,
        MvPolynomial.notMem_support_iff.mp hnone.2, sub_zero]
    rcases hsub with h | h
    · exact le_antisymm (hdeg m h) hlt
    · by_contra hne
      have h0 : (MvPolynomial.X 0 ^ D : MvPolynomial (Fin (M + 1)) ℝ).coeff m = 0 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
          ite_eq_right fun he => hne (by subst he; simp)]
      exact (MvPolynomial.mem_support_iff.mp h) h0
  have hc0 : (p - MvPolynomial.X 0 ^ D).coeff m = 0 := by
    change (MvPolynomial.coeffAddMonoidHom m) (p - MvPolynomial.X 0 ^ D) = 0
    rw [map_sub, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeffAddMonoidHom_apply,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    have hc := congrArg (fun q : MvPolynomial (Fin (M + 1)) ℝ => q.coeff (m.erase 0)) hsliceD
    rw [coeff_mvSliceCoeff p hm_eq, MvPolynomial.coeff_one] at hc
    by_cases hme : m.erase 0 = 0
    · have hm_s : m = Finsupp.single 0 D := Finsupp.ext fun j => by
        by_cases hj : j = 0
        · subst hj; simp [hm_eq]
        · have := congrArg (fun f : Fin (M + 1) →₀ ℕ => f j) hme
          simpa [Finsupp.erase_ne hj, Finsupp.single_apply, hj] using this
      rw [ite_eq_left hm_s.symm]; rw [ite_eq_left hme.symm] at hc
      by_cases hmem : m ∈ p.support
      · rw [ite_eq_left hmem] at hc; rw [hc, sub_self]
      · rw [ite_eq_right hmem] at hc; linarith
    · have hm_ne : Finsupp.single 0 D ≠ m := fun h => hme (by subst h; simp)
      rw [ite_eq_right hm_ne, sub_zero]
      rw [ite_eq_right (Ne.symm hme)] at hc
      by_cases hmem : m ∈ p.support
      · rwa [ite_eq_left hmem] at hc
      · exact MvPolynomial.notMem_support_iff.mp hmem
  exact (MvPolynomial.mem_support_iff.mp hm) hc0

theorem mvLine_zero_of_isTopX0 {D M : ℕ} {p : MvPolynomial (Fin (M + 1)) ℝ}
    (hp : IsTopX0 D p) :
    (mvLine p 0 0).Monic ∧ (mvLine p 0 0).natDegree = D := by
  obtain ⟨R, rfl, hR⟩ := hp
  have hR_deg : (mvLine R 0 0).degree < (D : WithBot ℕ) := by
    rcases eq_or_ne (mvLine R 0 0) 0 with h0 | hnz
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe D
    · have hnd : (mvLine R 0 0).natDegree < D := by
        by_contra hge; push Not at hge
        have hlc : (mvLine R 0 0).coeff (mvLine R 0 0).natDegree ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr hnz
        have hmem : ∃ m ∈ R.support, m 0 = (mvLine R 0 0).natDegree := by
          by_contra hnone; apply hlc; rw [← eval_mvSliceCoeff]
          have h0 : mvSliceCoeff R 0 (mvLine R 0 0).natDegree = 0 :=
            Finset.sum_eq_zero fun m hm => by
              exfalso; exact hnone ⟨m, (mem_filter.mp hm).1, (mem_filter.mp hm).2⟩
          simp [h0]
        obtain ⟨m, hmR, hmeq⟩ := hmem
        have := hR m hmR; omega
      exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hnd)
  have hadd : mvLine (MvPolynomial.X 0 ^ D + R) 0 0 = Polynomial.X ^ D + mvLine R 0 0 := by
    simp [mvLine, map_add]
  rw [hadd]
  have hM : (Polynomial.X ^ D + mvLine R 0 0).Monic :=
    (Polynomial.monic_X_pow D).add_of_left (by simpa using hR_deg)
  have hdeg : (Polynomial.X ^ D + mvLine R 0 0).natDegree = D := by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by simpa using hR_deg),
      Polynomial.natDegree_X_pow]
  exact ⟨hM, hdeg⟩

private theorem det_const_vec_natDegree_eq_zero {D : ℕ}
    (B : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ) (V : Matrix (Fin (2 * D)) (Fin 2) ℂ)
    (s : Fin (2 * D) → Fin 3) :
    let vec : Fin (2 * D) → Fin 3 → Fin (2 * D) → Polynomial ℂ := fun j k => match k with
      | 0 => fun i => Polynomial.C (B i j)
      | 1 => fun i => Polynomial.C (V i 0)
      | 2 => fun i => Polynomial.C (V i 1)
    (Matrix.detRowAlternating (fun j => vec j (s j))).natDegree = 0 := by
  intro vec
  let M₀ : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ := fun j i => match s j with
    | 0 => B i j
    | 1 => V i 0
    | 2 => V i 1
  have hconst : Matrix.detRowAlternating (fun j => vec j (s j)) = Polynomial.C M₀.det := by
    rw [show (fun j => vec j (s j)) = fun j i => Polynomial.C (M₀ j i) from by
      ext j i; cases h : s j using Fin.cases with
      | zero => simp [vec, M₀, h]
      | succ k => fin_cases k <;> simp [vec, M₀, h]]
    change (M₀.map Polynomial.C).det = Polynomial.C M₀.det
    exact (RingHom.map_det Polynomial.C M₀).symm
  rw [hconst, Polynomial.natDegree_C]

private theorem det_add_X_mul_chiMat_quatOuter_natDegree_le {D : ℕ}
    (B : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ) (u : Fin D → Quaternion ℝ) :
    ((B.map (Polynomial.C : ℂ →+* ℂ[X]) + (Polynomial.X : ℂ[X]) •
      (chiMat (quatOuter u u)).map (Polynomial.C : ℂ →+* ℂ[X])).det).natDegree ≤ 2 := by
  let V := chiVec u
  let w : Fin (2 * D) → Fin 3 → Polynomial ℂ := fun j k => match k with
    | 0 => 1
    | 1 => Polynomial.X * Polynomial.C (star (V j 0))
    | 2 => Polynomial.X * Polynomial.C (star (V j 1))
  let vec : Fin (2 * D) → Fin 3 → Fin (2 * D) → Polynomial ℂ := fun j k => match k with
    | 0 => fun i => Polynomial.C (B i j)
    | 1 => fun i => Polynomial.C (V i 0)
    | 2 => fun i => Polynomial.C (V i 1)
  have hM : (B.map (Polynomial.C : ℂ →+* ℂ[X]) + (Polynomial.X : ℂ[X]) •
      (chiMat (quatOuter u u)).map (Polynomial.C : ℂ →+* ℂ[X]))ᵀ =
      fun j => ∑ k : Fin 3, w j k • vec j k := by
    funext j i
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
      Finset.sum_apply, Pi.smul_apply, Fin.sum_univ_three, w, vec, chiMat_quatOuter_eq_mul,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, V]
    simp only [map_add, map_mul, mul_add, smul_eq_mul, one_mul]; ring
  rw [← Matrix.det_transpose, hM]
  change (Matrix.detRowAlternating.toMultilinearMap
    (fun j => ∑ k : Fin 3, w j k • vec j k)).natDegree ≤ 2
  rw [MultilinearMap.map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s _ => ?_)
  dsimp only [Function.comp_def]
  change (Matrix.detRowAlternating (fun j => w j (s j) • vec j (s j))).natDegree ≤ 2
  rw [Matrix.detRowAlternating.map_smul_univ, smul_eq_mul]
  let s1 := Finset.univ.filter fun j => s j = 1
  let s2 := Finset.univ.filter fun j => s j = 2
  by_cases h1 : 1 < s1.card
  · obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp h1
    have hv : vec j₁ (s j₁) = vec j₂ (s j₂) := by
      rw [(mem_filter.mp hj₁).2, (mem_filter.mp hj₂).2]
    rw [Matrix.detRowAlternating.map_eq_zero_of_eq _ hv hne, mul_zero]; simp
  by_cases h2 : 1 < s2.card
  · obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp h2
    have hv : vec j₁ (s j₁) = vec j₂ (s j₂) := by
      rw [(mem_filter.mp hj₁).2, (mem_filter.mp hj₂).2]
    rw [Matrix.detRowAlternating.map_eq_zero_of_eq _ hv hne, mul_zero]; simp
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [det_const_vec_natDegree_eq_zero B V s, add_zero]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hdeg_j (j : Fin (2 * D)) : (w j (s j)).natDegree ≤ if s j = 1 ∨ s j = 2 then 1 else 0 := by
    generalize s j = k
    fin_cases k
    · simp [w]
    · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, or_false, ↓reduceIte, w]
      exact (Polynomial.natDegree_mul_le).trans (by simp)
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, or_true, ↓reduceIte, w]
      exact (Polynomial.natDegree_mul_le).trans (by simp)
  calc ∑ j : Fin (2 * D), (w j (s j)).natDegree
      ≤ ∑ j : Fin (2 * D), if s j = 1 ∨ s j = 2 then 1 else 0 := sum_le_sum fun j _ => hdeg_j j
    _ = (Finset.univ.filter fun j => s j = 1 ∨ s j = 2).card := by simp
    _ ≤ (s1 ∪ s2).card := by
        refine card_le_card fun j hj => ?_
        rcases (mem_filter.mp hj).2 with h | h
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    _ ≤ s1.card + s2.card := Finset.card_union_le s1 s2
    _ ≤ 1 + 1 := add_le_add (Nat.not_lt.mp h1) (Nat.not_lt.mp h2)

private theorem mvLine_qdetMvPoly_quatOuter_natDegree_le {D N : ℕ}
    {B₀ : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    {H : Fin N → Matrix (Fin D) (Fin D) (Quaternion ℝ)} (hB₀ : IsQuatHerm B₀)
    (hH : ∀ i, IsQuatHerm (H i)) (k : Fin N) (u : Fin D → Quaternion ℝ)
    (hHk : H k = quatOuter u u) (x : Fin N → ℝ) :
    (mvLine (qdetMvPoly B₀ H) k x).natDegree ≤ 1 := by
  let q := mvLine (qdetMvPoly B₀ H) k x
  let B' := chiMat (B₀ + ∑ j ∈ Finset.univ.erase k, x j • H j)
  have hB' : IsQuatHerm (B₀ + ∑ j ∈ Finset.univ.erase k, x j • H j) :=
    isQuatHerm_add hB₀ (isQuatHerm_sum _ fun j _ => isQuatHerm_smul (x j) (hH j))
  let Mpoly := B'.map (Polynomial.C : ℂ →+* ℂ[X]) +
    (Polynomial.X : ℂ[X]) • (chiMat (quatOuter u u)).map (Polynomial.C : ℂ →+* ℂ[X])
  have hqC_eq : q.map (algebraMap ℝ ℂ) = qdet Mpoly := by
    refine Polynomial.funext fun z => ?_
    have hm := map_mvLine (algebraMap ℝ ℂ) (qdetMvPoly B₀ H) k x
    rw [map_qdetMvPoly_eq_qdet hB₀ hH] at hm
    dsimp only [q]; rw [hm]
    rw [show mvLine (qdet (chiPencil B₀ H)) k (fun j => algebraMap ℝ ℂ (x j)) =
        qdet ((chiPencil B₀ H).map (MvPolynomial.eval₂Hom (Polynomial.C : ℂ →+* ℂ[X]) fun j =>
          if j = k then Polynomial.X else Polynomial.C (x j : ℂ))) from
      (qdet_map _ _).symm]
    change (Polynomial.evalRingHom z) _ = (Polynomial.evalRingHom z) _
    rw [← qdet_map (Polynomial.evalRingHom z), ← qdet_map (Polynomial.evalRingHom z)]; congr 1
    ext a b
    simp only [chiPencil, B', Mpoly, chiMat_add, chiMat_sum, Matrix.map_apply, Matrix.add_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sum,
      Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_add, MvPolynomial.eval₂_sum,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
    rw [← Finset.add_sum_erase _ _ (mem_univ k), hHk]
    have hsum : (∑ j ∈ Finset.univ.erase k, (if j = k then Polynomial.X else
        Polynomial.C (x j : ℂ)) * Polynomial.C (chiMat (H j) a b)) =
        ∑ j ∈ Finset.univ.erase k, Polynomial.C ((x j : ℂ) * chiMat (H j) a b) :=
      Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj), ← map_mul]
    rw [hsum]; simp only [↓reduceIte, Polynomial.eval_C, chiMat_smul,
      Matrix.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X]; ring
  have halt : (Matrix.stdSkew (R := ℂ[X]) D * Mpoly)ᵀ =
      -(Matrix.stdSkew (R := ℂ[X]) D * Mpoly) ∧
      ∀ l, (Matrix.stdSkew (R := ℂ[X]) D * Mpoly) l l = 0 :=
    alternating_add (alternating_map Polynomial.C (stdSkew_mul_chiMat_alternating hB'))
      (alternating_smul Polynomial.X
        (alternating_map Polynomial.C (stdSkew_mul_chiMat_alternating (isQuatHerm_quatOuter u))))
  have hsq : (q.map (algebraMap ℝ ℂ)) ^ 2 = Mpoly.det := by
    rw [hqC_eq]; exact qdet_sq_eq_det_of_alternating halt.1 halt.2
  rcases eq_or_ne q 0 with hq0 | _
  · simp [q, hq0]
  · have hdeg2 : 2 * q.natDegree ≤ 2 := by
      rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
        ← Polynomial.natDegree_pow, hsq]
      exact det_add_X_mul_chiMat_quatOuter_natDegree_le B' u
    change q.natDegree ≤ 1; omega

theorem qdetMvPoly_deg_le_one {D N : ℕ} {B₀ : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    {H : Fin N → Matrix (Fin D) (Fin D) (Quaternion ℝ)} (hB₀ : IsQuatHerm B₀)
    (hH : ∀ i, IsQuatHerm (H i)) (k : Fin N) (u : Fin D → Quaternion ℝ)
    (hHk : H k = quatOuter u u) :
    ∀ m ∈ (qdetMvPoly B₀ H).support, m k ≤ 1 :=
  mem_support_le_of_mvLine_natDegree_le k 1
    (mvLine_qdetMvPoly_quatOuter_natDegree_le hB₀ hH k u hHk)

end SliceCoefficientsAndRankTwo

end Cslib.QuatMatrix
