/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.QuaternionicPencil
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring

/-!
# Multivariate Dual-Number Expectations for Quaternionic Pencils

Defines the `ℝ`-linear projection operators `oneAddZeroLM k` (`(1 + ∂_k)|_{x_k = 0}`) and their
iterated fold `listOneAddZero`, proves compatibility with `mvLine` along `X₀` and
complex-rank-`≤ 2` multiaffinity, and establishes `expect_qdetCharPoly_eq_fold` for independent
finitely supported quaternionic random vectors.

## Main definitions

* `Cslib.QuatMatrix.evalZeroVar`: coordinate `0` evaluation.
* `Cslib.QuatMatrix.oneAddZeroLM`, `Cslib.QuatMatrix.listOneAddZero`: iterated `(1 + ∂_k)|_0`.
* `Cslib.QuatMatrix.negFlipPoly`: degree-`D` sign-flip normalization `(-1)^D p(-X)`.

## Main results

* `Cslib.QuatMatrix.mvLine_listOneAddZero_eq_foldr`: agreement with `∏ (1 + ∂_k)` along `X₀`.
* `Cslib.QuatMatrix.oneAddZeroLM_qdetMvPoly_sum`: affine linearity of `(1 + ∂_k)|_0` on `qdet`.
* `Cslib.QuatMatrix.expect_qdetCharPoly_eq_fold`: exact expectation identity over independent
  finitely supported quaternionic random vectors.
-/

public section

namespace Cslib.QuatMatrix

open _root_.Matrix Finset Polynomial MvPolynomial Cslib.RealStable
open scoped BigOperators

section DualProjections

/-- `R`-algebra homomorphism setting coordinate `k` to `0`. -/
@[expose] noncomputable def evalZeroVar {R : Type*} [CommRing R] {N : ℕ} (k : Fin N) :
    MvPolynomial (Fin N) R →ₐ[R] MvPolynomial (Fin N) R :=
  MvPolynomial.aeval fun j => if j = k then 0 else MvPolynomial.X j

/-- `R`-algebra homomorphism setting coordinate `k` to `1`. -/
private noncomputable def evalOneVar {R : Type*} [CommRing R] {N : ℕ} (k : Fin N) :
    MvPolynomial (Fin N) R →ₐ[R] MvPolynomial (Fin N) R :=
  MvPolynomial.aeval fun j => if j = k then 1 else MvPolynomial.X j

/-- `R`-linear operator `(1 + ∂_k)|_{x_k = 0}` on multivariate polynomials. -/
@[expose] noncomputable def oneAddZeroLM {R : Type*} [CommRing R] {N : ℕ} (k : Fin N) :
    MvPolynomial (Fin N) R →ₗ[R] MvPolynomial (Fin N) R :=
  (evalZeroVar k).toLinearMap.comp (LinearMap.id + (MvPolynomial.pderiv k).toLinearMap)

/-- Iterated composition of `oneAddZeroLM` along a list of coordinate indices. -/
@[expose] noncomputable def listOneAddZero {R : Type*} [CommRing R] {N : ℕ} :
    List (Fin N) → MvPolynomial (Fin N) R →ₗ[R] MvPolynomial (Fin N) R
  | [] => LinearMap.id
  | k :: ks => (oneAddZeroLM k).comp (listOneAddZero ks)

private theorem oneAddZeroLM_apply {R : Type*} [CommRing R] {N : ℕ} (k : Fin N)
    (p : MvPolynomial (Fin N) R) :
    oneAddZeroLM k p = evalZeroVar k (p + MvPolynomial.pderiv k p) := rfl

private theorem evalZeroVar_pderiv_of_ne {R : Type*} [CommRing R] {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) (p : MvPolynomial (Fin N) R) :
    evalZeroVar i (MvPolynomial.pderiv j p) = MvPolynomial.pderiv j (evalZeroVar i p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq => simp [hp, hq]
  | mul_X p l h =>
    simp only [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, h]
    by_cases hli : l = i
    · subst hli; simp [evalZeroVar, hij]
    · rw [show evalZeroVar i (MvPolynomial.X l : MvPolynomial (Fin N) R) = MvPolynomial.X l by
        simp [evalZeroVar, hli], MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases hlj : l = j <;> simp [hlj]

private theorem evalZeroVar_comm {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N)
    (p : MvPolynomial (Fin N) R) :
    evalZeroVar i (evalZeroVar j p) = evalZeroVar j (evalZeroVar i p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq => simp [hp, hq]
  | mul_X p l h =>
    rw [map_mul, map_mul, map_mul, map_mul, h]; congr 1
    rcases eq_or_ne l i with rfl | hli <;> rcases eq_or_ne l j with rfl | hlj <;>
      simp [evalZeroVar, *]

private theorem evalZeroVar_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {N : ℕ}
    (k : Fin N) (p : MvPolynomial (Fin N) R) :
    MvPolynomial.map φ (evalZeroVar k p) = evalZeroVar k (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq => simp [hp, hq]
  | mul_X p j h =>
    simp only [map_mul, MvPolynomial.map_X, h]; congr 1
    by_cases hjk : j = k <;> simp [evalZeroVar, hjk]

private theorem oneAddZeroLM_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {N : ℕ}
    (k : Fin N) (p : MvPolynomial (Fin N) R) :
    MvPolynomial.map φ (oneAddZeroLM k p) = oneAddZeroLM k (MvPolynomial.map φ p) := by
  rw [oneAddZeroLM_apply, oneAddZeroLM_apply, evalZeroVar_map, map_add, ← MvPolynomial.pderiv_map]

private theorem evalZeroVar_monomial {R : Type*} [CommRing R] {N : ℕ} (k : Fin N) (c : R)
    (n : Fin N →₀ ℕ) :
    evalZeroVar k (MvPolynomial.monomial n c) =
      if n k = 0 then MvPolynomial.monomial (n.erase k) c else 0 := by
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.algHom_C]
  dsimp only [Finsupp.prod]; rw [map_prod]
  by_cases hnk : n k = 0
  · rw [ite_eq_left hnk, Finsupp.erase_of_notMem_support (Finsupp.notMem_support_iff.mpr hnk)]
    conv_rhs => rw [MvPolynomial.monomial_eq]
    congr 1; refine prod_congr rfl fun j hj => ?_
    simp [evalZeroVar, show j ≠ k from fun h => (Finsupp.notMem_support_iff.mpr hnk) (h ▸ hj)]
  · rw [ite_eq_right hnk, ← Finset.insert_erase (Finsupp.mem_support_iff.mpr hnk),
      prod_insert (Finset.notMem_erase k _)]
    simp [evalZeroVar, zero_pow hnk]

private theorem evalOneVar_monomial {R : Type*} [CommRing R] {N : ℕ} (k : Fin N) (c : R)
    (n : Fin N →₀ ℕ) :
    evalOneVar k (MvPolynomial.monomial n c) = MvPolynomial.monomial (n.erase k) c := by
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.algHom_C]
  conv_rhs => rw [MvPolynomial.monomial_eq]
  dsimp only [Finsupp.prod]; rw [map_prod, Finsupp.support_erase]; congr 1
  by_cases hmem : k ∈ n.support
  · conv_lhs => rw [← Finset.insert_erase hmem, prod_insert (Finset.notMem_erase k _)]
    simp only [map_pow, evalOneVar, MvPolynomial.aeval_X, ↓reduceIte, one_pow, one_mul]
    exact prod_congr rfl fun j hj => by
      simp [Finset.ne_of_mem_erase hj, Finsupp.erase_ne (Finset.ne_of_mem_erase hj)]
  · rw [Finset.erase_eq_of_notMem hmem]
    exact prod_congr rfl fun j hj => by
      simp [evalOneVar, show j ≠ k from fun h => hmem (h ▸ hj), Finsupp.erase_ne]

private theorem support_oneAddZeroLM_subset {R : Type*} [CommRing R] {N : ℕ} (k : Fin N)
    (p : MvPolynomial (Fin N) R) {m : Fin N →₀ ℕ} (hm : m ∈ (oneAddZeroLM k p).support) :
    m k = 0 ∧ (m ∈ p.support ∨ m + Finsupp.single k 1 ∈ p.support) := by
  classical
  have hc0 :
      (∑ n ∈ p.support, oneAddZeroLM k (MvPolynomial.monomial n (p.coeff n))).coeff m ≠ 0 := by
    have h1 := MvPolynomial.mem_support_iff.mp hm
    conv_lhs at h1 => rw [p.as_sum, map_sum]
    exact h1
  rw [MvPolynomial.coeff_sum] at hc0
  obtain ⟨n, hn, hcnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc0
  change (MvPolynomial.coeffAddMonoidHom m) _ ≠ 0 at hcnz
  rw [oneAddZeroLM_apply, map_add, MvPolynomial.pderiv_monomial, evalZeroVar_monomial,
    evalZeroVar_monomial, map_add] at hcnz
  by_cases hn0 : n k = 0
  · rw [hn0, Nat.cast_zero, mul_zero, Finsupp.erase_of_notMem_support
      (Finsupp.notMem_support_iff.mpr hn0)] at hcnz
    simp only [↓reduceIte, ite_self, map_zero, add_zero, MvPolynomial.coeffAddMonoidHom_apply,
      MvPolynomial.coeff_monomial] at hcnz
    obtain rfl : n = m := by by_contra hne; simp [hne] at hcnz
    exact ⟨hn0, Or.inl hn⟩
  · by_cases hn1 : n k = 1
    · have hsub0 : (n - Finsupp.single k 1 : Fin N →₀ ℕ) k = 0 := by
        rw [Finsupp.tsub_apply, Finsupp.single_apply, ite_eq_left rfl, hn1, Nat.sub_self]
      rw [ite_eq_right hn0, ite_eq_left hsub0, hn1, Nat.cast_one, mul_one,
        Finsupp.erase_of_notMem_support (Finsupp.notMem_support_iff.mpr hsub0), map_zero, zero_add,
        MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_monomial] at hcnz
      obtain rfl : n - Finsupp.single k 1 = m := by by_contra hne; simp [hne] at hcnz
      have hadd : (n - Finsupp.single k 1) + Finsupp.single k 1 = n := Finsupp.ext fun j => by
        by_cases hj : j = k <;> simp [hj, hn1]
      rw [hadd]; exact ⟨hsub0, Or.inr hn⟩
    · have hsub0 : (n - Finsupp.single k 1 : Fin N →₀ ℕ) k ≠ 0 := by
        rw [Finsupp.tsub_apply, Finsupp.single_apply, ite_eq_left rfl]; omega
      rw [ite_eq_right hn0, ite_eq_right hsub0] at hcnz
      simp at hcnz

private theorem oneAddZeroLM_eq_evalOneVar_of_deg_le_one {R : Type*} [CommRing R] {N : ℕ}
    {k : Fin N} {p : MvPolynomial (Fin N) R} (hdeg : ∀ m ∈ p.support, m k ≤ 1) :
    oneAddZeroLM k p = evalOneVar k p := by
  conv_lhs => rw [p.as_sum, map_sum]
  conv_rhs => rw [p.as_sum, map_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [oneAddZeroLM_apply, map_add, MvPolynomial.pderiv_monomial, evalZeroVar_monomial,
    evalZeroVar_monomial, evalOneVar_monomial]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hdeg m hm) with h0 | h1
  · simp [h0]
  · have hsub : (m - Finsupp.single k 1 : Fin N →₀ ℕ) k = 0 := by
      rw [Finsupp.tsub_apply, Finsupp.single_apply, ite_eq_left rfl, h1, Nat.sub_self]
    have her : (m - Finsupp.single k 1).erase k = m.erase k := by
      ext j; by_cases hj : j = k <;> simp [Finsupp.erase_ne, hj]
    rw [ite_eq_right (by omega : m k ≠ 0), zero_add, ite_eq_left hsub, h1, Nat.cast_one,
      mul_one, her]

theorem mvLine_listOneAddZero_eq_foldr {M : ℕ} (l : List (Fin (M + 1))) (hl : l.Nodup)
    (hl0 : ∀ k ∈ l, k ≠ 0) (p : MvPolynomial (Fin (M + 1)) ℝ) :
    mvLine (listOneAddZero l p) 0 0 =
      mvLine (l.foldr (fun k q => q + MvPolynomial.pderiv k q) p) 0 0 := by
  have hfold_add : ∀ (ks' : List (Fin (M + 1))) (q₁ q₂ : MvPolynomial (Fin (M + 1)) ℝ),
      ks'.foldr (fun k q => evalZeroVar k q) (q₁ + q₂) =
        ks'.foldr (fun k q => evalZeroVar k q) q₁ + ks'.foldr (fun k q => evalZeroVar k q) q₂ := by
    intro ks'; induction ks' with
    | nil => intro _ _; rfl
    | cons j js ih => intro q₁ q₂; simp only [List.foldr_cons, ih, map_add]
  have heq : listOneAddZero l p = l.foldr (fun k q => evalZeroVar k q)
      (l.foldr (fun k q => q + MvPolynomial.pderiv k q) p) := by
    induction l with
    | nil => rfl
    | cons k ks ih =>
      obtain ⟨hk_nmem, hks⟩ := List.nodup_cons.mp hl
      simp only [listOneAddZero, LinearMap.comp_apply, List.foldr_cons,
        ih hks fun j hj => hl0 j (List.mem_cons_of_mem _ hj)]
      have hcomm : ∀ (ks' : List (Fin (M + 1))), k ∉ ks' →
          ∀ q : MvPolynomial (Fin (M + 1)) ℝ,
            MvPolynomial.pderiv k (ks'.foldr (fun k q => evalZeroVar k q) q) =
              ks'.foldr (fun k q => evalZeroVar k q) (MvPolynomial.pderiv k q) := fun ks' => by
        induction ks' with
        | nil => intro _ _; rfl
        | cons j js ihj =>
          intro hnj q; simp only [List.foldr_cons]
          rw [← evalZeroVar_pderiv_of_ne (fun h : j = k => hnj (h ▸ by simp)),
            ihj fun h => hnj (List.mem_cons_of_mem _ h)]
      rw [oneAddZeroLM_apply, hcomm ks hk_nmem, ← hfold_add]
  have hevx (j : Fin (M + 1)) (x : Fin (M + 1) → ℝ) (hxj : x j = 0)
      (r : MvPolynomial (Fin (M + 1)) ℝ) : MvPolynomial.eval x (evalZeroVar j r) =
        MvPolynomial.eval x r := by
    induction r using MvPolynomial.induction_on with
    | C _ => simp
    | add _ _ ha hb => rw [map_add, MvPolynomial.eval_add, MvPolynomial.eval_add, ha, hb]
    | mul_X a u hu =>
      rw [map_mul, MvPolynomial.eval_mul, MvPolynomial.eval_mul, hu]; congr 1
      by_cases huj : u = j
      · subst huj; simp [evalZeroVar, hxj]
      · simp [evalZeroVar, huj]
  have hfold_ez : ∀ (ks : List (Fin (M + 1))) (q : MvPolynomial (Fin (M + 1)) ℝ)
      (x : Fin (M + 1) → ℝ), (∀ k ∈ ks, x k = 0) →
      MvPolynomial.eval x (ks.foldr (fun k q => evalZeroVar k q) q) = MvPolynomial.eval x q := by
    intro ks; induction ks with
    | nil => intro _ _ _; rfl
    | cons k ks ih =>
      intro q x hkx
      rw [List.foldr_cons, hevx k x (hkx k (by simp)), ih q x fun j hj =>
        hkx j (List.mem_cons_of_mem _ hj)]
  refine Polynomial.funext fun t => ?_
  rw [eval_mvLine, eval_mvLine, heq]
  exact hfold_ez l _ _ fun k hk => by simp [hl0 k hk]

end DualProjections

section ExpectationIdentity

private theorem oneAddZeroLM_comm {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N)
    (p : MvPolynomial (Fin N) R) :
    oneAddZeroLM i (oneAddZeroLM j p) = oneAddZeroLM j (oneAddZeroLM i p) := by
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [oneAddZeroLM_apply, map_add]
    rw [evalZeroVar_comm i j p,
      show evalZeroVar i (MvPolynomial.pderiv i (evalZeroVar j p)) =
        evalZeroVar j (evalZeroVar i (MvPolynomial.pderiv i p)) from by
        rw [← evalZeroVar_pderiv_of_ne (Ne.symm hij), evalZeroVar_comm i j],
      show evalZeroVar i (evalZeroVar j (MvPolynomial.pderiv j p)) =
        evalZeroVar j (MvPolynomial.pderiv j (evalZeroVar i p)) from by
        rw [evalZeroVar_comm i j, ← evalZeroVar_pderiv_of_ne hij],
      show evalZeroVar i (MvPolynomial.pderiv i (evalZeroVar j (MvPolynomial.pderiv j p))) =
        evalZeroVar j (MvPolynomial.pderiv j (evalZeroVar i (MvPolynomial.pderiv i p))) from by
        rw [← evalZeroVar_pderiv_of_ne (Ne.symm hij), evalZeroVar_comm i j,
          MvPolynomial.pderiv_comm i j, ← evalZeroVar_pderiv_of_ne hij]]
    abel

private theorem listOneAddZero_perm {R : Type*} [CommRing R] {N : ℕ} {l₁ l₂ : List (Fin N)}
    (hp : l₁.Perm l₂) (p : MvPolynomial (Fin N) R) :
    listOneAddZero l₁ p = listOneAddZero l₂ p := by
  induction hp generalizing p with
  | nil => rfl
  | cons _ _ ih => simp only [listOneAddZero, LinearMap.comp_apply, ih p]
  | swap _ _ _ => simp only [listOneAddZero, LinearMap.comp_apply, oneAddZeroLM_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ p).trans (ih₂ p)

private theorem listOneAddZero_append {R : Type*} [CommRing R] {N : ℕ} (l₁ l₂ : List (Fin N))
    (p : MvPolynomial (Fin N) R) :
    listOneAddZero (l₁ ++ l₂) p = listOneAddZero l₁ (listOneAddZero l₂ p) := by
  induction l₁ with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, listOneAddZero, LinearMap.comp_apply, ih]

private theorem chiPencil_update_entry {D N : ℕ} {B₀ : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (H : Fin N → Matrix (Fin D) (Fin D) (Quaternion ℝ)) (k : Fin N)
    (Y : Matrix (Fin D) (Fin D) (Quaternion ℝ)) (r c : Fin (2 * D)) :
    let M₀ := Matrix.stdSkew (R := MvPolynomial (Fin N) ℂ) D *
      ((chiMat B₀).map MvPolynomial.C + ∑ j ∈ Finset.univ.erase k,
        (MvPolynomial.X j : MvPolynomial (Fin N) ℂ) • (chiMat (H j)).map MvPolynomial.C)
    let bMat := (Matrix.stdSkew (R := ℂ) D * chiMat Y).map
      (MvPolynomial.C : ℂ →+* MvPolynomial (Fin N) ℂ)
    (Matrix.stdSkew (R := MvPolynomial (Fin N) ℂ) D * chiPencil B₀ (Function.update H k Y)) r c =
      M₀ r c + MvPolynomial.X k * bMat r c := by
  intro M₀ bMat
  let Cφ : ℂ →+* MvPolynomial (Fin N) ℂ := MvPolynomial.C
  have hsum : (∑ j : Fin N, (MvPolynomial.X j : MvPolynomial (Fin N) ℂ) •
      (chiMat (Function.update H k Y j)).map Cφ) =
      (∑ j ∈ Finset.univ.erase k, (MvPolynomial.X j : MvPolynomial (Fin N) ℂ) •
        (chiMat (H j)).map Cφ) +
      (MvPolynomial.X k : MvPolynomial (Fin N) ℂ) • (chiMat Y).map Cφ := by
    rw [← Finset.add_sum_erase _ _ (mem_univ k), Function.update_self, add_comm]
    refine congrArg (· + _) (sum_congr rfl fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hpen : chiPencil B₀ (Function.update H k Y) =
      ((chiMat B₀).map Cφ + ∑ j ∈ Finset.univ.erase k,
        (MvPolynomial.X j : MvPolynomial (Fin N) ℂ) • (chiMat (H j)).map Cφ) +
      (MvPolynomial.X k : MvPolynomial (Fin N) ℂ) • (chiMat Y).map Cφ := by
    rw [chiPencil, hsum, ← add_assoc]
  have hsk : (Matrix.stdSkew (R := MvPolynomial (Fin N) ℂ) D * (chiMat Y).map Cφ) r c =
      bMat r c := by
    dsimp only [bMat, Matrix.map_apply, Matrix.mul_apply]; rw [map_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [Matrix.stdSkew, Matrix.of_apply, map_mul]
    split_ifs <;> simp [Cφ]
  rw [hpen, Matrix.mul_add, Matrix.add_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, hsk]

private theorem oneAddZeroLM_wick_update_sum {D N : ℕ} {B₀ : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (H : Fin N → Matrix (Fin D) (Fin D) (Quaternion ℝ)) (k : Fin N)
    {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∑ a : α, w a = 1)
    (Z : α → Matrix (Fin D) (Fin D) (Quaternion ℝ)) (xs : List (Fin (2 * D))) :
    let M₀ := Matrix.stdSkew (R := MvPolynomial (Fin N) ℂ) D *
      ((chiMat B₀).map MvPolynomial.C + ∑ j ∈ Finset.univ.erase k,
        (MvPolynomial.X j : MvPolynomial (Fin N) ℂ) • (chiMat (H j)).map MvPolynomial.C)
    let bMat (Y : Matrix (Fin D) (Fin D) (Quaternion ℝ)) :=
      (Matrix.stdSkew (R := ℂ) D * chiMat Y).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin N) ℂ)
    ∑ a : α, (w a : ℂ) • oneAddZeroLM k (Cslib.Pfaffian.wick
      (fun u v => M₀ u v + MvPolynomial.X k * bMat (Z a) u v) xs) =
    oneAddZeroLM k (Cslib.Pfaffian.wick
      (fun u v => M₀ u v + MvPolynomial.X k * bMat (∑ a : α, w a • Z a) u v) xs) := by
  intro M₀ bMat
  let E (Y : Matrix (Fin D) (Fin D) (Quaternion ℝ)) (u v : Fin (2 * D)) : MvPolynomial (Fin N) ℂ :=
    M₀ u v + MvPolynomial.X k * bMat Y u v
  let M₀z (u v : Fin (2 * D)) : MvPolynomial (Fin N) ℂ := evalZeroVar k (M₀ u v)
  have hpd_M0 r c : MvPolynomial.pderiv k (M₀ r c) = 0 := by
    simp only [M₀, Matrix.mul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, map_sum]
    refine sum_eq_zero fun x _ => ?_
    have hstd : MvPolynomial.pderiv k (Matrix.stdSkew (R := MvPolynomial (Fin N) ℂ) D r x) = 0 := by
      simp only [Matrix.stdSkew, Matrix.of_apply]; split_ifs <;> simp
    rw [MvPolynomial.pderiv_mul, hstd, zero_mul, zero_add, map_add, MvPolynomial.pderiv_C,
      zero_add, map_sum]
    exact mul_eq_zero_of_right _ (sum_eq_zero fun j hj => by
      simp [MvPolynomial.pderiv_X, Finset.ne_of_mem_erase hj])
  have hev_E (Y) (u v : Fin (2 * D)) : evalZeroVar k (E Y u v) = M₀z u v := by
    simp [E, M₀z, evalZeroVar]
  have hpd_E (Y) (u v : Fin (2 * D)) :
      evalZeroVar k (MvPolynomial.pderiv k (E Y u v)) = bMat Y u v := by
    dsimp only [E]
    rw [map_add, hpd_M0, zero_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      Pi.single_apply, ite_eq_left rfl, one_mul]
    dsimp only [bMat, evalZeroVar]
    rw [Matrix.map_apply, MvPolynomial.pderiv_C, mul_zero, add_zero, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq]
  have hev_wick (Y) (ys : List (Fin (2 * D))) :
      evalZeroVar k (Cslib.Pfaffian.wick (E Y) ys) = Cslib.Pfaffian.wick M₀z ys := by
    change (evalZeroVar k).toRingHom (Cslib.Pfaffian.wick (E Y) ys) = _
    rw [Cslib.Pfaffian.map_wick (evalZeroVar k).toRingHom (E Y) ys]
    refine congrArg (fun f => Cslib.Pfaffian.wick f ys) (funext fun u => funext fun v => ?_)
    exact hev_E Y u v
  have hbMat_sum (u v : Fin (2 * D)) :
      ∑ a : α, (w a : ℂ) • bMat (Z a) u v = bMat (∑ a : α, w a • Z a) u v := by
    have hlhs : ∑ a : α, (w a : ℂ) • bMat (Z a) u v =
        ∑ a : α, MvPolynomial.C (w a : ℂ) * bMat (Z a) u v :=
      sum_congr rfl fun a _ => by rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [hlhs]; dsimp only [bMat]
    rw [chiMat_sum, Matrix.mul_sum, Matrix.map_apply, Matrix.sum_apply, map_sum]
    exact sum_congr rfl fun a _ => by
      rw [chiMat_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.map_apply]
  have hpd_wick : ∀ (n : ℕ) (ys : List (Fin (2 * D))), ys.length ≤ n →
      ∑ a : α, (w a : ℂ) •
          evalZeroVar k (MvPolynomial.pderiv k (Cslib.Pfaffian.wick (E (Z a)) ys)) =
        evalZeroVar k
          (MvPolynomial.pderiv k (Cslib.Pfaffian.wick (E (∑ a : α, w a • Z a)) ys)) := by
    intro n
    induction n with
    | zero =>
      intro ys hlen
      have hnil : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rw [Cslib.Pfaffian.wick_nil]
      simp
    | succ n ih =>
      intro ys hlen
      rcases ys with _ | ⟨x, ys⟩
      · rw [Cslib.Pfaffian.wick_nil]
        simp
      · have hterm (Y) :
            evalZeroVar k (MvPolynomial.pderiv k (Cslib.Pfaffian.wick (E Y) (x :: ys))) =
              ∑ i : Fin ys.length, (-1 : MvPolynomial (Fin N) ℂ) ^ (i : ℕ) *
                (bMat Y x ys[i] * Cslib.Pfaffian.wick M₀z (ys.eraseIdx i) +
                  M₀z x ys[i] *
                    evalZeroVar k (MvPolynomial.pderiv k
                      (Cslib.Pfaffian.wick (E Y) (ys.eraseIdx i)))) := by
          rw [Cslib.Pfaffian.wick_cons_eq_sum, map_sum, map_sum]
          refine sum_congr rfl fun i _ => ?_
          have h1 : (-1 : MvPolynomial (Fin N) ℂ) ^ (i : ℕ) * E Y x ys[i] *
              Cslib.Pfaffian.wick (E Y) (ys.eraseIdx i) =
              MvPolynomial.C ((-1 : ℂ) ^ (i : ℕ)) *
                (E Y x ys[i] * Cslib.Pfaffian.wick (E Y) (ys.eraseIdx i)) := by
            simp only [map_pow, map_neg, map_one]; ring
          rw [h1, MvPolynomial.pderiv_C_mul, map_mul,
            show evalZeroVar k (MvPolynomial.C ((-1 : ℂ) ^ (i : ℕ))) =
              (-1 : MvPolynomial (Fin N) ℂ) ^ (i : ℕ) from by simp [evalZeroVar],
            MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hpd_E, hev_wick, hev_E]
        simp_rw [hterm, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => ?_
        have ih_i := ih (ys.eraseIdx i) (by
          rw [List.length_eraseIdx_of_lt i.isLt]
          simp only [List.length_cons] at hlen; omega)
        have hre (a : α) : (w a : ℂ) • ((-1 : MvPolynomial (Fin N) ℂ) ^ (i : ℕ) *
            (bMat (Z a) x ys[i] * Cslib.Pfaffian.wick M₀z (ys.eraseIdx i) +
              M₀z x ys[i] * evalZeroVar k (MvPolynomial.pderiv k
                (Cslib.Pfaffian.wick (E (Z a)) (ys.eraseIdx i))))) =
            ((-1 : MvPolynomial (Fin N) ℂ) ^ (i : ℕ) * Cslib.Pfaffian.wick M₀z (ys.eraseIdx i)) *
              ((w a : ℂ) • bMat (Z a) x ys[i]) +
            ((-1 : MvPolynomial (Fin N) ℂ) ^ (i : ℕ) * M₀z x ys[i]) *
              ((w a : ℂ) • evalZeroVar k (MvPolynomial.pderiv k
                (Cslib.Pfaffian.wick (E (Z a)) (ys.eraseIdx i)))) := by
          simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
          ring
        simp_rw [hre, Finset.sum_add_distrib, ← Finset.mul_sum, hbMat_sum, ih_i]
        ring
  have hwC : (∑ a : α, (w a : ℂ)) = 1 := by rw [← Complex.ofReal_sum, hw, Complex.ofReal_one]
  calc ∑ a : α, (w a : ℂ) • oneAddZeroLM k (Cslib.Pfaffian.wick (E (Z a)) xs)
      = ∑ a : α, ((w a : ℂ) • Cslib.Pfaffian.wick M₀z xs + (w a : ℂ) •
          evalZeroVar k (MvPolynomial.pderiv k (Cslib.Pfaffian.wick (E (Z a)) xs))) := by
        refine sum_congr rfl fun a _ => ?_
        rw [oneAddZeroLM_apply, map_add, hev_wick, smul_add]
    _ = (∑ a : α, (w a : ℂ)) • Cslib.Pfaffian.wick M₀z xs + ∑ a : α, (w a : ℂ) •
          evalZeroVar k (MvPolynomial.pderiv k (Cslib.Pfaffian.wick (E (Z a)) xs)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_smul]
    _ = oneAddZeroLM k (Cslib.Pfaffian.wick (E (∑ a : α, w a • Z a)) xs) := by
        rw [hwC, one_smul, hpd_wick xs.length xs le_rfl, oneAddZeroLM_apply, map_add, hev_wick]

theorem oneAddZeroLM_qdetMvPoly_sum {D N : ℕ} {B₀ : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    {H : Fin N → Matrix (Fin D) (Fin D) (Quaternion ℝ)} (hB₀ : IsQuatHerm B₀)
    (hH : ∀ i, IsQuatHerm (H i)) (k : Fin N) {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∑ a : α, w a = 1) (Z : α → Matrix (Fin D) (Fin D) (Quaternion ℝ))
    (hZ : ∀ a, IsQuatHerm (Z a)) :
    ∑ a : α, w a • oneAddZeroLM k (qdetMvPoly B₀ (Function.update H k (Z a))) =
      oneAddZeroLM k (qdetMvPoly B₀ (Function.update H k (∑ a : α, w a • Z a))) := by
  apply MvPolynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  let Zs := ∑ a : α, w a • Z a
  have hZs : IsQuatHerm Zs := isQuatHerm_sum univ fun a _ => isQuatHerm_smul (w a) (hZ a)
  have hHa (a : α) : ∀ i, IsQuatHerm (Function.update H k (Z a) i) := fun i => by
    by_cases hik : i = k <;> simp [Function.update, hik, hZ a, hH i]
  have hHs : ∀ i, IsQuatHerm (Function.update H k Zs i) := fun i => by
    by_cases hik : i = k <;> simp [Function.update, hik, hZs, hH i]
  have hmap_sm (c : ℝ) (q : MvPolynomial (Fin N) ℝ) : MvPolynomial.map (algebraMap ℝ ℂ) (c • q) =
      (c : ℂ) • MvPolynomial.map (algebraMap ℝ ℂ) q := by simp [Algebra.smul_def]
  rw [map_sum]; simp_rw [hmap_sm, oneAddZeroLM_map, map_qdetMvPoly_eq_qdet hB₀ (hHa _)]
  rw [map_qdetMvPoly_eq_qdet hB₀ hHs]
  simp_rw [qdet, Matrix.pfaffian, chiPencil_update_entry H k]
  exact oneAddZeroLM_wick_update_sum H k w hw Z (List.finRange (2 * D))

/-- Normalized sign-flip polynomial `(-1)^D * p(-X)`. -/
@[expose] noncomputable def negFlipPoly (D : ℕ) (p : Polynomial ℝ) : Polynomial ℝ :=
  ((-1 : ℝ) ^ D • p).comp (-Polynomial.X)

theorem negFlipPoly_spec (D : ℕ) {p : Polynomial ℝ} (hp : p.Monic) (hdeg : p.natDegree = D) :
    (negFlipPoly D p).Monic ∧ (negFlipPoly D p).natDegree = D ∧
      ∀ y : ℝ, (negFlipPoly D p).eval y = (-1 : ℝ) ^ D * p.eval (-y) := by
  have hC : ((-1 : ℝ) ^ D • p) = Polynomial.C ((-1 : ℝ) ^ D) * p := by
    ext n; rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_C_mul, smul_eq_mul]
  have hnd : ((-1 : ℝ) ^ D • p).natDegree = D := by
    rw [hC, Polynomial.natDegree_C_mul (pow_ne_zero D (by norm_num)), hdeg]
  have hlc : ((-1 : ℝ) ^ D • p).leadingCoeff = (-1 : ℝ) ^ D := by
    rw [Polynomial.leadingCoeff, hnd, AddMonoidAlgebra.coeff_smul_apply, ← hdeg,
      ← Polynomial.leadingCoeff, hp.leadingCoeff, smul_eq_mul, mul_one]
  refine ⟨?_, ?_, fun y => by simp [negFlipPoly, Polynomial.eval_comp, smul_eq_mul]⟩
  · dsimp only [negFlipPoly]
    rw [Polynomial.Monic,
      Polynomial.leadingCoeff_comp (by simp : (-Polynomial.X : Polynomial ℝ).natDegree ≠ 0),
      hlc, hnd]; simp [← mul_pow]
  · dsimp only [negFlipPoly]; rw [Polynomial.natDegree_comp, hnd]; simp

private theorem deg_le_one_oneAddZeroLM {R : Type*} [CommRing R] {N : ℕ} {k j : Fin N}
    {p : MvPolynomial (Fin N) R} (hjk : j ≠ k) (hp : ∀ m ∈ p.support, m j ≤ 1) :
    ∀ m ∈ (oneAddZeroLM k p).support, m j ≤ 1 := fun m hm => by
  rcases (support_oneAddZeroLM_subset k p hm).2 with h | h
  · exact hp m h
  · have h1 := hp _ h; simpa [Finsupp.single_apply, hjk] using h1

private theorem expect_qdet_cons_step {D M : ℕ} {A₀ : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hA₀ : IsQuatHerm A₀) {ι : Fin M → Type*} [∀ i, Fintype (ι i)] (prob : ∀ i, ι i → ℝ)
    (hprob_sum : ∀ i, ∑ a : ι i, prob i a = 1) (vec : ∀ i, ι i → Fin D → Quaternion ℝ)
    (k : Fin M) (ks : List (Fin M)) (hk_ks : k ∉ ks) (g : ∀ i : Fin M, ι i) :
    let H : Fin M → Matrix (Fin D) (Fin D) (Quaternion ℝ) :=
      fun i => ∑ a : ι i, prob i a • quatOuter (vec i a) (vec i a)
    ∑ a : ι k, (∏ i : Fin M, prob i (Function.update g k a i)) •
        listOneAddZero ((List.finRange M).map Fin.succ)
          (qdetMvPoly A₀ (Fin.cons 1 (fun i => if i ∈ k :: ks then
            quatOuter (vec i (Function.update g k a i))
              (vec i (Function.update g k a i)) else H i))) =
      ∑ a : ι k, (∏ i : Fin M, prob i (Function.update g k a i)) •
        listOneAddZero ((List.finRange M).map Fin.succ)
          (qdetMvPoly A₀ (Fin.cons 1 (fun i => if i ∈ ks then
            quatOuter (vec i (Function.update g k a i))
              (vec i (Function.update g k a i)) else H i))) := by
  classical
  intro H
  have hH : ∀ i : Fin M, IsQuatHerm (H i) := fun i =>
    isQuatHerm_sum univ fun a _ => isQuatHerm_smul (prob i a) (isQuatHerm_quatOuter (vec i a))
  let rest : List (Fin (M + 1)) := ((List.finRange M).erase k).map Fin.succ
  have hperm : ((List.finRange M).map Fin.succ).Perm (rest ++ [k.succ]) :=
    ((List.perm_cons_erase (List.mem_finRange k)).map Fin.succ).trans
      (by simpa [rest] using (List.perm_middle (l₁ := rest) (l₂ := []) (a := k.succ)).symm)
  let mix_g : Fin M → Matrix (Fin D) (Fin D) (Quaternion ℝ) :=
    fun i => if i ∈ ks then quatOuter (vec i (g i)) (vec i (g i)) else H i
  have hcons_upd (Z : Matrix (Fin D) (Fin D) (Quaternion ℝ)) :
      Fin.cons (α := fun _ => Matrix (Fin D) (Fin D) (Quaternion ℝ)) 1 (Function.update mix_g k Z) =
        Function.update (Fin.cons (α := fun _ => Matrix (Fin D) (Fin D) (Quaternion ℝ)) 1 mix_g)
          k.succ Z := by
    ext1 i; cases i using Fin.cases with
    | zero => simp [Function.update, (Fin.succ_ne_zero k).symm]
    | succ j => by_cases hjk : j = k <;> simp [Function.update, hjk]
  have hLHS (a : ι k) : (fun i => if i ∈ k :: ks then
      quatOuter (vec i (Function.update g k a i)) (vec i (Function.update g k a i)) else H i) =
      Function.update mix_g k (quatOuter (vec k a) (vec k a)) := funext fun i => by
    by_cases hik : i = k
    · subst hik; simp [Function.update]
    · simp [hik, mix_g]
  have hRHS (a : ι k) : (fun i => if i ∈ ks then
      quatOuter (vec i (Function.update g k a i)) (vec i (Function.update g k a i)) else H i) =
      mix_g := funext fun i => by
    by_cases hik : i = k
    · subst hik; simp [hk_ks, mix_g]
    · simp [Function.update_of_ne hik, mix_g]
  have hprod (a : ι k) : (∏ i : Fin M, prob i (Function.update g k a i)) =
      prob k a * ∏ j ∈ Finset.univ.erase k, prob j (g j) := by
    rw [← Finset.mul_prod_erase _ _ (mem_univ k), Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  simp_rw [hLHS, hRHS, hprod, hcons_upd, listOneAddZero_perm hperm, listOneAddZero_append,
    listOneAddZero, LinearMap.comp_apply, LinearMap.id_apply, mul_smul,
    smul_comm (prob k _) (∏ j ∈ Finset.univ.erase k, prob j (g j)), ← Finset.smul_sum]
  refine congrArg ((∏ j ∈ Finset.univ.erase k, prob j (g j)) • ·) ?_
  have hsum_in : ∑ a : ι k, prob k a • (listOneAddZero rest) ((oneAddZeroLM k.succ) (qdetMvPoly A₀
        (Function.update (Fin.cons 1 mix_g) k.succ (quatOuter (vec k a) (vec k a))))) =
      (listOneAddZero rest) (∑ a : ι k, prob k a • (oneAddZeroLM k.succ) (qdetMvPoly A₀
        (Function.update (Fin.cons 1 mix_g) k.succ (quatOuter (vec k a) (vec k a))))) := by
    rw [map_sum]; exact sum_congr rfl fun a _ => (LinearMap.map_smul _ _ _).symm
  rw [hsum_in, oneAddZeroLM_qdetMvPoly_sum hA₀ (Fin.cases (isQuatHerm_one D) fun i => by
        simp only [Fin.cons_succ, mix_g]; split_ifs
        exacts [isQuatHerm_quatOuter _, hH i]) k.succ
      (prob k) (hprob_sum k) (fun a => quatOuter (vec k a) (vec k a))
      (fun a => isQuatHerm_quatOuter (vec k a)), ← hcons_upd,
    show Function.update mix_g k (H k) = mix_g from
      Function.update_eq_self_iff.mpr (by simp [mix_g, hk_ks])]
  rw [← Finset.sum_smul, hprob_sum k, one_smul]

private theorem expect_qdet_list_invariant {D M : ℕ} {A₀ : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hA₀ : IsQuatHerm A₀) {ι : Fin M → Type*} [∀ i, Fintype (ι i)] (prob : ∀ i, ι i → ℝ)
    (hprob_sum : ∀ i, ∑ a : ι i, prob i a = 1) (vec : ∀ i, ι i → Fin D → Quaternion ℝ)
    (l : List (Fin M)) (hl : l.Nodup) :
    let H : Fin M → Matrix (Fin D) (Fin D) (Quaternion ℝ) :=
      fun i => ∑ a : ι i, prob i a • quatOuter (vec i a) (vec i a)
    ∑ f : ∀ i : Fin M, ι i, (∏ i : Fin M, prob i (f i)) •
        listOneAddZero ((List.finRange M).map Fin.succ)
          (qdetMvPoly A₀ (Fin.cons 1 (fun i => if i ∈ l then
            quatOuter (vec i (f i)) (vec i (f i)) else H i))) =
      listOneAddZero ((List.finRange M).map Fin.succ) (qdetMvPoly A₀ (Fin.cons 1 H)) := by
  classical
  intro H; induction l with
  | nil =>
    have hprod : ∑ f : ∀ i : Fin M, ι i, ∏ i : Fin M, prob i (f i) = 1 := by
      rw [← Fintype.prod_sum (fun i a => prob i a)]; exact Finset.prod_eq_one fun i _ => hprob_sum i
    have hmix : ∀ f : ∀ i : Fin M, ι i, (fun i => if i ∈ ([] : List (Fin M)) then
        quatOuter (vec i (f i)) (vec i (f i)) else H i) = H := fun _ => funext fun _ => by simp
    simp_rw [hmix, ← Finset.sum_smul, hprod, one_smul]
  | cons k ks ih =>
    obtain ⟨hk_ks, hks_nd⟩ := List.nodup_cons.mp hl
    have hne_i : Nonempty (ι k) := by
      by_contra hne; rw [not_nonempty_iff] at hne; have := hprob_sum k; simp at this
    obtain ⟨a₀⟩ := hne_i
    let e : ι k × {g : ∀ i : Fin M, ι i // g k = a₀} ≃ (∀ i : Fin M, ι i) :=
      { toFun := fun p => Function.update p.2.val k p.1
        invFun := fun f => (f k, ⟨Function.update f k a₀, Function.update_self k a₀ f⟩)
        left_inv := fun ⟨a, ⟨g, hg⟩⟩ => Prod.ext (Function.update_self k a g)
          (Subtype.ext (funext fun i => by
            by_cases hik : i = k
            · subst hik; dsimp only; rw [Function.update_self, hg]
            · simp [Function.update_of_ne hik]))
        right_inv := fun f => funext fun i => by by_cases hik : i = k <;> simp [hik] }
    let G : (∀ i : Fin M, ι i) → MvPolynomial (Fin (M + 1)) ℝ := fun f =>
      (∏ i : Fin M, prob i (f i)) • listOneAddZero ((List.finRange M).map Fin.succ)
        (qdetMvPoly A₀ (Fin.cons 1 (fun i => if i ∈ ks then
          quatOuter (vec i (f i)) (vec i (f i)) else H i)))
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    refine (sum_congr rfl fun g _ =>
      expect_qdet_cons_step hA₀ prob hprob_sum vec k ks hk_ks g.val).trans ?_
    rw [Finset.sum_comm]; change ∑ a, ∑ g, G (e (a, g)) = _
    rw [← Fintype.sum_prod_type (f := fun p => G (e p)), Equiv.sum_comp e G]
    exact ih hks_nd

private theorem listOneAddZero_eq_foldr_evalOneVar {D M : ℕ}
    {A₀ : Matrix (Fin D) (Fin D) (Quaternion ℝ)} (hA₀ : IsQuatHerm A₀)
    (w : Fin M → Fin D → Quaternion ℝ) (l : List (Fin (M + 1))) (hl : ∀ k ∈ l, k ≠ 0) :
    listOneAddZero l (qdetMvPoly A₀ (Fin.cons 1 (fun i => quatOuter (w i) (w i)))) =
      l.foldr (fun k q => evalOneVar k q)
        (qdetMvPoly A₀ (Fin.cons 1 (fun i => quatOuter (w i) (w i)))) := by
  let W : Fin M → Matrix (Fin D) (Fin D) (Quaternion ℝ) := fun i => quatOuter (w i) (w i)
  have hW : ∀ i, IsQuatHerm (W i) := fun i => isQuatHerm_quatOuter (w i)
  have hdeg : ∀ (l' : List (Fin (M + 1))), (∀ k ∈ l', k ≠ 0) → ∀ (j : Fin (M + 1)), j ≠ 0 →
      ∀ m ∈ (listOneAddZero l' (qdetMvPoly A₀ (Fin.cons 1 W))).support, m j ≤ 1 := by
    intro l'; induction l' with
    | nil =>
      intro _ j hj m hm; cases j using Fin.cases with
      | zero => exact absurd rfl hj
      | succ i =>
        exact qdetMvPoly_deg_le_one hA₀ (Fin.cases (isQuatHerm_one D) hW) i.succ (w i) rfl m hm
    | cons k ks ih =>
      intro hk j hj m hm
      have ih' := ih (fun a ha => hk a (List.mem_cons_of_mem _ ha))
      by_cases hjk : j = k
      · subst hjk; exact Nat.le_succ_of_le (le_of_eq (support_oneAddZeroLM_subset j _ hm).1)
      · exact deg_le_one_oneAddZeroLM hjk (ih' j hj) m hm
  induction l with
  | nil => rfl
  | cons k ks ih =>
    rw [listOneAddZero, LinearMap.comp_apply, List.foldr_cons,
      oneAddZeroLM_eq_evalOneVar_of_deg_le_one
        (hdeg ks (fun a ha => hl a (List.mem_cons_of_mem _ ha)) k (hl k (by simp))),
      ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))]

private theorem eval_evalOneVar {N : ℕ} (k : Fin N) (x : Fin N → ℝ) (q : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.eval x (evalOneVar k q) = MvPolynomial.eval (Function.update x k 1) q := by
  induction q using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ hp hr => simp only [map_add, hp, hr]
  | mul_X _ j hp =>
    rw [map_mul, MvPolynomial.eval_mul, MvPolynomial.eval_mul, hp]; congr 1
    by_cases hjk : j = k
    · subst hjk; simp [evalOneVar]
    · simp [evalOneVar, hjk]

private theorem eval_oneAddZeroLM_cons_one_quatOuter {D M : ℕ}
    {A₀ : Matrix (Fin D) (Fin D) (Quaternion ℝ)} (hA₀ : IsQuatHerm A₀)
    (w : Fin M → Fin D → Quaternion ℝ) (y : ℝ) :
    let W : Fin M → Matrix (Fin D) (Fin D) (Quaternion ℝ) := fun i => quatOuter (w i) (w i)
    (-1 : ℝ) ^ D * (mvLine (listOneAddZero ((List.finRange M).map Fin.succ)
        (qdetMvPoly A₀ (Fin.cons 1 W))) 0 0).eval (-y) =
      (qdetCharPoly (A₀ + ∑ i : Fin M, quatOuter (w i) (w i))).eval y := by
  intro W; have hW : ∀ i, IsQuatHerm (W i) := fun i => isQuatHerm_quatOuter (w i)
  rw [listOneAddZero_eq_foldr_evalOneVar hA₀ w _ (fun k hk => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk; exact Fin.succ_ne_zero i)]
  have hev_fold : ∀ (ks : List (Fin M)) (q : MvPolynomial (Fin (M + 1)) ℝ) (x : Fin (M + 1) → ℝ),
      MvPolynomial.eval x ((ks.map Fin.succ).foldr (fun k q => evalOneVar k q) q) =
        MvPolynomial.eval (fun j => if j = 0 then x 0 else
          if ∃ i ∈ ks, j = i.succ then 1 else x j) q := by
    intro ks q; induction ks with
    | nil =>
      intro x; refine congrArg (fun v => MvPolynomial.eval v q) (funext fun j => ?_)
      by_cases hj : j = 0 <;> simp [hj]
    | cons k ks ih =>
      intro x; rw [List.map_cons, List.foldr_cons, eval_evalOneVar, ih]
      refine congrArg (fun v => MvPolynomial.eval v q) (funext fun j => ?_)
      cases j using Fin.cases with
      | zero => simp [(Fin.succ_ne_zero k).symm]
      | succ i => by_cases hik : i = k <;> simp [hik]
  apply Complex.ofReal_injective
  have hA := isQuatHerm_add hA₀ (isQuatHerm_sum univ fun i _ => hW i)
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    eval_mvLine, hev_fold, (qdetCharPoly_spec hA).2.2.2.2.2 y]
  have hx_eq : (fun j : Fin (M + 1) =>
      if j = 0 then Function.update (0 : Fin (M + 1) → ℝ) 0 (-y) 0
      else if ∃ i ∈ List.finRange M, j = i.succ then 1 else
        Function.update (0 : Fin (M + 1) → ℝ) 0 (-y) j) = Fin.cons (-y) (1 : Fin M → ℝ) := by
    ext j; cases j using Fin.cases with | zero => simp | succ i => simp [List.mem_finRange]
  rw [hx_eq, eval_qdetMvPoly hA₀ (Fin.cases (isQuatHerm_one D) hW)]
  have hneg : qdet ((y : ℂ) • 1 - chiMat (A₀ + ∑ i : Fin M, W i)) =
      (-1 : ℂ) ^ D * qdet (-((y : ℂ) • 1 - chiMat (A₀ + ∑ i : Fin M, W i))) := by
    rw [← neg_one_smul ℂ ((y : ℂ) • 1 - _), qdet_smul, ← mul_assoc, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hneg]; congr 2; rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Pi.one_apply, one_smul, chiMat_add, chiMat_sum,
    chiMat_smul, chiMat_one, W]
  ext a b; simp; ring

theorem expect_qdetCharPoly_eq_fold {D M : ℕ} {A₀ : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hA₀ : IsQuatHerm A₀) {ι : Fin M → Type*} [∀ i, Fintype (ι i)] (prob : ∀ i, ι i → ℝ)
    (hprob_sum : ∀ i, ∑ a : ι i, prob i a = 1) (vec : ∀ i, ι i → Fin D → Quaternion ℝ) :
    let H : Fin M → Matrix (Fin D) (Fin D) (Quaternion ℝ) :=
      fun i => ∑ a : ι i, prob i a • quatOuter (vec i a) (vec i a)
    ∑ f : ∀ i : Fin M, ι i, (∏ i : Fin M, prob i (f i)) •
        qdetCharPoly (A₀ + ∑ i : Fin M, quatOuter (vec i (f i)) (vec i (f i))) =
      negFlipPoly D (mvLine (listOneAddZero ((List.finRange M).map Fin.succ)
        (qdetMvPoly A₀ (Fin.cons 1 H))) 0 0) := by
  intro H
  let L : MvPolynomial (Fin (M + 1)) ℝ →ₗ[ℝ] Polynomial ℝ :=
    { toFun := fun q => negFlipPoly D (mvLine q 0 0)
      map_add' := fun p q => Polynomial.funext fun y => by
        simp [negFlipPoly, Polynomial.eval_comp, eval_mvLine, smul_eq_mul]; ring
      map_smul' := fun r p => Polynomial.funext fun y => by
        simp [negFlipPoly, Polynomial.eval_comp, eval_mvLine, smul_eq_mul]; ring }
  have hL := congrArg L (expect_qdet_list_invariant hA₀ prob hprob_sum vec (List.finRange M)
    (List.nodup_finRange M))
  simp only [map_sum, LinearMap.map_smul, L, LinearMap.coe_mk, AddHom.coe_mk] at hL
  rw [← hL]
  refine sum_congr rfl fun f _ =>
    congrArg ((∏ i : Fin M, prob i (f i)) • ·) (Polynomial.funext fun y => ?_)
  let Wf := fun i => quatOuter (vec i (f i)) (vec i (f i))
  rw [show (fun i => if i ∈ List.finRange M then Wf i else H i) = Wf from funext fun _ => by simp,
    show (negFlipPoly D (mvLine (listOneAddZero ((List.finRange M).map Fin.succ)
      (qdetMvPoly A₀ (Fin.cons 1 Wf))) 0 0)).eval y = (-1 : ℝ) ^ D * (mvLine (listOneAddZero
      ((List.finRange M).map Fin.succ) (qdetMvPoly A₀ (Fin.cons 1 Wf))) 0 0).eval (-y) from by
      simp [negFlipPoly, Polynomial.eval_comp, smul_eq_mul]]
  exact (eval_oneAddZeroLM_cons_one_quatOuter hA₀ (fun i => vec i (f i)) y).symm

end ExpectationIdentity

end Cslib.QuatMatrix
