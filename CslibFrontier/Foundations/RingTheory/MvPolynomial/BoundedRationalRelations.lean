/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bounded relations among rational functions

Rectangular sets of monomials give a degree bound for a polynomial relation among
rational functions in fewer variables. The same bound applies to a relation on
the image of a hypersurface: include its defining function in the family, remove
the lowest power of its indeterminate, and retain the resulting constant
coefficient in that indeterminate.

## Main definitions

* `rationalRelationDegreeBound` gives the cutoff for the monomial count.

## Main results

* `exists_bounded_rational_relation` bounds the degree of a relation via
  `rationalRelationDegreeBound`.
* `exists_bounded_relation_mod_span_singleton` gives a relation modulo one equation.
-/

public section

namespace MvPolynomial

open Finset

variable {k : Type*} [Field k]

/-- The degree budget obtained by counting monomials with bounded individual exponents.
Here `h` counts the independent variables, `r` counts the functions, and `D` bounds
the degrees of their common denominator and all numerators. -/
@[expose] def rationalRelationDegreeBound (h r D : ℕ) : ℕ :=
  r * ((D * r + 1) ^ h + 1)

private theorem finrank_restrictDegree_eq {σ : Type*} [Fintype σ] (N : ℕ) :
    Module.finrank k (restrictDegree σ k N) = (N + 1) ^ Fintype.card σ := by
  classical
  let e : {m : σ →₀ ℕ // ∀ j, m j ≤ N} ≃ (σ → Fin (N + 1)) :=
    { toFun := fun m j => ⟨m.val j, Nat.lt_succ_of_le (m.property j)⟩
      invFun := fun v => ⟨Finsupp.equivFunOnFinite.symm (fun j => (v j).val),
        fun j => Nat.le_of_lt_succ (v j).isLt⟩
      left_inv := fun m => Subtype.ext (Finsupp.ext fun _ => rfl)
      right_inv := fun v => funext fun _ => Fin.ext rfl }
  unfold restrictDegree
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport k _)]
  change Nat.card {m : σ →₀ ℕ // ∀ j, m j ≤ N} = _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp

/-- When the number of rational functions exceeds the number of variables, they
satisfy a nonzero polynomial relation of explicitly bounded degree. -/
theorem exists_bounded_rational_relation {σ ι L : Type*} [Fintype σ] [Fintype ι]
    [Field L] [Algebra k L] (e : MvPolynomial σ k →ₐ[k] L)
    (P : ι → MvPolynomial σ k) (Q : MvPolynomial σ k) (hQ : e Q ≠ 0)
    (hr : Fintype.card σ < Fintype.card ι) (D : ℕ) (hP : ∀ i, (P i).totalDegree ≤ D)
    (hq : Q.totalDegree ≤ D) :
    ∃ F : MvPolynomial ι k, F ≠ 0 ∧
      F.totalDegree ≤ rationalRelationDegreeBound (Fintype.card σ) (Fintype.card ι) D ∧
      aeval (fun i => e (P i) / e Q) F = 0 := by
  classical
  let M := (D * Fintype.card ι + 1) ^ Fintype.card σ + 1
  let B := Fintype.card ι * M
  let m (v : ι → Fin M) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (v i).val)
  have hmapply (v : ι → Fin M) (i : ι) : m v i = (v i).val := rfl
  let w (v : ι → Fin M) := ∑ i, (v i).val
  have hm (v : ι → Fin M) : (m v).degree = w v := by
    rw [Finsupp.degree_apply]
    exact Finsupp.sum_fintype (m v) (fun _ a => a) (fun _ => rfl)
  have hb (v : ι → Fin M) : w v ≤ B := by
    unfold w B
    exact (sum_le_card_nsmul _ _ M (fun i _ => (v i).isLt.le)).trans_eq (by simp)
  have hmi : Function.Injective m := by
    intro v v' h
    funext i
    exact Fin.ext (DFunLike.congr_fun h i)
  let N (v : ι → Fin M) := (∏ i, P i ^ (v i).val) * Q ^ (B - w v)
  have hND (v : ι → Fin M) : (N v).totalDegree ≤ D * B := by
    have hp : (∏ i, P i ^ (v i).val).totalDegree ≤ ∑ i, D * (v i).val := by
      refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ => ?_)
      exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hP i)).trans_eq (mul_comm ..))
    have hq' : (Q ^ (B - w v)).totalDegree ≤ D * (B - w v) :=
      (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hq).trans_eq (mul_comm ..))
    have hn := (totalDegree_mul (∏ i, P i ^ (v i).val) (Q ^ (B - w v))).trans
      (Nat.add_le_add hp hq')
    simpa only [← mul_sum, ← mul_add, Nat.add_sub_of_le (hb v), w] using hn
  let V (v : ι → Fin M) : restrictDegree σ k (D * B) :=
    ⟨N v, restrictTotalDegree_le_restrictDegree σ k _ ((mem_restrictTotalDegree _ _ _).mpr (hND v))⟩
  have hn : ¬ LinearIndependent k V := by
    intro hi
    have hc := hi.fintype_card_le_finrank
    rw [Fintype.card_fun, Fintype.card_fin, finrank_restrictDegree_eq] at hc
    have hM : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
    have hbound : D * B + 1 ≤ (D * Fintype.card ι + 1) * M := by
      dsimp only [B]
      rw [add_mul, one_mul, mul_assoc]
      exact Nat.add_le_add_left hM _
    have h1 := Nat.pow_le_pow_left hbound (Fintype.card σ)
    have h2 : (D * Fintype.card ι + 1) ^ Fintype.card σ * M ^ Fintype.card σ <
        M ^ (Fintype.card σ + 1) := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (pow_pos (by omega) _)
    have h3 := Nat.pow_le_pow_right (by omega : 0 < M) (Nat.succ_le_of_lt hr)
    rw [mul_pow] at h1
    exact (lt_of_le_of_lt (hc.trans h1) h2).not_ge h3
  obtain ⟨c, hc, v₀, hc₀⟩ := Fintype.not_linearIndependent_iff.mp hn
  have hsum : ∑ v, c v • N v = 0 := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using
      congrArg Subtype.val hc
  let F : MvPolynomial ι k := ∑ v, monomial (m v) (c v)
  refine ⟨F, ?_, ?_, ?_⟩
  · have he : F.coeff (m v₀) = c v₀ := by
      rw [show F = _ from rfl, coeff_sum, sum_eq_single v₀]
      · simp
      · intro v _ hv
        have hne : m v₀ ≠ m v := fun e => hv ((hmi e).symm)
        simp [coeff_monomial, Ne.symm hne]
      · simp
    intro hz
    rw [hz] at he
    exact hc₀ (by simpa using he.symm)
  · apply totalDegree_finsetSum_le
    intro v _
    refine (totalDegree_monomial_le _ _).trans ?_
    change (m v).degree ≤ B
    rw [hm]
    exact hb v
  · let q := e Q
    let y (i : ι) := e (P i) / q
    have hterm (v : ι → Fin M) :
        q ^ B * aeval y (monomial (m v) (c v)) = e (c v • N v) := by
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [hmapply, y, div_pow, prod_div_distrib, prod_pow_eq_pow_sum,
        Algebra.smul_def, map_mul, AlgHom.commutes, N, map_prod, map_pow]
      have hb' : q ^ B = q ^ (B - w v) * q ^ w v := by rw [← pow_add, Nat.sub_add_cancel (hb v)]
      rw [hb']
      change _ = algebraMap k L (c v) * ((∏ i, e (P i) ^ (v i).val) * q ^ (B - w v))
      field_simp [show q ≠ 0 from hQ]
      ring
    have hfull : q ^ B * aeval y F = 0 := by
      rw [show F = _ from rfl, map_sum, mul_sum]
      simp_rw [hterm]
      rw [← map_sum, hsum, map_zero]
    exact (mul_eq_zero.mp hfull).resolve_left (pow_ne_zero _ hQ)


/-- A relation involving a nonzero function `b` gives a relation among the other
functions modulo `b`, with no increase in total degree. -/
theorem exists_relation_mod_span_singleton_of_aeval_eq_zero
    {R ι : Type*} [CommRing R] [IsDomain R] [Algebra k R]
    (f : ι → R) {b : R} (hb : b ≠ 0)
    (F : MvPolynomial (Option ι) k) (hF : F ≠ 0)
    (hzero : aeval (fun i => i.elim b f) F = 0) :
    ∃ G : MvPolynomial ι k, G ≠ 0 ∧ G.totalDegree ≤ F.totalDegree ∧
      aeval f G ∈ Ideal.span {b} := by
  let P := optionEquivLeft k ι F
  have hP : P ≠ 0 := (map_ne_zero_iff _ (optionEquivLeft k ι).injective).mpr hF
  let n := P.natTrailingDegree
  let e : Polynomial (MvPolynomial ι k) →ₐ[k] R := Polynomial.aevalTower (aeval f) b
  have he : e.comp (optionEquivLeft k ι).toAlgHom = aeval (fun i => i.elim b f) := by
    apply algHom_ext
    rintro (_ | i)
    · simp [e]
    · simp [e]
  have hz : e P = 0 := DFunLike.congr_fun he F ▸ hzero
  have hdvd : (Polynomial.X : Polynomial (MvPolynomial ι k)) ^ n ∣ P :=
    Polynomial.X_pow_dvd_iff.mpr (fun _ hi => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi)
  obtain ⟨Q, hQ⟩ := hdvd
  have hqz : e Q = 0 := by
    rw [hQ, map_mul, map_pow, Polynomial.aevalTower_X] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hb)
  have hcoeff : P.coeff n = Q.coeff 0 := by
    rw [hQ]
    simpa only [Nat.zero_add] using Polynomial.coeff_X_pow_mul Q n 0
  refine ⟨P.coeff n, Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP,
    totalDegree_coeff_optionEquivLeft_le k ι F n, ?_⟩
  rw [hcoeff, Ideal.mem_span_singleton]
  have hd := congrArg e (Polynomial.X_mul_divX_add Q)
  rw [map_add, map_mul, Polynomial.aevalTower_X, Polynomial.aevalTower_C, hqz] at hd
  exact ⟨-e Q.divX, (eq_neg_of_add_eq_zero_right hd).trans (mul_neg _ _).symm⟩

/-- A family with at least as many functions as variables admits a bounded relation
modulo a nonzero element defined by a bounded rational function. The functions
are elements of a domain injected in the overfield used to represent their
rational expressions. The relation holds modulo the principal hypersurface ideal. -/
theorem exists_bounded_relation_mod_span_singleton
    {σ ι R L : Type*} [Fintype σ] [Fintype ι] [CommRing R] [IsDomain R] [Algebra k R]
    [Field L] [Algebra k L] (e : MvPolynomial σ k →ₐ[k] L)
    (φ : R →ₐ[k] L) (hφ : Function.Injective φ) (f : ι → R) {b : R} (hb : b ≠ 0)
    (P : Option ι → MvPolynomial σ k) (Q : MvPolynomial σ k) (D : ℕ)
    (hQ : e Q ≠ 0)
    (hr : Fintype.card σ ≤ Fintype.card ι)
    (hP : ∀ i, (P i).totalDegree ≤ D) (hq : Q.totalDegree ≤ D)
    (hfrac : ∀ i : Option ι, φ (i.elim b f) = e (P i) / e Q) :
    ∃ G : MvPolynomial ι k, G ≠ 0 ∧
      G.totalDegree ≤ rationalRelationDegreeBound (Fintype.card σ) (Fintype.card (Option ι)) D ∧
      aeval f G ∈ Ideal.span {b} := by
  obtain ⟨F, hF, hdeg, hf⟩ := exists_bounded_rational_relation e P Q hQ
    (by rw [Fintype.card_option]; omega) D hP hq
  have hz : aeval (fun i => i.elim b f) F = 0 := by
    apply hφ
    rw [map_zero, comp_aeval_apply]
    exact (funext hfrac).symm ▸ hf
  obtain ⟨G, hG, hGdeg, hg⟩ := exists_relation_mod_span_singleton_of_aeval_eq_zero f hb F hF hz
  exact ⟨G, hG, hGdeg.trans hdeg, hg⟩

end MvPolynomial
