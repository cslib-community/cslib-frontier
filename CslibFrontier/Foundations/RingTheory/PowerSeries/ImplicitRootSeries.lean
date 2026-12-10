/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate (Mathlib, Lagrange-Flajolet-Soria implicit root power series)

public import CslibFrontier.Foundations.RingTheory.PowerSeries.FurstenbergDiagonal

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lagrange--Flajolet--Soria Root and Fixed-Point Series

This module derives non-iterative Lagrange--Flajolet--Soria formal series and explicit degree
truncations for implicit power series roots and fixed points (in characteristic zero, arbitrary
characteristic, and positive characteristic $p$) inside `namespace Cslib.RingTheory.PowerSeries`.

## Main results

* `Cslib.RingTheory.PowerSeries.exists_eq_X_one_sub_mul_of_subst_eq_zero`: Weierstrass linear
  division for implicit power series roots.
* `Cslib.RingTheory.PowerSeries.hasFormalSum_implicit_root_pderiv`,
  `Cslib.RingTheory.PowerSeries.hasFormalSum_implicit_root_charZero`,
  `Cslib.RingTheory.PowerSeries.hasFormalSum_fixedPoint_charZero`,
  `Cslib.RingTheory.PowerSeries.trunc_implicit_root_eq_sum`: series and $2 d$-truncated formulas
  for simple power series roots and Stanley's implicit fixed-point equation.
* `Cslib.RingTheory.PowerSeries.hasFormalSum_implicit_root_charP`,
  `Cslib.RingTheory.PowerSeries.trunc_implicit_root_charP_eq_sum`: positive-characteristic series
  and $2 e (d + p^\ell)$ truncation formula for $\varphi(t)^{p^\ell}$.

## References

* [H. Furstenberg, *Algebraic functions over finite fields*][Furstenberg1967].
* [R. P. Stanley, *Enumerative Combinatorics*, Volume 2][Stanley1999].
* [I. M. Gessel, *Lagrange inversion*][Gessel2016].
-/

public section

namespace Cslib.RingTheory.PowerSeries

open Finset Polynomial
open scoped _root_.PowerSeries


/-! ### Implicit root division, Flajolet--Soria series, and degree truncations -/

section ImplicitSeries

private theorem coeff_add_single_X_mul {σ R : Type*} [Semiring R] (d : σ →₀ ℕ) (s : σ)
    (φ : MvPowerSeries σ R) :
    MvPowerSeries.coeff (d + Finsupp.single s 1) (MvPowerSeries.X s * φ) =
      MvPowerSeries.coeff d φ := by
  rw [MvPowerSeries.X_def, add_comm, MvPowerSeries.coeff_add_monomial_mul, one_mul]

private theorem charP_of_ringHom_injective {A B : Type*} [NonAssocSemiring A] [NonAssocSemiring B]
    (f : A →+* B) (hf : Function.Injective f) (p : ℕ) [CharP A p] : CharP B p where
  cast_eq_zero_iff x := by
    rw [← CharP.cast_eq_zero_iff A p x, ← map_natCast f, ← map_zero f, hf.eq_iff]

private lemma subst_add_toMvPowerSeries_zero {τ R : Type*} [CommRing R]
    {v : Fin 2 → MvPowerSeries τ R} (hv : MvPowerSeries.HasSubst v) (φ : R⟦X⟧) :
    (MvPowerSeries.X 1 + φ.toMvPowerSeries (0 : Fin 2)).subst v = v 1 + φ.subst (v 0) := by
  rw [← MvPowerSeries.substAlgHom_apply hv, map_add, MvPowerSeries.substAlgHom_apply hv,
    MvPowerSeries.substAlgHom_apply hv, MvPowerSeries.subst_X hv (1 : Fin 2),
    PowerSeries.toMvPowerSeries_eq_subst,
    subst_powerSeriesSubst hv (_root_.PowerSeries.HasSubst.X (0 : Fin 2)) φ,
    MvPowerSeries.subst_X hv (0 : Fin 2)]

/-- **Weierstrass linear division for power series roots.** Over any commutative ring `R`, if
`P(t, φ(t)) = 0` with `φ(0) = 0`, then `P(t, y) = (y - φ(t)) * Q(t, y)` for a bivariate power
series `Q` satisfying `Q(0, 0) = (∂_y P)(0, 0)`. -/
theorem exists_eq_X_one_sub_mul_of_subst_eq_zero {R : Type*} [CommRing R]
    {P : MvPowerSeries (Fin 2) R} {φ : R⟦X⟧}
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hroot : P.subst ![PowerSeries.X, φ] = 0) :
    ∃ Q : MvPowerSeries (Fin 2) R,
      P = (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) * Q ∧
      MvPowerSeries.constantCoeff Q = MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 P) := by
  have hφ_mv0 : MvPowerSeries.constantCoeff (φ.toMvPowerSeries (0 : Fin 2)) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← bivarIdx_zero_zero,
      coeff_toMvPowerSeries_zero, ite_eq_left rfl, PowerSeries.coeff_zero_eq_constantCoeff, hφ0]
  let vpos : Fin 2 → MvPowerSeries (Fin 2) R :=
    ![MvPowerSeries.X 0, MvPowerSeries.X 1 + φ.toMvPowerSeries (0 : Fin 2)]
  let vneg : Fin 2 → MvPowerSeries (Fin 2) R :=
    ![MvPowerSeries.X 0, MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)]
  have hsub_pos : MvPowerSeries.HasSubst vpos :=
    hasSubst_finTwo (_root_.PowerSeries.HasSubst.X 0)
      ((_root_.PowerSeries.HasSubst.X 1).add
        (_root_.PowerSeries.HasSubst.of_constantCoeff_zero hφ_mv0))
  have hsub_neg : MvPowerSeries.HasSubst vneg :=
    hasSubst_finTwo (_root_.PowerSeries.HasSubst.X 0) (by
      rw [sub_eq_add_neg]
      exact (_root_.PowerSeries.HasSubst.X 1).add
        (_root_.PowerSeries.HasSubst.of_constantCoeff_zero (by simp [hφ_mv0])))
  set P₁ := P.subst vpos
  have hP₁_zero (a : ℕ) : MvPowerSeries.coeff (bivarIdx a 0) P₁ = 0 := by
    let vev : Fin 2 → R⟦X⟧ := ![(PowerSeries.X : R⟦X⟧), 0]
    have hsub_ev : MvPowerSeries.HasSubst vev :=
      hasSubst_finTwo _root_.PowerSeries.HasSubst.X' _root_.PowerSeries.HasSubst.zero'
    have hbiv : bivarIdx a 0 = Finsupp.single 0 a :=
      Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
    rw [hbiv, (coeff_subst_X_zero P₁ a).symm]
    change PowerSeries.coeff a ((MvPowerSeries.subst vev ∘ MvPowerSeries.subst vpos) P) = 0
    rw [MvPowerSeries.subst_comp_subst hsub_pos hsub_ev]
    have hcomp : (fun i : Fin 2 ↦ (vpos i).subst vev) = ![PowerSeries.X, φ] :=
      funext (Fin.forall_fin_two.mpr
        ⟨by simpa [vpos, vev] using MvPowerSeries.subst_X hsub_ev (0 : Fin 2), by
          simpa [vpos, vev, PowerSeries.X_subst] using subst_add_toMvPowerSeries_zero hsub_ev φ⟩)
    rw [hcomp, hroot, map_zero (PowerSeries.coeff a)]
  let Q₁ : MvPowerSeries (Fin 2) R := fun d ↦ MvPowerSeries.coeff (d + Finsupp.single 1 1) P₁
  have hP₁_eq : P₁ = MvPowerSeries.X 1 * Q₁ := by
    ext d
    rw [eq_bivarIdx d]
    cases hb : d 1 with
    | zero =>
      rw [hP₁_zero, MvPowerSeries.coeff_mul]
      symm
      refine Finset.sum_eq_zero fun uv huv ↦ ?_
      rw [HasAntidiagonal.mem_antidiagonal] at huv
      have h1 : uv.1 1 = 0 := by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) huv; simp at this; omega
      rw [MvPowerSeries.coeff_X, ite_eq_right (fun h ↦ by simp [h] at h1), zero_mul]
    | succ b =>
      have hsucc : bivarIdx (d 0) (b + 1) = bivarIdx (d 0) b + Finsupp.single 1 1 := by
        ext i; fin_cases i <;> simp
      rw [hsucc, coeff_add_single_X_mul]; rfl
  let Q := Q₁.subst vneg
  have hP_recover : P₁.subst vneg = P := by
    change (MvPowerSeries.subst vneg ∘ MvPowerSeries.subst vpos) P = P
    rw [MvPowerSeries.subst_comp_subst hsub_pos hsub_neg]
    have hid : (fun i : Fin 2 ↦ (vpos i).subst vneg) = MvPowerSeries.X :=
      funext (Fin.forall_fin_two.mpr
        ⟨by simpa [vpos, vneg] using MvPowerSeries.subst_X hsub_neg (0 : Fin 2), by
          simpa [vpos, vneg, ← PowerSeries.toMvPowerSeries_eq_subst] using
            subst_add_toMvPowerSeries_zero hsub_neg φ⟩)
    rw [hid, MvPowerSeries.subst_self]; rfl
  have hfac : P = (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) * Q := by
    rw [← hP_recover, hP₁_eq, ← MvPowerSeries.substAlgHom_apply hsub_neg]
    simpa [Q, vneg, MvPowerSeries.subst_X hsub_neg (1 : Fin 2)] using
      map_mul (MvPowerSeries.substAlgHom hsub_neg) (MvPowerSeries.X 1) Q₁
  refine ⟨Q, hfac, ?_⟩
  rw [hfac, Derivation.leibniz, pderiv_one_X_one_sub_toMvPowerSeries, smul_eq_mul, smul_eq_mul,
    mul_one, map_add, map_mul, map_sub, MvPowerSeries.constantCoeff_X, hφ_mv0, sub_zero, zero_mul,
    zero_add]

/-- Weighted vanishing of `α y ^ (q * e) - P(t, y)` when `P = (y ^ q - ψ_q(t)) ^ e * Q` with
`t ^ q ∣ ψ_q(t)` and `Q(0, 0) = α`: every nonzero monomial `t ^ a y ^ b` satisfies
`(e + 1) * a + b ≥ q * e + 1`. -/
private theorem weight_sub_pow_mul_ge {R : Type*} [CommRing R]
    {P Q B : MvPowerSeries (Fin 2) R} {q e : ℕ} {α : R}
    (hq : 1 ≤ q) (hQ0 : MvPowerSeries.constantCoeff Q = α)
    (hB : ∀ a b, a < q → MvPowerSeries.coeff (bivarIdx a b) B = 0)
    (hP : P = (MvPowerSeries.X 1 ^ q - B) ^ e * Q)
    (a b : ℕ) (hcoeff : MvPowerSeries.coeff (bivarIdx a b)
      (MvPowerSeries.C α * MvPowerSeries.X 1 ^ (q * e) - P) ≠ 0) :
    q * e + 1 ≤ (e + 1) * a + b := by
  by_contra hlt
  apply hcoeff
  rw [hP]
  have hsplit : MvPowerSeries.C α * MvPowerSeries.X 1 ^ (q * e) -
      (MvPowerSeries.X 1 ^ q - B) ^ e * Q =
      MvPowerSeries.X 1 ^ (q * e) * (MvPowerSeries.C α - Q) +
        (MvPowerSeries.X 1 ^ (q * e) - (MvPowerSeries.X 1 ^ q - B) ^ e) * Q := by
    ring
  rw [hsplit, map_add]
  have h1 : MvPowerSeries.coeff (bivarIdx a b)
      (MvPowerSeries.X 1 ^ (q * e) * (MvPowerSeries.C α - Q)) = 0 := by
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at huv
    rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
    split_ifs with huv1
    · have ha_u : uv.2 0 = a := by
        simpa [huv1] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) huv
      have hb_sum : q * e + uv.2 1 = b := by
        simpa [huv1] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) huv
      rcases eq_or_ne a 0 with rfl | ha0
      · have hv10 : uv.2 1 = 0 := by omega
        have huv2 : uv.2 = 0 := by
          ext i; fin_cases i <;> simp [ha_u, hv10]
        rw [huv2, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub,
          MvPowerSeries.constantCoeff_C, hQ0, sub_self, mul_zero]
      · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
        nlinarith
    · exact zero_mul _
  have h2 : MvPowerSeries.coeff (bivarIdx a b)
      ((MvPowerSeries.X 1 ^ (q * e) - (MvPowerSeries.X 1 ^ q - B) ^ e) * Q) = 0 := by
    have ha_lt : a < q := by nlinarith
    have hmul_zero (X Y : MvPowerSeries (Fin 2) R) (a' b' : ℕ)
        (hX : ∀ u v, u ≤ a' → MvPowerSeries.coeff (bivarIdx u v) X = 0) :
        MvPowerSeries.coeff (bivarIdx a' b') (X * Y) = 0 := by
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun uv huv ↦ ?_
      rw [HasAntidiagonal.mem_antidiagonal] at huv
      have hu0 : uv.1 0 ≤ a' := by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) huv
        simp only [Finsupp.add_apply, bivarIdx_apply_zero] at this
        omega
      rw [eq_bivarIdx uv.1, hX (uv.1 0) (uv.1 1) hu0, zero_mul]
    have hdiff_van (a' b' : ℕ) (ha' : a' < q) :
        MvPowerSeries.coeff (bivarIdx a' b')
          (MvPowerSeries.X 1 ^ (q * e) - (MvPowerSeries.X 1 ^ q - B) ^ e) = 0 := by
      obtain ⟨K, hK⟩ : B ∣ (MvPowerSeries.X 1 ^ q - B) ^ e - MvPowerSeries.X 1 ^ (q * e) := by
        have hd := sub_dvd_pow_sub_pow (MvPowerSeries.X 1 ^ q - B) (MvPowerSeries.X 1 ^ q) e
        rw [sub_sub_cancel_left, neg_dvd, ← pow_mul] at hd
        exact hd
      have hneg : MvPowerSeries.X 1 ^ (q * e) - (MvPowerSeries.X 1 ^ q - B) ^ e = -(B * K) := by
        linear_combination -hK
      rw [hneg, map_neg, hmul_zero B K a' b' (fun u v hu ↦ hB u v (by omega)), neg_zero]
    exact hmul_zero _ Q a b (fun u v hu ↦ hdiff_van u v (by omega))
  rw [h1, h2, add_zero]

/-- Monomial weight bound for powers `(α y ^ (q * e) - P) ^ m`: every nonzero monomial `t ^ a y ^ b`
satisfies `m * (q * e + 1) ≤ (e + 1) * a + b`. -/
private theorem weight_pow_sub_ge {R : Type*} [CommRing R]
    {R₀ : MvPowerSeries (Fin 2) R} {q e : ℕ}
    (h1 : ∀ a b, MvPowerSeries.coeff (bivarIdx a b) R₀ ≠ 0 → q * e + 1 ≤ (e + 1) * a + b) :
    ∀ (m a b : ℕ), MvPowerSeries.coeff (bivarIdx a b) (R₀ ^ m) ≠ 0 →
      m * (q * e + 1) ≤ (e + 1) * a + b := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro a b hne
    rw [pow_succ, MvPowerSeries.coeff_mul] at hne
    obtain ⟨uv, huv, huv_ne⟩ := exists_ne_zero_of_sum_ne_zero hne
    rw [HasAntidiagonal.mem_antidiagonal] at huv
    have ha : uv.1 0 + uv.2 0 = a := by
      simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) huv
    have hb : uv.1 1 + uv.2 1 = b := by
      simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) huv
    rw [eq_bivarIdx uv.1, eq_bivarIdx uv.2] at huv_ne
    have hm1 := ih (uv.1 0) (uv.1 1) (left_ne_zero_of_mul huv_ne)
    have hm2 := h1 (uv.2 0) (uv.2 1) (right_ne_zero_of_mul huv_ne)
    nlinarith

private lemma coeff_X_one_pow_mul {R : Type*} [CommRing R] (M : MvPowerSeries (Fin 2) R)
    (r a b : ℕ) :
    MvPowerSeries.coeff (bivarIdx a (b + r)) (MvPowerSeries.X 1 ^ r * M) =
      MvPowerSeries.coeff (bivarIdx a b) M := by
  induction r generalizing b with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, show bivarIdx a (b + r + 1) =
      bivarIdx a (b + r) + Finsupp.single 1 1 by ext i; fin_cases i <;> simp,
      coeff_add_single_X_mul, ih]

private lemma coeff_pow_eq_zero_of_constantCoeff_zero {R : Type*} [CommRing R]
    {E : MvPowerSeries (Fin 2) R} (hE0 : MvPowerSeries.constantCoeff E = 0) :
    ∀ (r a b : ℕ), a + b < r → MvPowerSeries.coeff (bivarIdx a b) (E ^ r) = 0 := by
  intro r
  induction r with
  | zero => omega
  | succ r ih =>
    intro a b hab
    rw [pow_succ, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at huv
    have ha : uv.1 0 + uv.2 0 = a := by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) huv
    have hb : uv.1 1 + uv.2 1 = b := by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) huv
    rw [eq_bivarIdx uv.1, eq_bivarIdx uv.2]
    rcases eq_or_ne (uv.2 0 + uv.2 1) 0 with hv0 | hv0
    · rw [show uv.2 0 = 0 by omega, show uv.2 1 = 0 by omega, bivarIdx_zero_zero,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hE0, mul_zero]
    · rw [ih (uv.1 0) (uv.1 1) (by omega), zero_mul]

private lemma coeff_X_one_pow_mul_bivarBlowup_eq_bivarCoeffYInt {R : Type*} [CommRing R]
    {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) (M : MvPowerSeries (Fin 2) R) (k m : ℕ) :
    MvPowerSeries.coeff (bivarIdx k (k + q * e + q * e * m))
      (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup M) =
      PowerSeries.coeff k (bivarCoeffYInt ((q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)) M) := by
  set idx : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
  rcases lt_or_ge idx 0 with hneg | hnonneg
  · rw [bivarCoeffYInt_of_lt_zero hneg, map_zero (PowerSeries.coeff k)]
    have hlt_2q : k + q * e + q * e * m < k + 2 * q := by
      have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
      have he_lt : (e : ℤ) * ((m : ℤ) + 1) < 2 := by nlinarith
      have hem1 : e * (m + 1) < 2 := by exact_mod_cast he_lt
      have : e = 1 ∧ m = 0 := ⟨by nlinarith, by nlinarith⟩
      rcases this with ⟨rfl, rfl⟩
      omega
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at huv
    rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
    split_ifs with huv1
    · have hu0 : uv.2 0 = k := by
        simpa [huv1] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) huv
      have hb : 2 * q + uv.2 1 = k + q * e + q * e * m := by
        simpa [huv1] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) huv
      rw [eq_bivarIdx uv.2, hu0, coeff_bivarBlowup, ite_eq_right (by omega), mul_zero]
    · exact zero_mul _
  · rw [← Int.toNat_of_nonneg hnonneg, bivarCoeffYInt_natCast, coeff_bivarCoeffY]
    have hsum_eq' : k + q * e + q * e * m = idx.toNat + k + 2 * q := by
      have hidx : (idx.toNat : ℤ) = (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2) :=
        Int.toNat_of_nonneg hnonneg
      zify; rw [hidx]; ring
    rw [hsum_eq', coeff_X_one_pow_mul _ (2 * q) k (idx.toNat + k), coeff_bivarBlowup,
      ite_eq_left (Nat.le_add_left k idx.toNat), Nat.add_sub_cancel]

/-- Geometric-series coefficient expansion connecting Furstenberg's diagonal quotient to the
finite/formal sum of `y`-coefficients of `D * (α y ^ (q * e) - P) ^ m`. -/
private theorem coeff_bivarDiag_quotient_eq_sum {F : Type*} [Field F]
    {P Q D B : MvPowerSeries (Fin 2) F} {q e : ℕ} {α c : F}
    (hq : 1 ≤ q) (he : 1 ≤ e) (hc : c ≠ 0) (hα : α ≠ 0)
    (hQ0 : MvPowerSeries.constantCoeff Q = α)
    (hB : ∀ a b, a < q → MvPowerSeries.coeff (bivarIdx a b) B = 0)
    (hP : P = (MvPowerSeries.X 1 ^ q - B) ^ e * Q) :
    let R₀ := MvPowerSeries.C α * MvPowerSeries.X 1 ^ (q * e) - P
    let term : ℕ → F⟦X⟧ := fun m ↦
      (c⁻¹ * (α ^ (m + 1))⁻¹) •
        bivarCoeffYInt ((q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)) (D * R₀ ^ m)
    (∀ k m, 2 * e * (k + q) < m → PowerSeries.coeff k (term m) = 0) ∧
    ∀ k N, 2 * e * (k + q) ≤ N →
      ∀ U_P : MvPowerSeries (Fin 2) F,
        bivarBlowup P = MvPowerSeries.X 1 ^ (q * e) * U_P →
        MvPowerSeries.constantCoeff U_P = α →
        ∀ V_P : MvPowerSeries (Fin 2) F, U_P * V_P = 1 →
        ∀ S : MvPowerSeries (Fin 2) F,
          MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D =
            S * (MvPowerSeries.C c * bivarBlowup P) →
          PowerSeries.coeff k (bivarDiag S) =
            ∑ m ∈ range (N + 1), PowerSeries.coeff k (term m) := by
  intro R₀ term
  have hwR := weight_sub_pow_mul_ge hq hQ0 hB hP
  have hvan : ∀ k m, 2 * e * (k + q) < m → PowerSeries.coeff k (term m) = 0 := by
    intro k m hm
    dsimp only [term]; rw [PowerSeries.coeff_smul]
    set idx : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
    rcases lt_or_ge idx 0 with hneg | hnonneg
    · rw [bivarCoeffYInt_of_lt_zero hneg, map_zero (PowerSeries.coeff k), smul_zero]
    · rw [← Int.toNat_of_nonneg hnonneg, bivarCoeffYInt_natCast, coeff_bivarCoeffY]
      have hzero : MvPowerSeries.coeff (bivarIdx k idx.toNat) (D * R₀ ^ m) = 0 := by
        rw [MvPowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun uv huv ↦ ?_
        rw [HasAntidiagonal.mem_antidiagonal] at huv
        by_contra hne
        have ha : uv.1 0 + uv.2 0 = k := by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) huv
        have hb : uv.1 1 + uv.2 1 = idx.toNat := by
          simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) huv
        rw [eq_bivarIdx uv.2] at hne
        have hw := weight_pow_sub_ge hwR m (uv.2 0) (uv.2 1) (right_ne_zero_of_mul hne)
        have h1 : (m * (q * e + 1) : ℤ) ≤ (e + 1 : ℤ) * k + idx.toNat := by
          have : m * (q * e + 1) ≤ (e + 1) * k + idx.toNat := by nlinarith
          exact_mod_cast this
        rw [Int.toNat_of_nonneg hnonneg] at h1
        have : (1 : ℤ) ≤ e := by exact_mod_cast he
        have : (1 : ℤ) ≤ q := by exact_mod_cast hq
        have : (2 * e * (k + q) : ℤ) < m := by exact_mod_cast hm
        nlinarith
      rw [hzero, smul_zero]
  refine ⟨hvan, fun k N hN U_P hUP hUP0 V_P hUV_P S hS ↦ ?_⟩
  set E : MvPowerSeries (Fin 2) F := 1 - MvPowerSeries.C α⁻¹ * U_P
  have hE0 : MvPowerSeries.constantCoeff E = 0 := by simp [E, hUP0, inv_mul_cancel₀ hα]
  have hα_inv : MvPowerSeries.C α⁻¹ * MvPowerSeries.C α = (1 : MvPowerSeries (Fin 2) F) := by
    rw [← map_mul MvPowerSeries.C, inv_mul_cancel₀ hα, map_one]
  have hc_inv : MvPowerSeries.C c⁻¹ * MvPowerSeries.C c = (1 : MvPowerSeries (Fin 2) F) := by
    rw [← map_mul MvPowerSeries.C, inv_mul_cancel₀ hc, map_one]
  have hR₀_blow : bivarBlowup R₀ = MvPowerSeries.C α * MvPowerSeries.X 1 ^ (q * e) * E := by
    simp only [R₀, E, bivarBlowup_sub, bivarBlowup_mul, bivarBlowup_C, bivarBlowup_pow,
      bivarBlowup_X_one, hUP]
    linear_combination MvPowerSeries.X 1 ^ (q * e) * U_P * hα_inv
  have hS_cancel : MvPowerSeries.X 1 ^ (q * e) * S =
      MvPowerSeries.C c⁻¹ * (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D * V_P) := by
    rw [hS, hUP]
    linear_combination -MvPowerSeries.X 1 ^ (q * e) * S * hc_inv -
      MvPowerSeries.C c⁻¹ * MvPowerSeries.C c * MvPowerSeries.X 1 ^ (q * e) * S * hUV_P
  rw [coeff_bivarDiag, ← coeff_X_one_pow_mul S (q * e) k k, hS_cancel]
  set N₁ := max N (2 * k + q * e + 1)
  have hsum_eq : ∑ m ∈ range (N + 1), PowerSeries.coeff k (term m) =
      ∑ m ∈ range (N₁ + 1), PowerSeries.coeff k (term m) :=
    Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _))) fun m _ hm ↦
      hvan k m (by rw [mem_range] at hm; omega)
  rw [hsum_eq]
  have hVP_geom₁ : V_P = MvPowerSeries.C α⁻¹ * (∑ m ∈ range (N₁ + 1), E ^ m) +
      E ^ (N₁ + 1) * V_P := by
    have h1 : (1 - E) * (MvPowerSeries.C α * V_P) = 1 := by
      rw [show 1 - E = MvPowerSeries.C α⁻¹ * U_P by simp [E]]
      linear_combination hα_inv + MvPowerSeries.C α⁻¹ * MvPowerSeries.C α * hUV_P
    linear_combination -(1 - E ^ (N₁ + 1)) * V_P * hα_inv +
      MvPowerSeries.C α⁻¹ * (∑ m ∈ range (N₁ + 1), E ^ m) * h1 -
      MvPowerSeries.C α⁻¹ * (MvPowerSeries.C α * V_P) * geom_sum_mul_neg E (N₁ + 1)
  rw [hVP_geom₁, mul_add, mul_add, map_add]
  have htail_zero : MvPowerSeries.coeff (bivarIdx k (k + q * e))
      (MvPowerSeries.C c⁻¹ * (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D *
        (E ^ (N₁ + 1) * V_P))) = 0 := by
    rw [show MvPowerSeries.C c⁻¹ * (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D *
        (E ^ (N₁ + 1) * V_P)) = E ^ (N₁ + 1) *
        (MvPowerSeries.C c⁻¹ * (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D * V_P)) by ring,
      MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at huv
    have ha : uv.1 0 ≤ k := by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) huv; simp at this; omega
    have hb : uv.1 1 ≤ k + q * e := by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) huv; simp at this; omega
    have hkN₁ : 2 * k + q * e + 1 ≤ N₁ := le_max_right _ _
    rw [eq_bivarIdx uv.1, coeff_pow_eq_zero_of_constantCoeff_zero hE0 (N₁ + 1) _ _ (by omega),
      zero_mul]
  rw [htail_zero, add_zero]
  simp_rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← coeff_X_one_pow_mul _ (q * e * m) k (k + q * e)]
  have hpow_E : MvPowerSeries.X 1 ^ (q * e * m) *
      (MvPowerSeries.C c⁻¹ * (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D *
        (MvPowerSeries.C α⁻¹ * E ^ m))) =
      MvPowerSeries.C (c⁻¹ * (α ^ (m + 1))⁻¹) *
        (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup (D * R₀ ^ m)) := by
    have hEm : (MvPowerSeries.C α * MvPowerSeries.X 1 ^ (q * e)) ^ m * E ^ m =
        bivarBlowup (R₀ ^ m) := by rw [bivarBlowup_pow, hR₀_blow, ← mul_pow]
    have hαm :
        MvPowerSeries.C (α ^ m)⁻¹ * (MvPowerSeries.C α : MvPowerSeries (Fin 2) F) ^ m = 1 := by
      rw [← map_pow MvPowerSeries.C, ← map_mul MvPowerSeries.C,
        inv_mul_cancel₀ (pow_ne_zero m hα), map_one]
    rw [bivarBlowup_mul, ← hEm, pow_succ, mul_inv_rev, map_mul MvPowerSeries.C,
      map_mul MvPowerSeries.C, pow_mul (MvPowerSeries.X 1), mul_pow (MvPowerSeries.C α)]
    linear_combination -MvPowerSeries.C c⁻¹ * MvPowerSeries.C α⁻¹ * MvPowerSeries.X 1 ^ (2 * q) *
      bivarBlowup D * ((MvPowerSeries.X 1 ^ (q * e)) ^ m * E ^ m) * hαm
  rw [hpow_E, MvPowerSeries.coeff_C_mul, PowerSeries.coeff_smul, smul_eq_mul,
    coeff_X_one_pow_mul_bivarBlowup_eq_bivarCoeffYInt hq he]

/-- **Flajolet--Soria power-series root formula (arbitrary field).**
If `P(t, y) ∈ F⟦t, y⟧` and `φ(t) ∈ F⟦t⟧` satisfy `φ(0) = 0`, `P(t, φ(t)) = 0`, and
`(∂_y P)(0, 0) = α ≠ 0`, then `φ(t) = ∑_{m ≥ 1} α^{-(m + 1)} [y ^ (m - 1)] (∂_y P · (α y - P) ^ m)`,
and truncating at `m ≤ 2 * d` recovers `φ(t)` modulo `t ^ (d + 1)`. -/
theorem hasFormalSum_implicit_root_pderiv {F : Type*} [Field F]
    {P : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {α : F}
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hroot : P.subst ![PowerSeries.X, φ] = 0)
    (hα_eq : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 P) = α)
    (hα : α ≠ 0) :
    HasFormalSum
      (fun m : ℕ ↦ if m = 0 then 0 else
        (α ^ (m + 1))⁻¹ • bivarCoeffY (m - 1)
          (MvPowerSeries.pderiv 1 P * (MvPowerSeries.C α * MvPowerSeries.X 1 - P) ^ m))
      φ ∧
    ∀ d N : ℕ, 2 * d ≤ N →
      PowerSeries.trunc (d + 1) φ =
        PowerSeries.trunc (d + 1) (∑ m ∈ Icc 1 N,
          (α ^ (m + 1))⁻¹ • bivarCoeffY (m - 1)
            (MvPowerSeries.pderiv 1 P * (MvPowerSeries.C α * MvPowerSeries.X 1 - P) ^ m)) := by
  obtain ⟨Q, hfac, hQ0'⟩ := exists_eq_X_one_sub_mul_of_subst_eq_zero hφ0 hroot
  have hQ0 : MvPowerSeries.constantCoeff Q = α := hQ0'.trans hα_eq
  obtain ⟨ψ, hψ⟩ := exists_eq_X_mul_of_constantCoeff_zero hφ0
  have hB : ∀ a b, a < 1 →
      MvPowerSeries.coeff (bivarIdx a b) (φ.toMvPowerSeries (0 : Fin 2)) = 0 := by
    intro a b ha
    have ha0 : a = 0 := by omega
    subst ha0
    rw [coeff_toMvPowerSeries_zero]
    split_ifs with hb
    · simp [hφ0]
    · rfl
  have hP1 : P = (MvPowerSeries.X 1 ^ 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ 1 * Q := by
    simpa using hfac
  obtain ⟨hvan, hcoeff⟩ := coeff_bivarDiag_quotient_eq_sum (D := MvPowerSeries.pderiv 1 P)
    (q := 1) (e := 1) (c := 1) (α := α) le_rfl le_rfl one_ne_zero hα hQ0 hB hP1
  have hpderivP : MvPowerSeries.pderiv 1 P =
      MvPowerSeries.C (1 : F) *
          (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (1 * (1 - 1)) * Q +
        (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (1 * 1) *
          MvPowerSeries.pderiv 1 Q := by
    rw [hfac, Derivation.leibniz, pderiv_one_X_one_sub_toMvPowerSeries, smul_eq_mul, smul_eq_mul,
      mul_one, add_comm]
    simp
  obtain ⟨V, U_P, V_P, S, hUP, hUP0, hUV_P, hS_eq, hVdiag, hdiag⟩ :=
    exists_bivarBlowup_quotient_of_leibniz (q := 1) (e := 1) le_rfl le_rfl one_ne_zero hφ0 hQ0 hα
      (by simpa [one_mul] using hfac) hpderivP
  have hS_diag : bivarDiag S = φ := by
    rw [hdiag, pow_one, hVdiag]
  set gterm : ℕ → F⟦X⟧ := fun m ↦ if m = 0 then 0 else
    (α ^ (m + 1))⁻¹ • bivarCoeffY (m - 1)
      (MvPowerSeries.pderiv 1 P * (MvPowerSeries.C α * MvPowerSeries.X 1 - P) ^ m)
  -- Check that `gterm m` equals `term m` from `coeff_bivarDiag_quotient_eq_sum`, and vanishes for
  -- `m > 2 * k`!
  have hterm_eq (m : ℕ) : gterm m =
      ((1 : F)⁻¹ * (α ^ (m + 1))⁻¹) •
        bivarCoeffYInt ((1 : ℤ) * ((1 : ℤ) * ((m : ℤ) + 1) - 2))
          (MvPowerSeries.pderiv 1 P *
            (MvPowerSeries.C α * MvPowerSeries.X 1 ^ (1 * 1) - P) ^ m) := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [gterm]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hexp : (1 : ℤ) * ((1 : ℤ) * ((m : ℤ) + 1) - 2) = ((m - 1 : ℕ) : ℤ) := by omega
      dsimp only [gterm]
      rw [ite_eq_right hm0, hexp, bivarCoeffYInt_natCast, inv_one, one_mul, mul_one, pow_one]
  have hvan_2k (k m : ℕ) (hm : 2 * k < m) : PowerSeries.coeff k (gterm m) = 0 := by
    have hm1 : 1 ≤ m := by omega
    simp only [gterm, ite_eq_right (by omega : m ≠ 0), PowerSeries.coeff_smul, coeff_bivarCoeffY]
    have hzero : MvPowerSeries.coeff (bivarIdx k (m - 1))
        (MvPowerSeries.pderiv 1 P * (MvPowerSeries.C α * MvPowerSeries.X 1 - P) ^ m) = 0 := by
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun uv huv ↦ ?_
      rw [HasAntidiagonal.mem_antidiagonal] at huv
      by_contra hne
      have ha : uv.1 0 + uv.2 0 = k := by
        simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) huv
      have hb : uv.1 1 + uv.2 1 = m - 1 := by
        simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) huv
      rw [eq_bivarIdx uv.2] at hne
      have hw := weight_pow_sub_ge (q := 1) (e := 1)
        (fun a b h ↦
          weight_sub_pow_mul_ge (q := 1) (e := 1) le_rfl hQ0 hB hP1 a b (by simpa using h))
        m (uv.2 0) (uv.2 1) (right_ne_zero_of_mul hne)
      omega
    rw [hzero, smul_zero]
  have hsum_k (k N : ℕ) (hN : 2 * k ≤ N) :
      PowerSeries.coeff k φ = ∑ m ∈ Icc 1 N, PowerSeries.coeff k (gterm m) := by
    let N' := max N (2 * 1 * (k + 1))
    have h1 := hcoeff k N' (le_max_right _ _) U_P hUP hUP0 V_P hUV_P S hS_eq
    rw [hS_diag] at h1
    have h1' : PowerSeries.coeff k φ = ∑ m ∈ range (N' + 1), PowerSeries.coeff k (gterm m) :=
      h1.trans (Finset.sum_congr rfl fun m _ ↦ congrArg (PowerSeries.coeff k) (hterm_eq m).symm)
    rw [h1']
    have hsub1 : Icc 1 N ⊆ range (N' + 1) := fun m hm ↦ by
      rw [mem_Icc] at hm; rw [mem_range]; omega
    symm
    refine Finset.sum_subset hsub1 fun m hm' hm ↦ ?_
    rw [mem_range] at hm'
    rw [mem_Icc, not_and_or] at hm
    rcases hm with hm0 | hmgt
    · have : m = 0 := by omega
      simp [this, gterm]
    · exact hvan_2k k m (by omega)
  refine ⟨hasFormalSum_of_support_subset_finset (fun k ↦ Icc 1 (2 * k))
    (fun k m hm ↦ ?_) (fun k ↦ (hsum_k k (2 * k) le_rfl).symm), fun d N hN ↦ ?_⟩
  · rw [mem_Icc, not_and_or] at hm
    rcases hm with hm0 | hmgt
    · have : m = 0 := by omega
      simp [this, gterm]
    · exact hvan_2k k m (by omega)
  · ext k
    simp only [PowerSeries.coeff_trunc]
    split_ifs with hk
    · rw [hsum_k k N (by omega), map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm0 : m ≠ 0 := by have := (mem_Icc.mp hm).1; omega
      simp only [gterm, ite_eq_right hm0]
    · rfl

/-- Degree-truncated polynomial root formula (arbitrary field): when `φ(0) = 0`, `P(t, φ(t)) = 0`,
and `(∂_y P)(0, 0) = α ≠ 0`, `trunc (d + 1) φ` equals the truncation of the finite sum over
`m ∈ Icc 1 (2 * d)`. -/
theorem trunc_implicit_root_eq_sum {F : Type*} [Field F]
    {P : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {α : F}
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hroot : P.subst ![PowerSeries.X, φ] = 0)
    (hα_eq : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 P) = α)
    (hα : α ≠ 0) (d : ℕ) :
    PowerSeries.trunc (d + 1) φ =
      PowerSeries.trunc (d + 1) (∑ m ∈ Icc 1 (2 * d),
        (α ^ (m + 1))⁻¹ • bivarCoeffY (m - 1)
          (MvPowerSeries.pderiv 1 P * (MvPowerSeries.C α * MvPowerSeries.X 1 - P) ^ m)) := by
  exact (hasFormalSum_implicit_root_pderiv hφ0 hroot hα_eq hα).2 d (2 * d) le_rfl

private lemma sum_bivarCoeffY_one_sub_pderiv_mul_pow {F : Type*} [Field F] [CharZero F]
    (G : MvPowerSeries (Fin 2) F) (k N : ℕ) :
    ∑ m ∈ Icc 1 N,
        PowerSeries.coeff k (bivarCoeffY (m - 1) ((1 - MvPowerSeries.pderiv 1 G) * G ^ m)) =
      ∑ m ∈ Icc 1 N, ((m : F)⁻¹ * MvPowerSeries.coeff (bivarIdx k (m - 1)) (G ^ m)) -
        (N : F) * ((N : F) + 1)⁻¹ * MvPowerSeries.coeff (bivarIdx k N) (G ^ (N + 1)) := by
  have hderiv_pow (m : ℕ) (hm1 : 1 ≤ m) :
      MvPowerSeries.coeff (bivarIdx k (m - 1)) (MvPowerSeries.pderiv 1 G * G ^ m) =
        ((m : F) * ((m : F) + 1)⁻¹) * MvPowerSeries.coeff (bivarIdx k m) (G ^ (m + 1)) := by
    have hp := congrArg (MvPowerSeries.coeff (bivarIdx k (m - 1)))
      (MvPowerSeries.pderiv_pow (i := (1 : Fin 2)) G (m + 1))
    rw [MvPowerSeries.coeff_pderiv] at hp
    have hidx : bivarIdx k (m - 1) + Finsupp.single 1 1 = bivarIdx k m := by
      ext i; fin_cases i <;> simp; omega
    have hb1 : (bivarIdx k (m - 1) 1 : F) + 1 = (m : F) := by
      rw [bivarIdx_apply_one]; exact_mod_cast Nat.sub_add_cancel hm1
    have hcast : ((m + 1 : ℕ) : MvPowerSeries (Fin 2) F) * G ^ (m + 1 - 1) *
        MvPowerSeries.pderiv 1 G =
        MvPowerSeries.C ((m : F) + 1) * (MvPowerSeries.pderiv 1 G * G ^ m) := by
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [show ((m : ℕ) : MvPowerSeries (Fin 2) F) + 1 = MvPowerSeries.C ((m : F) + 1) by simp]
      ring
    rw [hidx, hb1, hcast, MvPowerSeries.coeff_C_mul] at hp
    have hm_ne : ((m : F) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    calc MvPowerSeries.coeff (bivarIdx k (m - 1)) (MvPowerSeries.pderiv 1 G * G ^ m)
        = ((m : F) + 1)⁻¹ * (((m : F) + 1) *
            MvPowerSeries.coeff (bivarIdx k (m - 1)) (MvPowerSeries.pderiv 1 G * G ^ m)) := by
          rw [inv_mul_cancel_left₀ hm_ne]
      _ = ((m : F) * ((m : F) + 1)⁻¹) * MvPowerSeries.coeff (bivarIdx k m) (G ^ (m + 1)) := by
          rw [← hp]; ring
  let f_tel : ℕ → F := fun r ↦
    (r : F) * ((r : F) + 1)⁻¹ * MvPowerSeries.coeff (bivarIdx k r) (G ^ (r + 1))
  have hrewrite : ∑ m ∈ Icc 1 N,
      PowerSeries.coeff k (bivarCoeffY (m - 1) ((1 - MvPowerSeries.pderiv 1 G) * G ^ m)) =
      ∑ m ∈ Icc 1 N,
        ((m : F)⁻¹ * MvPowerSeries.coeff (bivarIdx k (m - 1)) (G ^ m) +
          (f_tel (m - 1) - f_tel m)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hm_ne : (m : F) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm1
    have hm_cast : ((m - 1 : ℕ) : F) = (m : F) - 1 := by
      cases m with | zero => omega | succ m' => simp
    rw [coeff_bivarCoeffY, sub_mul, one_mul, map_sub, hderiv_pow m hm1]
    simp only [f_tel, hm_sub, hm_cast, sub_add_cancel]
    field_simp; ring
  have hrange : Icc 1 N = (range N).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext x
    simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, Nat.succ_pred_eq_of_pos h1⟩,
      fun ⟨y, hy, h⟩ ↦ by subst h; exact ⟨by omega, by omega⟩⟩
  rw [hrewrite, Finset.sum_add_distrib, sub_eq_add_neg]
  congr 1
  rw [hrange, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.succ_sub_one, Finset.sum_range_sub',
    f_tel, Nat.cast_zero, zero_mul, zero_sub]

/-- **Stanley / Flajolet--Soria implicit fixed-point series (characteristic zero).**
Over a field `F` of characteristic zero, if `φ(0) = 0`, `G(x, φ(x)) = φ(x)`, and
`(∂_y G)(0, 0) = 0`, then `φ(x) = ∑_{m ≥ 1} (1 / m) [y ^ (m - 1)] (G(x, y) ^ m)`. -/
theorem hasFormalSum_fixedPoint_charZero {F : Type*} [Field F] [CharZero F]
    {G : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧}
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hfix : G.subst ![PowerSeries.X, φ] = φ)
    (hG_pderiv : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 G) = 0) :
    HasFormalSum
      (fun m : ℕ ↦ if m = 0 then 0 else ((m : F)⁻¹) • bivarCoeffY (m - 1) (G ^ m)) φ := by
  set P : MvPowerSeries (Fin 2) F := MvPowerSeries.X 1 - G
  have hsub_ev : MvPowerSeries.HasSubst ![(PowerSeries.X : F⟦X⟧), φ] :=
    hasSubst_finTwo _root_.PowerSeries.HasSubst.X'
      (_root_.PowerSeries.HasSubst.of_constantCoeff_zero' hφ0)
  have hroot : P.subst ![PowerSeries.X, φ] = 0 := by
    rw [← MvPowerSeries.substAlgHom_apply hsub_ev]
    dsimp only [P]
    rw [map_sub, MvPowerSeries.substAlgHom_apply hsub_ev,
      MvPowerSeries.subst_X hsub_ev (1 : Fin 2), MvPowerSeries.substAlgHom_apply hsub_ev, hfix]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_self]
  have hpderivP : MvPowerSeries.pderiv 1 P = 1 - MvPowerSeries.pderiv 1 G := by simp [P, map_sub]
  have hα_eq : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 P) = 1 := by
    rw [hpderivP, map_sub, map_one, hG_pderiv, sub_zero]
  have hG0 : MvPowerSeries.constantCoeff G = 0 := by
    have hc := congrArg PowerSeries.constantCoeff hfix
    rw [hφ0] at hc
    have h00 : PowerSeries.constantCoeff (G.subst ![PowerSeries.X, φ]) =
        MvPowerSeries.constantCoeff G :=
      constantCoeff_subst_of_constantCoeff_zero hsub_ev
        (Fin.forall_fin_two.mpr ⟨PowerSeries.constantCoeff_X, hφ0⟩) G
    exact h00 ▸ hc
  have hwG (a b : ℕ) (hne : MvPowerSeries.coeff (bivarIdx a b) G ≠ 0) : 2 ≤ 2 * a + b := by
    by_contra hlt; apply hne
    rcases eq_or_ne a 0 with rfl | ha0
    · rcases eq_or_ne b 0 with rfl | hb0
      · rw [bivarIdx_zero_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hG0
      · have hb1 : b = 1 := by omega
        subst hb1
        have hp := hG_pderiv
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv,
          zero_add] at hp
        simpa [show (Finsupp.single 1 1 : Fin 2 →₀ ℕ) = bivarIdx 0 1 from
          Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)] using hp
    · omega
  have hvanG (k m : ℕ) (hm : 2 * k < m) :
      MvPowerSeries.coeff (bivarIdx k (m - 1)) (G ^ m) = 0 := by
    by_contra hne
    have hw := weight_pow_sub_ge (q := 1) (e := 1) (by simpa using hwG) m k (m - 1) hne
    omega
  obtain ⟨_, htrunc⟩ := hasFormalSum_implicit_root_pderiv hφ0 hroot hα_eq one_ne_zero
  refine hasFormalSum_of_support_subset_finset (fun k ↦ Icc 1 (2 * k))
    (fun k m hm ↦ ?_) (fun k ↦ ?_)
  · rw [mem_Icc, not_and_or] at hm
    rcases hm with hm0 | hmgt
    · simp [show m = 0 by omega]
    · simp only [ite_eq_right (by omega : m ≠ 0), PowerSeries.coeff_smul, coeff_bivarCoeffY,
        hvanG k m (by omega), smul_zero]
  · have htr := congrArg (fun p : F[X] ↦ p.coeff k) (htrunc k (2 * k + 1) (by omega))
    rw [PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_self k),
      PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_self k), map_sum] at htr
    have hYG : MvPowerSeries.C (1 : F) * MvPowerSeries.X 1 - P = G := by
      rw [map_one, one_mul]; dsimp only [P]; ring
    simp only [one_pow, inv_one, one_smul, hpderivP, hYG] at htr
    have hvan2 : MvPowerSeries.coeff (bivarIdx k (2 * k + 1)) (G ^ (2 * k + 1 + 1)) = 0 :=
      hvanG k (2 * k + 2) (by omega)
    rw [sum_bivarCoeffY_one_sub_pderiv_mul_pow G k (2 * k + 1), hvan2, mul_zero, sub_zero] at htr
    rw [htr]
    have hextra : Icc 1 (2 * k + 1) = insert (2 * k + 1) (Icc 1 (2 * k)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hextra, Finset.sum_insert (by simp), hvanG k (2 * k + 1) (by omega), mul_zero, zero_add]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp [show m ≠ 0 by have := (mem_Icc.mp hm).1; omega, coeff_bivarCoeffY]

/-- **Flajolet--Soria power-series root formula (characteristic zero `(1 / m)` form).**
Over a field `F` of characteristic zero, if `φ(0) = 0`, `P(t, φ(t)) = 0`, and
`(∂_y P)(0, 0) = α ≠ 0`, then `φ(t) = ∑_{m ≥ 1} (m * α ^ m)⁻¹ [y ^ (m - 1)] ((α y - P) ^ m)`. -/
theorem hasFormalSum_implicit_root_charZero {F : Type*} [Field F] [CharZero F]
    {P : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {α : F}
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hroot : P.subst ![PowerSeries.X, φ] = 0)
    (hα_eq : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 P) = α)
    (hα : α ≠ 0) :
    HasFormalSum
      (fun m : ℕ ↦ if m = 0 then 0 else
        ((m : F) * α ^ m)⁻¹ • bivarCoeffY (m - 1)
          ((MvPowerSeries.C α * MvPowerSeries.X 1 - P) ^ m)) φ := by
  let G : MvPowerSeries (Fin 2) F :=
    MvPowerSeries.C α⁻¹ * (MvPowerSeries.C α * MvPowerSeries.X 1 - P)
  have hsub_ev : MvPowerSeries.HasSubst ![(PowerSeries.X : F⟦X⟧), φ] :=
    hasSubst_finTwo _root_.PowerSeries.HasSubst.X'
      (_root_.PowerSeries.HasSubst.of_constantCoeff_zero' hφ0)
  have hC1 : MvPowerSeries.C (1 : F) = (1 : MvPowerSeries (Fin 2) F) :=
    RingHom.map_one (MvPowerSeries.C : F →+* MvPowerSeries (Fin 2) F)
  have hCmul (x y : F) :
      (MvPowerSeries.C x : MvPowerSeries (Fin 2) F) * MvPowerSeries.C y =
        MvPowerSeries.C (x * y) :=
    (RingHom.map_mul (MvPowerSeries.C : F →+* MvPowerSeries (Fin 2) F) x y).symm
  have hG_eq : G = MvPowerSeries.X 1 - MvPowerSeries.C α⁻¹ * P := by
    simp only [G, mul_sub, ← mul_assoc, hCmul, inv_mul_cancel₀ hα, hC1, one_mul]
  have hfix : G.subst ![PowerSeries.X, φ] = φ := by
    rw [← MvPowerSeries.substAlgHom_apply hsub_ev, hG_eq, map_sub, map_mul,
      MvPowerSeries.substAlgHom_apply hsub_ev, MvPowerSeries.subst_X hsub_ev (1 : Fin 2),
      MvPowerSeries.substAlgHom_apply hsub_ev P, hroot, mul_zero, sub_zero]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  have hG_pderiv : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 G) = 0 := by
    rw [hG_eq, map_sub, MvPowerSeries.pderiv_X_self, ← MvPowerSeries.smul_eq_C_mul,
      Derivation.map_smul, map_sub, map_one, MvPowerSeries.constantCoeff_smul, hα_eq,
      smul_eq_mul, inv_mul_cancel₀ hα, sub_self]
  have hmain := hasFormalSum_fixedPoint_charZero hφ0 hfix hG_pderiv
  convert hmain using 2 with m
  split_ifs with hm0
  · rfl
  · dsimp only [G]
    rw [← MvPowerSeries.smul_eq_C_mul _ α⁻¹, _root_.smul_pow, bivarCoeffY_smul, smul_smul, inv_pow,
      mul_inv_rev, mul_comm]

/-- **Positive-characteristic Flajolet--Soria series and `2 * e * (d + p ^ ℓ)` truncation.**
Over a field `F` of characteristic `p > 0`, if `P(t, y) = (y - φ(t)) ^ (p ^ ℓ * e) * Q(t, y)`
with `Nat.Coprime p e`, `1 ≤ e`, `φ(0) = 0`, and `Q(0, 0) = α ≠ 0`, then
`φ(t) ^ (p ^ ℓ) = ∑_{m ≥ 0} [y ^ (p ^ ℓ * (e * (m + 1) - 2))]
  ((e * α ^ (m + 1))⁻¹ * D_y^{(p ^ ℓ)}(P) * (α y ^ (p ^ ℓ * e) - P) ^ m)`,
and truncating the sum at `2 * e * (d + p ^ ℓ)` recovers `φ(t) ^ (p ^ ℓ)` modulo `t ^ (d + 1)`. -/
theorem hasFormalSum_implicit_root_charP {F : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : 0 < p) {P Q : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {ℓ e : ℕ} {α : F}
    (he1 : 1 ≤ e) (hpe : Nat.Coprime p e)
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q = α) (hα : α ≠ 0)
    (hfac : P = (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * e) * Q) :
    let term : ℕ → F⟦X⟧ := fun m ↦
      (((e : F)⁻¹ * (α ^ (m + 1))⁻¹)) •
        bivarCoeffYInt ((p ^ ℓ : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2))
          (bivarHasseDerivY (p ^ ℓ) P *
            (MvPowerSeries.C α * MvPowerSeries.X 1 ^ (p ^ ℓ * e) - P) ^ m)
    HasFormalSum term (φ ^ (p ^ ℓ)) ∧
    ∀ d : ℕ, PowerSeries.trunc (d + 1) (φ ^ (p ^ ℓ)) =
      PowerSeries.trunc (d + 1) (∑ m ∈ range (2 * e * (d + p ^ ℓ) + 1), term m) := by
  intro term
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp.ne'
  have : Fact p.Prime := ⟨hp_prime⟩
  have : CharP (MvPowerSeries (Fin 2) F) p :=
    charP_of_ringHom_injective MvPowerSeries.C MvPowerSeries.C_injective p
  have he : (e : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    intro hdvd
    have hg := Nat.dvd_gcd dvd_rfl hdvd
    rw [hpe.gcd_eq_one] at hg
    exact hp_prime.ne_one (Nat.dvd_one.mp hg)
  have hpℓ_pos : 1 ≤ p ^ ℓ := Nat.one_le_pow ℓ p hp
  obtain ⟨ψ, hψ⟩ := exists_eq_X_mul_of_constantCoeff_zero hφ0
  -- Rewrite `(y - φ) ^ (p ^ ℓ * e) = (y ^ (p ^ ℓ) - φ ^ (p ^ ℓ)) ^ e`.
  have hP_frob : P =
      (MvPowerSeries.X 1 ^ (p ^ ℓ) - (φ ^ (p ^ ℓ)).toMvPowerSeries (0 : Fin 2)) ^ e * Q := by
    rw [hfac, pow_mul]
    congr 2
    rw [sub_eq_add_neg, add_pow_char_pow]
    have hneg_pow :
        (-(φ.toMvPowerSeries (0 : Fin 2))) ^ (p ^ ℓ) =
          -((φ ^ (p ^ ℓ)).toMvPowerSeries (0 : Fin 2)) := by
      have hpow_mv :
          (φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ) =
            (φ ^ (p ^ ℓ)).toMvPowerSeries (0 : Fin 2) := by
        rw [PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.toMvPowerSeries_eq_subst]
        exact (PowerSeries.subst_pow (_root_.PowerSeries.HasSubst.X (0 : Fin 2)) φ (p ^ ℓ)).symm
      rcases eq_or_ne p 2 with rfl | hp2
      · have : CharP F⟦X⟧ 2 :=
          charP_of_ringHom_injective PowerSeries.C PowerSeries.C_injective 2
        rw [CharTwo.neg_eq, CharTwo.neg_eq, hpow_mv]
      · have hodd : Odd (p ^ ℓ) := (hp_prime.odd_of_ne_two hp2).pow
        rw [hodd.neg_pow, hpow_mv]
    rw [hneg_pow, ← sub_eq_add_neg]
  have hB : ∀ a b, a < p ^ ℓ →
      MvPowerSeries.coeff (bivarIdx a b) ((φ ^ (p ^ ℓ)).toMvPowerSeries (0 : Fin 2)) = 0 := by
    intro a b ha
    rw [coeff_toMvPowerSeries_zero]
    split_ifs with hb
    · rw [hψ, mul_pow]
      exact (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _)) a ha
    · rfl
  obtain ⟨hvan, hcoeff⟩ := coeff_bivarDiag_quotient_eq_sum
    (D := bivarHasseDerivY (p ^ ℓ) P) (q := p ^ ℓ) (e := e) (c := (e : F)) (α := α)
    hpℓ_pos he1 he hα hQ0 hB hP_frob
  have hDP : bivarHasseDerivY (p ^ ℓ) P =
      MvPowerSeries.C (e : F) *
          (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * (e - 1)) * Q +
        (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * e) *
          bivarHasseDerivY (p ^ ℓ) Q :=
    hfac ▸ bivarHasseDerivY_pow_charP_mul p φ Q ℓ e
  obtain ⟨V, U_P, V_P, S, hUP, hUP0, hUV_P, hS_eq, hVdiag, hdiag⟩ :=
    exists_bivarBlowup_quotient_of_leibniz hpℓ_pos he1 he hφ0 hQ0 hα hfac hDP
  have hS_diag : bivarDiag S = φ ^ (p ^ ℓ) := by
    rw [hdiag, bivarDiag_pow_char_pow p (MvPowerSeries.X 1 * V) ℓ, hVdiag]
  refine ⟨hasFormalSum_of_support_subset_finset
    (fun k ↦ range (2 * e * (k + p ^ ℓ) + 1))
    (fun k m hm ↦ hvan k m (by rw [mem_range] at hm; omega))
    (fun k ↦ ?_), fun d ↦ ?_⟩
  · have h1 := hcoeff k (2 * e * (k + p ^ ℓ)) le_rfl U_P hUP hUP0 V_P hUV_P S hS_eq
    rw [hS_diag] at h1
    exact h1.symm
  · ext k
    simp only [PowerSeries.coeff_trunc]
    split_ifs with hk
    · have hle : 2 * e * (k + p ^ ℓ) ≤ 2 * e * (d + p ^ ℓ) := by gcongr; omega
      have h1 := hcoeff k (2 * e * (d + p ^ ℓ)) hle U_P hUP hUP0 V_P hUV_P S hS_eq
      rw [hS_diag] at h1
      rw [h1, map_sum]
      rfl
    · rfl

/-- Standalone corollary for the `2 * e * (d + p ^ ℓ)` truncation in positive characteristic. -/
theorem trunc_implicit_root_charP_eq_sum {F : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : 0 < p) {P Q : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {ℓ e : ℕ} {α : F}
    (he1 : 1 ≤ e) (hpe : Nat.Coprime p e)
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q = α) (hα : α ≠ 0)
    (hfac : P = (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * e) * Q) (d : ℕ) :
    PowerSeries.trunc (d + 1) (φ ^ (p ^ ℓ)) =
      PowerSeries.trunc (d + 1) (∑ m ∈ range (2 * e * (d + p ^ ℓ) + 1),
        (((e : F)⁻¹ * (α ^ (m + 1))⁻¹)) •
          bivarCoeffYInt ((p ^ ℓ : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2))
            (bivarHasseDerivY (p ^ ℓ) P *
              (MvPowerSeries.C α * MvPowerSeries.X 1 ^ (p ^ ℓ * e) - P) ^ m)) := by
  exact (hasFormalSum_implicit_root_charP hp he1 hpe hφ0 hQ0 hα hfac).2 d

/-- Non-degenerate concrete check: Weierstrass linear division on the quadratic
`P(t, y) = (y - t) * (1 + y)` over `ℚ` recovers `Q = 1 + y` (`Q(0, 0) = 1`). -/
private example :
    let P : MvPowerSeries (Fin 2) ℚ :=
      (MvPowerSeries.X 1 - MvPowerSeries.X 0) * (1 + MvPowerSeries.X 1)
    ∃ Q : MvPowerSeries (Fin 2) ℚ,
      P = (MvPowerSeries.X 1 - (_root_.PowerSeries.X : ℚ⟦X⟧).toMvPowerSeries (0 : Fin 2)) * Q ∧
      MvPowerSeries.constantCoeff Q = 1 := by
  intro P
  let v : Fin 2 → ℚ⟦X⟧ := ![_root_.PowerSeries.X, _root_.PowerSeries.X]
  have hsub : MvPowerSeries.HasSubst v :=
    hasSubst_finTwo _root_.PowerSeries.HasSubst.X' _root_.PowerSeries.HasSubst.X'
  have hroot : P.subst v = (0 : ℚ⟦X⟧) := by
    rw [← MvPowerSeries.substAlgHom_apply hsub]
    dsimp only [P]
    rw [map_mul, map_sub, map_add, map_one, MvPowerSeries.substAlgHom_apply hsub,
      MvPowerSeries.substAlgHom_apply hsub, MvPowerSeries.subst_X hsub (0 : Fin 2),
      MvPowerSeries.subst_X hsub (1 : Fin 2)]
    simp [v]
  obtain ⟨Q, hQfac, hQ0⟩ := exists_eq_X_one_sub_mul_of_subst_eq_zero
    _root_.PowerSeries.constantCoeff_X hroot
  exact ⟨Q, hQfac, by simpa [P, Derivation.leibniz] using hQ0⟩

/-- Non-degenerate concrete check: Stanley's implicit fixed-point series on `G(t, y) = t * (1 + y)`
over `ℚ`, whose fixed point is the non-polynomial geometric series `φ(t) = ∑_{n ≥ 1} t^n`. -/
private example :
    let G : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0 * (1 + MvPowerSeries.X 1)
    let φ : ℚ⟦X⟧ := PowerSeries.mk fun n ↦ if n = 0 then 0 else 1
    HasFormalSum (fun m : ℕ ↦ if m = 0 then 0 else ((m : ℚ)⁻¹) • bivarCoeffY (m - 1) (G ^ m))
      φ := by
  intro G φ
  have hφ0 : PowerSeries.constantCoeff φ = 0 := by simp [φ]
  let v : Fin 2 → ℚ⟦X⟧ := ![_root_.PowerSeries.X, φ]
  have hsub : MvPowerSeries.HasSubst v :=
    hasSubst_finTwo _root_.PowerSeries.HasSubst.X'
      (_root_.PowerSeries.HasSubst.of_constantCoeff_zero' hφ0)
  have hfix : G.subst v = φ := by
    rw [← MvPowerSeries.substAlgHom_apply hsub]
    dsimp only [G]
    rw [map_mul, map_add, map_one, MvPowerSeries.substAlgHom_apply hsub,
      MvPowerSeries.substAlgHom_apply hsub, MvPowerSeries.subst_X hsub (0 : Fin 2),
      MvPowerSeries.subst_X hsub (1 : Fin 2)]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]
    ext n
    cases n with
    | zero => simp [φ]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_one]
      cases n <;> simp [φ]
  exact hasFormalSum_fixedPoint_charZero (F := ℚ) hφ0 hfix (by simp [G, Derivation.leibniz])

end ImplicitSeries

end Cslib.RingTheory.PowerSeries
