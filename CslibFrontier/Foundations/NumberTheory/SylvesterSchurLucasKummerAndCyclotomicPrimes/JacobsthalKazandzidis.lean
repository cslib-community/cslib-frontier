/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Jacobsthal–Kazandzidis Valuation-Boosted Binomial Supercongruence

Strictly computable (`0` `noncomputable` public declarations), zero-`Real` and zero-`Complex`
(`assert_not_exists Real`, `assert_not_exists Complex`) formalization of the Jacobsthal (1952) and
Kazandzidis (1968) unbounded valuation-boosted binomial supercongruence:

* For every prime `p ≥ 5` and all `1 ≤ b < a`,
  `p ^ (3 + v_p(a) + v_p(b) + v_p(a - b) + v_p(C(a, b))) ∣ C(p a, p b) - C(a, b)`.
* For `p = 3` and all `1 ≤ b < a`,
  `3 ^ (2 + v_3(a) + v_3(b) + v_3(a - b) + v_3(C(a, b))) ∣ C(3 a, 3 b) - C(a, b)`.
* Sharpness at `p = 3`: `¬ 3 ^ 3 ∣ C(6, 3) - C(2, 1)`.

## Main results

* `Cslib.NumberTheory.SylvesterSchurAndKummer.jacobsthal_kazandzidis_choose_dvd`: valuation-boosted
  Jacobsthal–Kazandzidis supercongruence for `p ≥ 5` and `p = 3`, with exact sharpness witness.

## Implementation notes

For a prime `p ≥ 3` and `m : ℕ`, let `nonMultiplesUpTo p m` be the set of integers in `[1, p m]`
coprime to `p` and `nonMultiplesPoly p m = ∏ r, (X + r)` over `ℤ`. The proof factors into three
reusable modular-arithmetic steps:

1. `nonMultiplesPoly_map_coeffs` expresses `coeff 1` and `2 * coeff 2` modulo `p ^ k` in terms of
   inverse-power sums `∑ r⁻¹` and `∑ r⁻²`.
2. `sum_inv_sq_nonMultiples_three_mul` partitions `nonMultiplesUpTo p m` into `m / p ^ s` complete
   unit blocks modulo `p ^ (s + 1)` (`s = v_p(m)`) to prove `3 * ∑ r⁻² = 0` in `ZMod (p ^ (s + 1))`.
3. `two_mul_sum_inv_nonMultiples` pairs `r` with `p m - r` to express `2 * ∑ r⁻¹` as
   `-(p m) * ∑ r⁻²` modulo `p ^ K` for all `K ≤ 2 * (s + 1)`.

Choosing whichever of `a`, `b`, `a - b` attains the maximum `p`-adic valuation
(`padicValNat_add_min_eq`) aligns `choose_scaled_identity_one` or `choose_scaled_identity_two` with
`jk_eval_sub_dvd`. The binomial-to-interval product identity `choose_add_mul_factorial` is marked
`protected` for reuse by `SylvesterSchur`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.SylvesterSchurAndKummer

open scoped BigOperators

private def nonMultiplesUpTo (p m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (p * m)).filter (fun r => ¬ p ∣ r)

private noncomputable def nonMultiplesPoly (p m : ℕ) : Polynomial ℤ :=
  ∏ r ∈ nonMultiplesUpTo p m, (Polynomial.X + Polynomial.C (r : ℤ))

private def invMod (p k r : ℕ) : ZMod (p ^ k) :=
  if h : Nat.Coprime r (p ^ k) then ((ZMod.unitOfCoprime r h)⁻¹ : (ZMod (p ^ k))ˣ) else 0

private theorem invMod_eq {p k r : ℕ} (h : Nat.Coprime r (p ^ k)) :
    invMod p k r = ((ZMod.unitOfCoprime r h)⁻¹ : (ZMod (p ^ k))ˣ) := by
  unfold invMod
  split_ifs
  rfl

private theorem prod_linear_coeff_zero_one_two {ι R : Type*} [CommRing R] (s : Finset ι)
    (a : ι → R) :
    (∏ i ∈ s, (Polynomial.C (a i) * Polynomial.X + 1)).coeff 0 = 1 ∧
      (∏ i ∈ s, (Polynomial.C (a i) * Polynomial.X + 1)).coeff 1 = ∑ i ∈ s, a i ∧
      2 * (∏ i ∈ s, (Polynomial.C (a i) * Polynomial.X + 1)).coeff 2 =
        (∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_, ?_⟩
    · simp
    · simp [Polynomial.coeff_one]
    · simp [Polynomial.coeff_one]
  | insert i s hi ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    set Q : Polynomial R := ∏ j ∈ s, (Polynomial.C (a j) * Polynomial.X + 1)
    rw [Finset.prod_insert hi]
    have hc0 : ((Polynomial.C (a i) * Polynomial.X + 1) * Q).coeff 0 = Q.coeff 0 := by
      rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul_zero, mul_zero, zero_add]
    have hc1 : ((Polynomial.C (a i) * Polynomial.X + 1) * Q).coeff 1 =
        a i * Q.coeff 0 + Q.coeff 1 := by
      rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul]
    have hc2 : ((Polynomial.C (a i) * Polynomial.X + 1) * Q).coeff 2 =
        a i * Q.coeff 1 + Q.coeff 2 := by
      rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul]
    rw [hc0, hc1, hc2, h0, h1, Finset.sum_insert hi, Finset.sum_insert hi]
    refine ⟨rfl, by ring, ?_⟩
    linear_combination h2

/-- Rewrites `(x + y).choose y * y!` as the consecutive-integer product
`∏ r ∈ Finset.Icc 1 y, (x + r)`. -/
protected theorem choose_add_mul_factorial (x y : ℕ) :
    (x + y).choose y * y.factorial = ∏ r ∈ Finset.Icc 1 y, (x + r) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.prod_Ico_eq_prod_range,
    Nat.add_sub_cancel, mul_comm, ← Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.ascFactorial_eq_prod_range]
  simp only [Nat.add_assoc]

section OddPrime

variable {p : ℕ} (hp : p.Prime)
include hp

private theorem coprime_pow_of_lt {a : ℕ} (ha : 0 < a) (hlt : a < p) (k : ℕ) :
    Nat.Coprime a (p ^ k) :=
  Nat.Coprime.pow_right k (hp.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd ha hd
    omega).symm

private theorem cancel_two_zmod_pow (hp3 : 3 ≤ p) (k : ℕ) (x : ZMod (p ^ k))
    (hx : (2 : ZMod (p ^ k)) * x = 0) : x = 0 := by
  have hcop2 : Nat.Coprime 2 (p ^ k) := coprime_pow_of_lt hp (by decide) (by omega) k
  have hu : IsUnit (2 : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime 2 (p ^ k)).mpr hcop2
  exact hu.mul_left_cancel (by rw [hx, mul_zero])

private theorem sum_inv_sq_units_zmod_pow (hp3 : 3 ≤ p) (k : ℕ) :
    haveI : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
    (3 : ZMod (p ^ k)) *
      (∑ u : (ZMod (p ^ k))ˣ, ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ 2) = 0 := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have hcop2 : Nat.Coprime 2 (p ^ k) := coprime_pow_of_lt hp (by decide) (by omega) k
  let u2 : (ZMod (p ^ k))ˣ := ZMod.unitOfCoprime 2 hcop2
  have hu2_val : (u2 : ZMod (p ^ k)) = 2 := ZMod.coe_unitOfCoprime 2 hcop2
  let S : ZMod (p ^ k) :=
    ∑ u : (ZMod (p ^ k))ˣ, ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ 2
  have hperm :
      ∑ u : (ZMod (p ^ k))ˣ, (((u2 * u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ 2 = S :=
    Fintype.sum_equiv (Equiv.mulLeft u2) _ _ fun _ => rfl
  have hscale : (4 : ZMod (p ^ k)) *
      (∑ u : (ZMod (p ^ k))ˣ, (((u2 * u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ 2) = S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h4 : (4 : ZMod (p ^ k)) = (u2 : ZMod (p ^ k)) ^ 2 := by
      rw [hu2_val]
      norm_num
    rw [h4, ← mul_pow, mul_inv_rev, Units.val_mul]
    have hcan : (u2 : ZMod (p ^ k)) * (((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) *
        ((u2⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) =
        ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) := by
      calc
        (u2 : ZMod (p ^ k)) * (((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) *
            ((u2⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)))
          = ((u2 : ZMod (p ^ k)) * ((u2⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) *
              ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) := by ring
        _ = ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) := by rw [Units.mul_inv, one_mul]
    rw [hcan]
  rw [hperm] at hscale
  change (3 : ZMod (p ^ k)) * S = 0
  have hthree : (3 : ZMod (p ^ k)) * S = (4 : ZMod (p ^ k)) * S - S := by ring
  rw [hthree, hscale, sub_self]

private theorem mem_nonMultiplesUpTo_coprime {m r : ℕ} (hr : r ∈ nonMultiplesUpTo p m) :
    Nat.Coprime r p :=
  (hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hr).right).symm

private theorem invMod_castHom {m k₁ k₂ r : ℕ} (hle : k₁ ≤ k₂) (hr : r ∈ nonMultiplesUpTo p m) :
    ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁)) (invMod p k₂ r) = invMod p k₁ r := by
  have hc1 : Nat.Coprime r (p ^ k₁) := Nat.Coprime.pow_right k₁ (mem_nonMultiplesUpTo_coprime hp hr)
  have hc2 : Nat.Coprime r (p ^ k₂) := Nat.Coprime.pow_right k₂ (mem_nonMultiplesUpTo_coprime hp hr)
  simp only [invMod, dite_eq_left hc1, dite_eq_left hc2]
  let u1 := ZMod.unitOfCoprime r hc1
  let u2 := ZMod.unitOfCoprime r hc2
  have h1 : (u1 : ZMod (p ^ k₁)) *
      ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁))
        ((u2⁻¹ : (ZMod (p ^ k₂))ˣ) : ZMod (p ^ k₂)) = 1 := by
    have hcast : ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁)) (u2 : ZMod (p ^ k₂)) =
        (u1 : ZMod (p ^ k₁)) := by
      rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, map_natCast]
    rw [← hcast, ← map_mul, Units.mul_inv, map_one]
  exact u1.isUnit.mul_left_cancel (by rw [h1, Units.mul_inv])

private theorem castHom_eq_zero_mul {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (z : ZMod (p ^ k₂))
    (hz : ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁)) z = 0) :
    ((p ^ (k₂ - k₁) : ℕ) : ZMod (p ^ k₂)) * z = 0 := by
  have : NeZero (p ^ k₂) := ⟨(pow_pos hp.pos _).ne'⟩
  have : NeZero (p ^ k₁) := ⟨(pow_pos hp.pos _).ne'⟩
  have hval : (z.val : ZMod (p ^ k₁)) = 0 := by
    rw [← map_natCast (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁))),
      ZMod.natCast_zmod_val, hz]
  obtain ⟨w, hw⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hval
  rw [← ZMod.natCast_zmod_val z, hw, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  refine ⟨w, ?_⟩
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

private theorem nonMultiplesPoly_map_coeffs (m k : ℕ) :
    ((nonMultiplesPoly p m).coeff 1 : ZMod (p ^ k)) =
      ((∏ r ∈ nonMultiplesUpTo p m, r : ℕ) : ZMod (p ^ k)) *
        ∑ r ∈ nonMultiplesUpTo p m, invMod p k r ∧
    (2 : ZMod (p ^ k)) * ((nonMultiplesPoly p m).coeff 2 : ZMod (p ^ k)) =
      ((∏ r ∈ nonMultiplesUpTo p m, r : ℕ) : ZMod (p ^ k)) *
        ((∑ r ∈ nonMultiplesUpTo p m, invMod p k r) ^ 2 -
          ∑ r ∈ nonMultiplesUpTo p m, invMod p k r ^ 2) := by
  set U := nonMultiplesUpTo p m
  set E : ℕ := ∏ r ∈ U, r
  have hmul_inv : ∀ r ∈ U, (r : ZMod (p ^ k)) * invMod p k r = 1 := by
    intro r hr
    have hc : Nat.Coprime r (p ^ k) := Nat.Coprime.pow_right k (mem_nonMultiplesUpTo_coprime hp hr)
    simp only [invMod, dite_eq_left hc]
    rw [← ZMod.coe_unitOfCoprime r hc, Units.mul_inv]
  have hP_map : (nonMultiplesPoly p m).map (Int.castRingHom (ZMod (p ^ k))) =
      Polynomial.C (E : ZMod (p ^ k)) *
        ∏ r ∈ U, (Polynomial.C (invMod p k r) * Polynomial.X + 1) := by
    have hCE : Polynomial.C (E : ZMod (p ^ k)) = ∏ r ∈ U, Polynomial.C (r : ZMod (p ^ k)) := by
      simp only [E, Nat.cast_prod, map_prod]
    rw [hCE, ← Finset.prod_mul_distrib]
    unfold nonMultiplesPoly
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eq_intCast, Int.cast_natCast,
      mul_add, mul_one, ← mul_assoc, ← map_mul, hmul_inv r hr, map_one, one_mul,
      Polynomial.C_eq_natCast]
  obtain ⟨_, h1, h2⟩ := prod_linear_coeff_zero_one_two U (invMod p k)
  have hc1 : ((nonMultiplesPoly p m).coeff 1 : ZMod (p ^ k)) =
      (E : ZMod (p ^ k)) * ∑ r ∈ U, invMod p k r := by
    have := congrArg (fun f : Polynomial (ZMod (p ^ k)) => f.coeff 1) hP_map
    rw [Polynomial.coeff_map, eq_intCast, Polynomial.coeff_C_mul, h1] at this
    exact this
  have hc2 : (2 : ZMod (p ^ k)) * ((nonMultiplesPoly p m).coeff 2 : ZMod (p ^ k)) =
      (E : ZMod (p ^ k)) * ((∑ r ∈ U, invMod p k r) ^ 2 - ∑ r ∈ U, invMod p k r ^ 2) := by
    have := congrArg (fun f : Polynomial (ZMod (p ^ k)) => f.coeff 2) hP_map
    rw [Polynomial.coeff_map, eq_intCast, Polynomial.coeff_C_mul] at this
    rw [this, mul_left_comm, h2]
  exact ⟨hc1, hc2⟩

private theorem sum_inv_sq_nonMultiples_three_mul (hp3 : 3 ≤ p) (m : ℕ) :
    (3 : ZMod (p ^ (padicValNat p m + 1))) *
      (∑ r ∈ nonMultiplesUpTo p m, invMod p (padicValNat p m + 1) r ^ 2) = 0 := by
  set U := nonMultiplesUpTo p m
  set s := padicValNat p m
  set L := p ^ (s + 1)
  have hL_pos : 0 < L := pow_pos hp.pos _
  have : NeZero L := ⟨hL_pos.ne'⟩
  have hps1_dvd : L ∣ p * m := by
    change p ^ (s + 1) ∣ p * m
    rw [pow_succ']
    exact mul_dvd_mul_left p (Dvd.intro_left _ (Nat.divMaxPow_mul_pow_padicValNat p m))
  obtain ⟨d, hd_eq⟩ := hps1_dvd
  -- Partition `U` into `d` consecutive unit blocks modulo `L = p ^ (s + 1)`.
  have hU_eq : U = (Finset.range d).biUnion fun b =>
      ((Finset.range L).filter (fun a => Nat.Coprime a L)).image (fun a => b * L + a) := by
    ext r
    dsimp only [U, nonMultiplesUpTo]
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image]
    constructor
    · intro ⟨⟨hr1, hrpm⟩, hndvd⟩
      have hr_lt : r < d * L := by
        have hlt_pm : r < p * m := by
          by_contra hge
          have heq : r = p * m := by omega
          exact hndvd (heq ▸ dvd_mul_right p m)
        rw [hd_eq, mul_comm] at hlt_pm
        exact hlt_pm
      refine ⟨r / L, Nat.div_lt_of_lt_mul (by rwa [mul_comm]), r % L,
        ⟨Nat.mod_lt r hL_pos, ?_⟩, by rw [mul_comm, Nat.div_add_mod]⟩
      have hcp : Nat.Coprime (r % L) p := by
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hpr
        apply hndvd
        have hpL : p ∣ L := dvd_pow_self p (Nat.succ_ne_zero s)
        have hsum : p ∣ L * (r / L) + r % L := Nat.dvd_add (dvd_mul_of_dvd_left hpL _) hpr
        rwa [Nat.div_add_mod] at hsum
      exact Nat.Coprime.pow_right (s + 1) hcp
    · rintro ⟨b, hb, a, ⟨haL, hacop⟩, rfl⟩
      have ha_pos : 1 ≤ a := by
        rcases Nat.eq_zero_or_pos a with rfl | h
        · simp only [Nat.coprime_zero_left] at hacop
          have : 1 < L := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero s)
          omega
        · exact h
      have hndvd_a : ¬ p ∣ a := fun hpa => by
        have hpL : p ∣ L := dvd_pow_self p (Nat.succ_ne_zero s)
        have h1 : p ∣ Nat.gcd a L := Nat.dvd_gcd hpa hpL
        rw [hacop] at h1
        exact hp.not_dvd_one h1
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have hlt1 : b * L + a < (b + 1) * L := by
          rw [Nat.add_mul, one_mul]
          omega
        have hle1 : (b + 1) * L ≤ d * L := Nat.mul_le_mul_right L hb
        have hpm : p * m = d * L := by rw [hd_eq, mul_comm]
        omega
      · intro hdvd
        apply hndvd_a
        have hpL : p ∣ L := dvd_pow_self p (Nat.succ_ne_zero s)
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hpL b)).mp hdvd
  -- Each block contributes the full unit inverse-square sum over `(ZMod L)ˣ`.
  have hU_blocks :
      ∑ r ∈ U, invMod p (s + 1) r ^ 2 =
        (d : ZMod L) * ∑ u : (ZMod L)ˣ, ((u⁻¹ : (ZMod L)ˣ) : ZMod L) ^ 2 := by
    rw [hU_eq, Finset.sum_biUnion]
    · have hblock : ∀ b ∈ Finset.range d,
          ∑ r ∈ ((Finset.range L).filter (fun a => Nat.Coprime a L)).image (fun a => b * L + a),
            invMod p (s + 1) r ^ 2 = ∑ u : (ZMod L)ˣ, ((u⁻¹ : (ZMod L)ˣ) : ZMod L) ^ 2 := by
        intro b _
        rw [Finset.sum_image (fun x _ y _ h => by omega)]
        refine Finset.sum_bij (fun a ha => ZMod.unitOfCoprime a (Finset.mem_filter.mp ha).right)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro a₁ ha₁ a₂ ha₂ heq
          have hval : (a₁ : ZMod L) = (a₂ : ZMod L) := by
            have := congrArg Units.val heq
            simpa [ZMod.coe_unitOfCoprime] using this
          have hmod : a₁ % L = a₂ % L := by
            have := congrArg ZMod.val hval
            simpa [ZMod.val_natCast] using this
          rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha₁).left),
            Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha₂).left)] at hmod
          exact hmod
        · intro u _
          have hlt : (u : ZMod L).val < L := ZMod.val_lt _
          have hcop_u : Nat.Coprime (u : ZMod L).val L := by
            rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
            exact u.isUnit
          refine ⟨(u : ZMod L).val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hcop_u⟩, ?_⟩
          ext
          rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
        · intro a ha
          have hac : Nat.Coprime a L := (Finset.mem_filter.mp ha).right
          have hbc : Nat.Coprime (b * L + a) L := by
            rw [add_comm]
            rwa [Nat.coprime_add_mul_right_left]
          change (invMod p (s + 1) (b * L + a)) ^ 2 = _
          rw [invMod_eq hbc]
          have hu_eq : ZMod.unitOfCoprime (b * L + a) hbc = ZMod.unitOfCoprime a hac := by
            ext
            rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, Nat.cast_add, Nat.cast_mul,
              ZMod.natCast_self, mul_zero, zero_add]
          rw [hu_eq]
      rw [Finset.sum_congr rfl hblock, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro r h1 h2
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨a₂, ha₂, heq⟩ := Finset.mem_image.mp h2
      have hlt1 := Finset.mem_range.mp (Finset.mem_filter.mp ha₁).left
      have hlt2 := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).left
      have hdiv1 : (b₁ * L + a₁) / L = b₁ := by
        rw [mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hlt1, add_zero]
      have hdiv2 : (b₂ * L + a₂) / L = b₂ := by
        rw [mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hlt2, add_zero]
      exact hne (by rw [← hdiv1, ← heq, hdiv2])
  rw [hU_blocks, ← mul_assoc, mul_comm (3 : ZMod L) (d : ZMod L), mul_assoc,
    sum_inv_sq_units_zmod_pow hp hp3 (s + 1), mul_zero]

private theorem two_mul_sum_inv_nonMultiples (m K : ℕ) (hK : K ≤ 2 * (padicValNat p m + 1)) :
    (2 : ZMod (p ^ K)) * (∑ r ∈ nonMultiplesUpTo p m, invMod p K r) =
      -((p * m : ℕ) : ZMod (p ^ K)) * (∑ r ∈ nonMultiplesUpTo p m, invMod p K r ^ 2) := by
  set U := nonMultiplesUpTo p m
  set s := padicValNat p m
  set M := p ^ K
  have hps1_dvd : p ^ (s + 1) ∣ p * m := by
    rw [pow_succ']
    exact mul_dvd_mul_left p (Dvd.intro_left _ (Nat.divMaxPow_mul_pow_padicValNat p m))
  obtain ⟨d, hd_eq⟩ := hps1_dvd
  have hq2_zero : ((p * m : ℕ) : ZMod M) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    have h1 : p ^ (2 * (s + 1)) ∣ (p * m) ^ 2 := by
      rw [hd_eq, mul_pow, mul_comm 2 (s + 1), pow_mul]
      exact dvd_mul_right ((p ^ (s + 1)) ^ 2) (d ^ 2)
    exact (pow_dvd_pow p hK).trans h1
  have hinv_mem : ∀ r ∈ U, p * m - r ∈ U := by
    intro r hr
    dsimp only [U, nonMultiplesUpTo] at hr ⊢
    rw [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
    have hr_lt : r < p * m := by
      by_contra hge
      have heq : r = p * m := by omega
      exact hr.right (heq ▸ dvd_mul_right p m)
    refine ⟨⟨by omega, by omega⟩, fun hdvd => hr.right ?_⟩
    have h2 : r = p * m - (p * m - r) := by omega
    rw [h2]
    exact Nat.dvd_sub (dvd_mul_right p m) hdvd
  have hsum_flip : ∑ r ∈ U, invMod p K (p * m - r) = ∑ r ∈ U, invMod p K r := by
    refine Finset.sum_bij (fun r _ => p * m - r) hinv_mem ?_ ?_ (fun _ _ => rfl)
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).left).right
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).left).right
      omega
    · intro r hr
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).left).right
      exact ⟨p * m - r, hinv_mem r hr, by omega⟩
  have hterm : ∀ r ∈ U,
      invMod p K r + invMod p K (p * m - r) =
        -((p * m : ℕ) : ZMod M) * invMod p K r ^ 2 := by
    intro r hr
    have hr' := hinv_mem r hr
    have hcr : Nat.Coprime r (p ^ K) :=
      Nat.Coprime.pow_right K (mem_nonMultiplesUpTo_coprime hp hr)
    have hcr' : Nat.Coprime (p * m - r) (p ^ K) :=
      Nat.Coprime.pow_right K (mem_nonMultiplesUpTo_coprime hp hr')
    set u := ZMod.unitOfCoprime r hcr
    set v := ZMod.unitOfCoprime (p * m - r) hcr'
    rw [invMod_eq hcr, invMod_eq hcr']
    have huv : (u : ZMod M) + (v : ZMod M) = ((p * m : ℕ) : ZMod M) := by
      rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ← Nat.cast_add,
        Nat.add_sub_cancel' (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).left).right]
    have hmul : (u : ZMod M) ^ 2 * (v : ZMod M) *
        (((u⁻¹ : (ZMod M)ˣ) : ZMod M) + ((v⁻¹ : (ZMod M)ˣ) : ZMod M)) =
        (u : ZMod M) ^ 2 * (v : ZMod M) *
        (-((p * m : ℕ) : ZMod M) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M) ^ 2) := by
      have hu1 : (u : ZMod M) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := Units.mul_inv u
      have hv1 : (v : ZMod M) * ((v⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := Units.mul_inv v
      linear_combination (u : ZMod M) * (v : ZMod M) * hu1 + (u : ZMod M) ^ 2 * hv1 +
        (u : ZMod M) * huv +
        ((p * m : ℕ) : ZMod M) * (v : ZMod M) *
          ((u : ZMod M) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M) + 1) * hu1 +
        ((p * m : ℕ) : ZMod M) * huv + hq2_zero
    exact (IsUnit.mul (IsUnit.pow 2 u.isUnit) v.isUnit).mul_left_cancel hmul
  calc
    (2 : ZMod M) * ∑ r ∈ U, invMod p K r
      = (∑ r ∈ U, invMod p K r) + ∑ r ∈ U, invMod p K (p * m - r) := by rw [hsum_flip, two_mul]
    _ = ∑ r ∈ U, (invMod p K r + invMod p K (p * m - r)) := Finset.sum_add_distrib.symm
    _ = ∑ r ∈ U, (-((p * m : ℕ) : ZMod M) * invMod p K r ^ 2) := Finset.sum_congr rfl hterm
    _ = -((p * m : ℕ) : ZMod M) * ∑ r ∈ U, invMod p K r ^ 2 := (Finset.mul_sum _ _ _).symm

private theorem jk_coeff_dvd (hp3 : 3 ≤ p) (m : ℕ) :
    (5 ≤ p →
        (p : ℤ) ^ (2 + 2 * padicValNat p m) ∣ (nonMultiplesPoly p m).coeff 1 ∧
        (p : ℤ) ^ (1 + padicValNat p m) ∣ (nonMultiplesPoly p m).coeff 2) ∧
      (p = 3 →
        (3 : ℤ) ^ (1 + 2 * padicValNat p m) ∣ (nonMultiplesPoly p m).coeff 1 ∧
        (3 : ℤ) ^ padicValNat p m ∣ (nonMultiplesPoly p m).coeff 2) := by
  set U := nonMultiplesUpTo p m
  set P := nonMultiplesPoly p m
  set s := padicValNat p m
  have hps1_dvd : p ^ (s + 1) ∣ p * m := by
    rw [pow_succ']
    exact mul_dvd_mul_left p (Dvd.intro_left _ (Nat.divMaxPow_mul_pow_padicValNat p m))
  obtain ⟨d, hd_eq⟩ := hps1_dvd
  have hS1_lift : ∀ {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂),
      ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁)) (∑ r ∈ U, invMod p k₂ r) =
        ∑ r ∈ U, invMod p k₁ r := fun hle => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun r hr => invMod_castHom hp hle hr
  have hS2_lift : ∀ {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂),
      ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁)) (∑ r ∈ U, invMod p k₂ r ^ 2) =
        ∑ r ∈ U, invMod p k₁ r ^ 2 := fun hle => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun r hr => by rw [map_pow, invMod_castHom hp hle hr]
  -- Lift vanishing of `∑ r⁻²` mod `p ^ k₂` to divisibility of `P.coeff 1` and `P.coeff 2`.
  have hfrom_S2 : ∀ (k₂ k₁ : ℕ), k₁ ≤ k₂ + (s + 1) → k₂ + (s + 1) ≤ 2 * (s + 1) →
      k₁ ≤ k₂ → (∑ r ∈ U, invMod p k₂ r ^ 2) = 0 →
      (p : ℤ) ^ (k₂ + (s + 1)) ∣ P.coeff 1 ∧ (p : ℤ) ^ k₁ ∣ P.coeff 2 := by
    intro k₂ k₁ hk1 hk2 hk12 hS2_zero
    have hS1_zero : (∑ r ∈ U, invMod p (k₂ + (s + 1)) r) = 0 := by
      apply cancel_two_zmod_pow hp hp3 (k₂ + (s + 1))
      rw [two_mul_sum_inv_nonMultiples hp m (k₂ + (s + 1)) hk2, hd_eq, Nat.cast_mul]
      set S2 := ∑ r ∈ U, invMod p (k₂ + (s + 1)) r ^ 2
      have hmul0 : ((p ^ (s + 1) : ℕ) : ZMod (p ^ (k₂ + (s + 1)))) * S2 = 0 := by
        have h := castHom_eq_zero_mul hp (Nat.le_add_right k₂ (s + 1)) S2
          (by rw [hS2_lift (Nat.le_add_right k₂ (s + 1)), hS2_zero])
        simpa only [Nat.add_sub_cancel_left] using h
      rw [neg_mul, mul_right_comm, hmul0, zero_mul, neg_zero]
    have hc1_dvd : (p : ℤ) ^ (k₂ + (s + 1)) ∣ P.coeff 1 := by
      rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
        (nonMultiplesPoly_map_coeffs hp m (k₂ + (s + 1))).left, hS1_zero, mul_zero]
    have hc2_dvd : (p : ℤ) ^ k₁ ∣ P.coeff 2 := by
      rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      apply cancel_two_zmod_pow hp hp3 k₁
      rw [(nonMultiplesPoly_map_coeffs hp m k₁).right]
      have hS1_sub : (∑ r ∈ U, invMod p k₁ r) = 0 := by
        rw [← hS1_lift hk1, hS1_zero, map_zero]
      have hS2_sub : (∑ r ∈ U, invMod p k₁ r ^ 2) = 0 := by
        rw [← hS2_lift hk12, hS2_zero, map_zero]
      rw [hS1_sub, hS2_sub]
      ring
    exact ⟨hc1_dvd, hc2_dvd⟩
  -- Apply `hfrom_S2` separately for `p ≥ 5` (where `3` is invertible) and `p = 3`.
  have hS2_three := sum_inv_sq_nonMultiples_three_mul hp hp3 m
  refine ⟨?_, ?_⟩
  · intro hp5
    have hcop3 : Nat.Coprime 3 (p ^ (s + 1)) :=
      coprime_pow_of_lt hp (by decide) (by omega) (s + 1)
    have hS2_zero : (∑ r ∈ U, invMod p (s + 1) r ^ 2) = 0 :=
      ((ZMod.isUnit_iff_coprime 3 (p ^ (s + 1))).mpr hcop3).mul_left_cancel
        (by rw [Nat.cast_ofNat, hS2_three, mul_zero])
    have hres := hfrom_S2 (s + 1) (s + 1) (by omega) (by omega) le_rfl hS2_zero
    have heq1 : s + 1 + (s + 1) = 2 + 2 * s := by omega
    have heq2 : s + 1 = 1 + s := by omega
    rwa [heq1, heq2] at hres
  · intro hp_eq
    have hS2_zero : (∑ r ∈ U, invMod p s r ^ 2) = 0 := by
      set z : ZMod (p ^ (s + 1)) := ∑ r ∈ U, invMod p (s + 1) r ^ 2
      have : NeZero (p ^ (s + 1)) := ⟨(pow_pos hp.pos _).ne'⟩
      have hdvd : p ^ (s + 1) ∣ 3 * z.val := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
        exact hS2_three
      have hdvd' : p ^ s ∣ z.val := by
        have hdvd2 : p * p ^ s ∣ p * z.val := by
          rw [← pow_succ']
          simpa only [hp_eq] using hdvd
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd2
      rw [← hS2_lift (Nat.le_succ s)]
      change ZMod.castHom (pow_dvd_pow p (Nat.le_succ s)) (ZMod (p ^ s)) z = 0
      rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff]
      exact hdvd'
    have hres := hfrom_S2 s s (by omega) (by omega) le_rfl hS2_zero
    have heq1 : s + (s + 1) = 1 + 2 * s := by omega
    rw [heq1] at hres
    simpa only [hp_eq, Nat.cast_ofNat] using hres

private theorem jk_eval_sub_dvd (hp3 : 3 ≤ p) {m t : ℕ} {X : ℤ}
    (ht : (p : ℤ) ^ t ∣ X) (hst : padicValNat p m ≤ t) :
    (5 ≤ p →
        (p : ℤ) ^ (3 + t + 2 * padicValNat p m) ∣
          (∏ r ∈ nonMultiplesUpTo p m, ((p : ℤ) * X + (r : ℤ))) -
            ∏ r ∈ nonMultiplesUpTo p m, ((0 : ℤ) + (r : ℤ))) ∧
      (p = 3 →
        (3 : ℤ) ^ (2 + t + 2 * padicValNat p m) ∣
          (∏ r ∈ nonMultiplesUpTo p m, ((3 : ℤ) * X + (r : ℤ))) -
            ∏ r ∈ nonMultiplesUpTo p m, ((0 : ℤ) + (r : ℤ))) := by
  set U := nonMultiplesUpTo p m
  set P := nonMultiplesPoly p m
  set s := padicValNat p m
  have heval_G : ∀ T : ℤ, P.eval T = ∏ r ∈ U, (T + (r : ℤ)) := fun T => by
    simp only [P, U, nonMultiplesPoly, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
  have hdiff : P.eval ((p : ℤ) * X) - P.eval 0 =
      ∑ j ∈ Finset.Icc 1 P.natDegree, P.coeff j * ((p : ℤ) * X) ^ j := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one]
    have hev0 : P.eval 0 = P.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero P).symm
    rw [hev0, add_sub_cancel_right]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ (fun _ _ _ _ h => by omega) ?_ (fun _ _ => rfl)
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  have hpx_dvd : (p : ℤ) ^ (1 + t) ∣ (p : ℤ) * X := by
    rw [pow_add, pow_one]
    exact mul_dvd_mul_left (p : ℤ) ht
  have hmain : ∀ δ : ℕ, 2 ≤ δ → δ ≤ 3 → (p : ℤ) ^ (δ - 1 + 2 * s) ∣ P.coeff 1 →
      (p : ℤ) ^ (δ - 2 + s) ∣ P.coeff 2 →
      (p : ℤ) ^ (δ + t + 2 * s) ∣
        (∏ r ∈ U, ((p : ℤ) * X + (r : ℤ))) - ∏ r ∈ U, ((0 : ℤ) + (r : ℤ)) := by
    intro δ hδ2 hδ3 hc1 hc2
    rw [← heval_G, ← heval_G, hdiff]
    refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    by_cases hj1 : j = 1
    · subst hj1
      rw [pow_one]
      have hexp : δ + t + 2 * s = (δ - 1 + 2 * s) + (1 + t) := by omega
      rw [hexp, pow_add]
      exact mul_dvd_mul hc1 hpx_dvd
    · by_cases hj2 : j = 2
      · subst hj2
        have hpx2 : (p : ℤ) ^ (2 + 2 * t) ∣ ((p : ℤ) * X) ^ 2 := by
          have hpow := pow_dvd_pow_of_dvd hpx_dvd 2
          have hexp : (1 + t) * 2 = 2 + 2 * t := by omega
          rwa [← pow_mul, hexp] at hpow
        have hmul := mul_dvd_mul hc2 hpx2
        rw [← pow_add] at hmul
        exact (pow_dvd_pow (p : ℤ) (by omega : δ + t + 2 * s ≤ δ - 2 + s + (2 + 2 * t))).trans
          hmul
      · have hj3 : 3 ≤ j := by omega
        have hpxj : (p : ℤ) ^ ((1 + t) * j) ∣ ((p : ℤ) * X) ^ j := by
          have hpow := pow_dvd_pow_of_dvd hpx_dvd j
          rwa [← pow_mul] at hpow
        have hle : δ + t + 2 * s ≤ (1 + t) * j :=
          le_trans (by omega : δ + t + 2 * s ≤ (1 + t) * 3) (Nat.mul_le_mul_left (1 + t) hj3)
        exact dvd_mul_of_dvd_right ((pow_dvd_pow (p : ℤ) hle).trans hpxj) _
  obtain ⟨h5, h3⟩ := jk_coeff_dvd hp hp3 m
  refine ⟨fun hp5 => ?_, fun hp_eq => ?_⟩
  · obtain ⟨hc1, hc2⟩ := h5 hp5
    exact hmain 3 (by decide) le_rfl hc1 hc2
  · subst hp_eq
    obtain ⟨hc1, hc2⟩ := h3 rfl
    have hc1' : ((3 : ℕ) : ℤ) ^ (2 - 1 + 2 * s) ∣ P.coeff 1 := by
      simpa only [Nat.cast_ofNat] using hc1
    have hc2' : ((3 : ℕ) : ℤ) ^ (2 - 2 + s) ∣ P.coeff 2 := by
      simpa only [tsub_self, zero_add, Nat.cast_ofNat] using hc2
    simpa only [Nat.cast_ofNat] using hmain 2 le_rfl (by decide) hc1' hc2'

private theorem prod_Icc_mul_split (m : ℕ) (f : ℕ → ℕ) :
    ∏ r ∈ Finset.Icc 1 (p * m), f r =
      (∏ j ∈ Finset.Icc 1 m, f (p * j)) * ∏ r ∈ nonMultiplesUpTo p m, f r := by
  rw [nonMultiplesUpTo, ← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (p * m))
    (fun r => p ∣ r)]
  congr 1
  symm
  refine Finset.prod_bij (fun j _ => p * j) ?_
    (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h) ?_ (fun _ _ => rfl)
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.pos hj.left,
      Nat.mul_le_mul_left p hj.right⟩, dvd_mul_right p j⟩
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    obtain ⟨j, rfl⟩ := hr.right
    have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hr
      omega
    exact ⟨j, Finset.mem_Icc.mpr ⟨hj_pos, Nat.le_of_mul_le_mul_left hr.left.right hp.pos⟩, rfl⟩

private theorem factorial_mul_split (m : ℕ) :
    (p * m).factorial = p ^ m * m.factorial * ∏ r ∈ nonMultiplesUpTo p m, r := by
  have hprod_Icc : ∀ k : ℕ, k.factorial = ∏ r ∈ Finset.Icc 1 k, r := fun k => by
    simpa only [zero_add, Nat.choose_self, one_mul] using
      SylvesterSchurAndKummer.choose_add_mul_factorial 0 k
  rw [hprod_Icc (p * m), prod_Icc_mul_split hp m (fun r => r)]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
    ← hprod_Icc m]

private theorem choose_scaled_identity_one (hp3 : 3 ≤ p) {a b : ℕ} (hba : b ≤ a) :
    (∏ r ∈ nonMultiplesUpTo p b, (r : ℤ)) * (((p * a).choose (p * b) : ℤ) - (a.choose b : ℤ)) =
      (a.choose b : ℤ) *
        ((∏ r ∈ nonMultiplesUpTo p b, (-(p * a : ℤ) + (r : ℤ))) -
          ∏ r ∈ nonMultiplesUpTo p b, ((0 : ℤ) + (r : ℤ))) := by
  set U := nonMultiplesUpTo p b
  have hdesc : ∀ n k : ℕ, n.choose k * k.factorial = ∏ j ∈ Finset.range k, (n - j) := by
    intro n k
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  have hrange_split : ∏ j ∈ Finset.range (p * b), (p * a - j) =
      (p ^ b * ∏ j ∈ Finset.range b, (a - j)) * ∏ r ∈ U, (p * a - r) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (p * b)) (fun j => p ∣ j)]
    congr 1
    · have hp_pow : p ^ b = ∏ _j ∈ Finset.range b, p := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hp_pow, ← Finset.prod_mul_distrib]
      symm
      refine Finset.prod_bij (fun j _ => p * j) ?_
        (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h) ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left hj hp.pos),
          dvd_mul_right p j⟩
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        obtain ⟨k, rfl⟩ := hj.right
        exact ⟨k, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left hj.left), rfl⟩
      · intro j _
        rw [Nat.mul_sub_left_distrib]
    · congr 1
      ext r
      simp only [U, nonMultiplesUpTo, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · intro ⟨hlt, hndvd⟩
        refine ⟨⟨?_, Nat.le_of_lt hlt⟩, hndvd⟩
        rcases Nat.eq_zero_or_pos r with rfl | h
        · exact absurd (dvd_zero p) hndvd
        · exact h
      · intro ⟨⟨_, hle⟩, hndvd⟩
        refine ⟨?_, hndvd⟩
        by_contra hge
        have heq : r = p * b := by omega
        exact hndvd (heq ▸ dvd_mul_right p b)
  have hnat_eq : (p * a).choose (p * b) * ∏ r ∈ U, r = a.choose b * ∏ r ∈ U, (p * a - r) := by
    have hpos : 0 < p ^ b * b.factorial := mul_pos (pow_pos hp.pos b) (Nat.factorial_pos b)
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    calc
      p ^ b * b.factorial * ((p * a).choose (p * b) * ∏ r ∈ U, r)
        = (p * a).choose (p * b) * (p ^ b * b.factorial * ∏ r ∈ U, r) := by ring
      _ = (p * a).choose (p * b) * (p * b).factorial := by rw [← factorial_mul_split hp b]
      _ = ∏ j ∈ Finset.range (p * b), (p * a - j) := hdesc _ _
      _ = (p ^ b * ∏ j ∈ Finset.range b, (a - j)) * ∏ r ∈ U, (p * a - r) := hrange_split
      _ = p ^ b * (a.choose b * b.factorial) * ∏ r ∈ U, (p * a - r) := by rw [← hdesc a b]
      _ = p ^ b * b.factorial * (a.choose b * ∏ r ∈ U, (p * a - r)) := by ring
  -- Flip signs in `∏ (p * a - r)` using that `U.card = (p - 1) * b` is even for odd `p`.
  have hU_card : U.card = (p - 1) * b := by
    have h1 :=
      Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (p * b)) (p := fun r => p ∣ r)
    have hdiv_card : ((Finset.Icc 1 (p * b)).filter (fun r => p ∣ r)).card = b := by
      have : (Finset.Icc 1 (p * b)).filter (fun r => p ∣ r) =
          (Finset.Icc 1 b).image (fun j => p * j) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · intro ⟨⟨hr1, hrpb⟩, ⟨j, hj⟩⟩
          have hj_pos : 1 ≤ j := by
            by_contra h0
            have hj0 : j = 0 := by omega
            rw [hj0, mul_zero] at hj
            omega
          exact ⟨j, ⟨hj_pos, Nat.le_of_mul_le_mul_left (hj ▸ hrpb) hp.pos⟩, hj.symm⟩
        · rintro ⟨j, ⟨hj1, hjb⟩, rfl⟩
          exact ⟨⟨Nat.mul_pos hp.pos hj1, Nat.mul_le_mul_left p hjb⟩, dvd_mul_right p j⟩
      rw [this, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
        Nat.card_Icc, Nat.add_sub_cancel]
    have htot : (Finset.Icc 1 (p * b)).card = p * b := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hsub : p * b = b + (p - 1) * b := by
      rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le]
    have hU_sum : b + U.card = p * b := by
      simpa only [U, nonMultiplesUpTo, hdiv_card, htot] using h1
    omega
  have hU_even : Even U.card := by
    rw [hU_card]
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    obtain ⟨t, ht⟩ := hp_odd
    refine ⟨t * b, ?_⟩
    have hp1 : p - 1 = 2 * t := by omega
    rw [hp1]
    ring
  have hsign : (∏ r ∈ U, (((p * a - r : ℕ) : ℤ))) = ∏ r ∈ U, (-(p * a : ℤ) + (r : ℤ)) := by
    have h1 : ∀ r ∈ U, (((p * a - r : ℕ) : ℤ)) = (-1 : ℤ) * (-(p * a : ℤ) + (r : ℤ)) := by
      intro r hr
      have hle : r ≤ p * a := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).left).right.trans
        (Nat.mul_le_mul_left p hba)
      rw [Nat.cast_sub hle, Nat.cast_mul]
      ring
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
      hU_even.neg_one_pow, one_mul]
  have hint := congrArg (Nat.cast : ℕ → ℤ) hnat_eq
  simp only [Nat.cast_mul, Nat.cast_prod] at hint
  rw [hsign] at hint
  have hzero : (∏ r ∈ U, ((0 : ℤ) + (r : ℤ))) = ∏ r ∈ U, (r : ℤ) := by simp only [zero_add]
  rw [hzero]
  linear_combination hint

private theorem choose_scaled_identity_two {a b : ℕ} (hba : b ≤ a) :
    a.choose b ≤ (p * a).choose (p * b) ∧
    (∏ r ∈ nonMultiplesUpTo p (a - b), (r : ℤ)) *
        (((p * a).choose (p * b) : ℤ) - (a.choose b : ℤ)) =
      (a.choose b : ℤ) *
        ((∏ r ∈ nonMultiplesUpTo p (a - b), ((p * b : ℤ) + (r : ℤ))) -
          ∏ r ∈ nonMultiplesUpTo p (a - b), ((0 : ℤ) + (r : ℤ))) := by
  set c := a - b
  have ha : b + c = a := Nat.add_sub_of_le hba
  set U := nonMultiplesUpTo p c
  have hIcc_split : ∏ r ∈ Finset.Icc 1 (p * c), (p * b + r) =
      (p ^ c * ∏ j ∈ Finset.Icc 1 c, (b + j)) * ∏ r ∈ U, (p * b + r) := by
    rw [prod_Icc_mul_split hp c (fun r => p * b + r)]
    congr 1
    have hmul : ∀ j ∈ Finset.Icc 1 c, p * b + p * j = p * (b + j) :=
      fun j _ => (Nat.mul_add p b j).symm
    rw [Finset.prod_congr rfl hmul, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      Nat.add_sub_cancel]
  have hsymm : (p * a).choose (p * b) = (p * b + p * c).choose (p * c) := by
    have hpa : p * b + p * c = p * a := by rw [← Nat.mul_add, ha]
    rw [hpa, ← Nat.choose_symm (Nat.mul_le_mul_left p hba), ← Nat.mul_sub_left_distrib]
  have hsymm0 : a.choose b = (b + c).choose c := by
    rw [ha, ← Nat.choose_symm hba]
  have hnat_eq : (p * a).choose (p * b) * ∏ r ∈ U, r = a.choose b * ∏ r ∈ U, (p * b + r) := by
    have hpos : 0 < p ^ c * c.factorial := mul_pos (pow_pos hp.pos c) (Nat.factorial_pos c)
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    calc
      p ^ c * c.factorial * ((p * a).choose (p * b) * ∏ r ∈ U, r)
        = (p * b + p * c).choose (p * c) * (p ^ c * c.factorial * ∏ r ∈ U, r) := by
          rw [hsymm]
          ring
      _ = (p * b + p * c).choose (p * c) * (p * c).factorial := by
          rw [← factorial_mul_split hp c]
      _ = ∏ r ∈ Finset.Icc 1 (p * c), (p * b + r) :=
          SylvesterSchurAndKummer.choose_add_mul_factorial (p * b) (p * c)
      _ = (p ^ c * ∏ j ∈ Finset.Icc 1 c, (b + j)) * ∏ r ∈ U, (p * b + r) := hIcc_split
      _ = p ^ c * ((b + c).choose c * c.factorial) * ∏ r ∈ U, (p * b + r) := by
          rw [← SylvesterSchurAndKummer.choose_add_mul_factorial b c]
      _ = p ^ c * c.factorial * (a.choose b * ∏ r ∈ U, (p * b + r)) := by
          rw [← hsymm0]
          ring
  have hE_pos : 0 < ∏ r ∈ U, r :=
    Finset.prod_pos fun r hr => (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).left).left
  have hle : a.choose b ≤ (p * a).choose (p * b) := by
    refine Nat.le_of_mul_le_mul_right ?_ hE_pos
    rw [hnat_eq]
    exact Nat.mul_le_mul_left _ (Finset.prod_le_prod fun r _ => Nat.le_add_left r (p * b))
  refine ⟨hle, ?_⟩
  have hint := congrArg (Nat.cast : ℕ → ℤ) hnat_eq
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add] at hint
  have hzero : (∏ r ∈ U, ((0 : ℤ) + (r : ℤ))) = ∏ r ∈ U, (r : ℤ) := by simp only [zero_add]
  rw [hzero]
  linear_combination hint

private theorem padicValNat_add_min_eq {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (padicValNat p b ≤ padicValNat p (b + c) ∧ padicValNat p b = padicValNat p c) ∨
      (padicValNat p c ≤ padicValNat p b ∧ padicValNat p c = padicValNat p (b + c)) ∨
      (padicValNat p (b + c) ≤ padicValNat p c ∧ padicValNat p (b + c) = padicValNat p b) := by
  have hdvd_iff : ∀ (x k : ℕ), 1 ≤ x → (p ^ k ∣ x ↔ k ≤ padicValNat p x) := fun x k hx => by
    rw [Nat.padicValNat_def]
    exact Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega)
  have hmin_eq : ∀ (x y : ℕ), 1 ≤ x → 1 ≤ y → padicValNat p x < padicValNat p y →
      padicValNat p (x + y) = padicValNat p x := by
    intro x y hx hy hlt
    apply le_antisymm
    · by_contra hgt
      have h1 : p ^ (padicValNat p x + 1) ∣ x + y := (hdvd_iff (x + y) _ (by omega)).mpr (by omega)
      have h2 : p ^ (padicValNat p x + 1) ∣ y := (hdvd_iff y _ hy).mpr (by omega)
      have h3 : p ^ (padicValNat p x + 1) ∣ x := by
        simpa only [Nat.add_sub_cancel] using Nat.dvd_sub h1 h2
      have := (hdvd_iff x _ hx).mp h3
      omega
    · rw [← hdvd_iff (x + y) _ (by omega)]
      exact Nat.dvd_add ((hdvd_iff x _ hx).mpr le_rfl) ((hdvd_iff y _ hy).mpr (by omega))
  by_cases hbc : padicValNat p b = padicValNat p c
  · left
    refine ⟨?_, hbc⟩
    rw [← hdvd_iff (b + c) (padicValNat p b) (by omega)]
    exact Nat.dvd_add ((hdvd_iff b _ hb).mpr le_rfl) ((hdvd_iff c _ hc).mpr (by omega))
  · by_cases hlt : padicValNat p b < padicValNat p c
    · have heq := hmin_eq b c hb hc hlt
      exact Or.inr (Or.inr ⟨by omega, heq⟩)
    · have heq : padicValNat p (b + c) = padicValNat p c := by
        rw [add_comm]
        exact hmin_eq c b hc hb (by omega)
      exact Or.inr (Or.inl ⟨by omega, heq.symm⟩)

private theorem jacobsthal_kazandzidis_core (hp3 : 3 ≤ p) {a b δ : ℕ}
    (hδ : 5 ≤ p ∧ δ = 3 ∨ p = 3 ∧ δ = 2) (hb : 1 ≤ b) (hba : b < a) :
    p ^ (δ + padicValNat p a + padicValNat p b + padicValNat p (a - b) +
        padicValNat p (a.choose b)) ∣
      (p * a).choose (p * b) - a.choose b := by
  set c := a - b
  have hc : 1 ≤ c := by omega
  have ha : b + c = a := Nat.add_sub_of_le (Nat.le_of_lt hba)
  have hpow_int : ∀ x : ℕ, (p : ℤ) ^ padicValNat p x ∣ (x : ℤ) := fun x => by
    exact_mod_cast Nat.padicValNat_def.symm ▸ pow_multiplicity_dvd p x
  have hle_ch : a.choose b ≤ (p * a).choose (p * b) :=
    (choose_scaled_identity_two hp (Nat.le_of_lt hba)).left
  have hfinish : ∀ (m : ℕ) (X : ℤ) (t : ℕ),
      (p : ℤ) ^ t ∣ X → padicValNat p m ≤ t →
      t + 2 * padicValNat p m = padicValNat p a + padicValNat p b + padicValNat p c →
      (∏ r ∈ nonMultiplesUpTo p m, (r : ℤ)) *
        (((p * a).choose (p * b) : ℤ) - (a.choose b : ℤ)) =
      (a.choose b : ℤ) *
        ((∏ r ∈ nonMultiplesUpTo p m, ((p : ℤ) * X + (r : ℤ))) -
          ∏ r ∈ nonMultiplesUpTo p m, ((0 : ℤ) + (r : ℤ))) →
      p ^ (δ + padicValNat p a + padicValNat p b + padicValNat p c +
          padicValNat p (a.choose b)) ∣
        (p * a).choose (p * b) - a.choose b := by
    intro m X t hX hst hsum hid
    set U := nonMultiplesUpTo p m
    have hG : (p : ℤ) ^ (δ + t + 2 * padicValNat p m) ∣
        (∏ r ∈ U, ((p : ℤ) * X + (r : ℤ))) - ∏ r ∈ U, ((0 : ℤ) + (r : ℤ)) := by
      obtain ⟨h5, h3⟩ := jk_eval_sub_dvd hp hp3 hX hst
      rcases hδ with ⟨hp5, rfl⟩ | ⟨rfl, rfl⟩
      · exact h5 hp5
      · exact h3 rfl
    have hprod_dvd : (p : ℤ) ^ (δ + padicValNat p a + padicValNat p b + padicValNat p c +
          padicValNat p (a.choose b)) ∣
        (∏ r ∈ U, (r : ℤ)) * (((p * a).choose (p * b) : ℤ) - (a.choose b : ℤ)) := by
      rw [hid]
      have hexp : δ + padicValNat p a + padicValNat p b + padicValNat p c +
          padicValNat p (a.choose b) =
          padicValNat p (a.choose b) + (δ + t + 2 * padicValNat p m) := by omega
      rw [hexp, pow_add]
      exact mul_dvd_mul (hpow_int (a.choose b)) hG
    have hsub_cast : (((p * a).choose (p * b) - a.choose b : ℕ) : ℤ) =
        ((p * a).choose (p * b) : ℤ) - (a.choose b : ℤ) := Nat.cast_sub hle_ch
    rw [← hsub_cast, ← Nat.cast_prod, ← Nat.cast_mul, ← Int.natCast_pow,
      Int.natCast_dvd_natCast] at hprod_dvd
    have hE_cop : Nat.Coprime (∏ r ∈ U, r) p :=
      Nat.Coprime.prod_left fun r hr => mem_nonMultiplesUpTo_coprime hp hr
    exact (Nat.Coprime.pow_left _ hE_cop.symm).dvd_of_dvd_mul_left hprod_dvd
  -- Dispatch according to which of `a`, `b`, `c = a - b` has the largest `p`-adic valuation.
  have htri := padicValNat_add_min_eq hp hb hc
  rw [ha] at htri
  rcases htri with ⟨hle, heq⟩ | ⟨hle, heq⟩ | ⟨hle, heq⟩
  · refine hfinish b (-(a : ℤ)) (padicValNat p a) (dvd_neg.mpr (hpow_int a)) hle (by omega) ?_
    have hid := choose_scaled_identity_one hp hp3 (Nat.le_of_lt hba)
    simpa only [mul_neg, ← Int.natCast_mul] using hid
  · refine hfinish c (b : ℤ) (padicValNat p b) (hpow_int b) hle (by omega) ?_
    have hid := (choose_scaled_identity_two hp (Nat.le_of_lt hba)).right
    simpa only [← Int.natCast_mul] using hid
  · have hid := (choose_scaled_identity_two hp (Nat.sub_le a b)).right
    have hac : a - c = b := by omega
    have hsym1 : a.choose c = a.choose b := Nat.choose_symm (Nat.le_of_lt hba)
    have hsym2 : (p * a).choose (p * c) = (p * a).choose (p * b) := by
      have h1 := Nat.choose_symm (Nat.mul_le_mul_left p (Nat.le_of_lt hba))
      rw [← Nat.mul_sub_left_distrib] at h1
      exact h1
    rw [hac, hsym1, hsym2] at hid
    refine hfinish b (c : ℤ) (padicValNat p c) (hpow_int c) (by omega) (by omega) ?_
    simpa only [← Int.natCast_mul] using hid

end OddPrime

/-- E. Jacobsthal (1952) and G. S. Kazandzidis's (1968) valuation-boosted binomial supercongruence:
for every prime `p ≥ 5` and all `1 ≤ b < a`, `C(p a, p b) - C(a, b)` is divisible by
`p ^ (3 + v_p(a) + v_p(b) + v_p(a - b) + v_p(C(a, b)))`; for `p = 3` it is divisible by
`3 ^ (2 + v_3(a) + v_3(b) + v_3(a - b) + v_3(C(a, b)))`, and `3 ^ 3` fails at `(a, b) = (2, 1)`. -/
theorem jacobsthal_kazandzidis_choose_dvd :
    (∀ p a b : ℕ, p.Prime → 5 ≤ p → 1 ≤ b → b < a →
        p ^ (3 + padicValNat p a + padicValNat p b + padicValNat p (a - b) +
            padicValNat p (a.choose b)) ∣
          (p * a).choose (p * b) - a.choose b) ∧
      (∀ a b : ℕ, 1 ≤ b → b < a →
        3 ^ (2 + padicValNat 3 a + padicValNat 3 b + padicValNat 3 (a - b) +
            padicValNat 3 (a.choose b)) ∣
          (3 * a).choose (3 * b) - a.choose b) ∧
      ¬ 3 ^ 3 ∣ (3 * 2).choose (3 * 1) - (2 : ℕ).choose 1 :=
  ⟨fun _ _ _ hp hp5 hb hba =>
      jacobsthal_kazandzidis_core hp (by omega) (Or.inl ⟨hp5, rfl⟩) hb hba,
    fun _ _ hb hba =>
      jacobsthal_kazandzidis_core Nat.prime_three le_rfl (Or.inr ⟨rfl, rfl⟩) hb hba,
    by decide⟩

end Cslib.NumberTheory.SylvesterSchurAndKummer
