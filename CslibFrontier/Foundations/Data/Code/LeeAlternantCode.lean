/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.AlternantCode
public import CslibFrontier.Foundations.Data.Code.LeeMetric
import CslibFrontier.Foundations.Data.Code.MultiplicityLocator
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The minimum Lee distance of alternant, GRS and Berlekamp codes

Let `p` be a prime and let `E` be an extension of `ZMod p`. The normalized alternant code of
redundancy `ϱ` consists of the words `c` over `ZMod p` with `∑ c_j α_j ^ ℓ = 0` for `ℓ < ϱ`. In the
Lee metric its minimum distance is at least `2 ϱ` for `ϱ ≤ p / 2`, and for a normalized GRS code
over `ZMod p` itself the bound holds without the restriction on `ϱ` [Roth2006], §10.3. In the
Hamming metric the corresponding bound is `ϱ + 1`.

A Berlekamp code takes only the odd powers `β_j, β_j ^ 3, …, β_j ^ (2 τ - 1)` of locators with
`β_i ≠ ± β_j`. It is the alternant code with locators `β_j ^ 2` and multipliers `β_j`. Its minimum
Lee distance is at least `2 τ + 1` for `τ < p / 2` [Roth2006], §10.6.

## Main definitions

* `Cslib.Code.berlekampCode`: the Berlekamp code with locators `β` and `τ` odd powers.

## Main results

* `Cslib.Code.two_mul_le_minLeeDist_alternantCode`: `2 ϱ ≤ d` for alternant codes, `2 ϱ ≤ p`.
* `Cslib.Code.minLeeDist_alternantCode_le`: for locators that contain a translate of the prime
  field, `d ≤ p` for every `ϱ < p`.
* `Cslib.Code.two_mul_le_minLeeDist_grs`: `2 ϱ ≤ d` for GRS codes over the prime field.
* `Cslib.Code.two_mul_add_one_le_minLeeDist_berlekampCode`: `2 τ + 1 ≤ d` for Berlekamp codes.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §§10.3 and 10.6, pp. 302–306 and 314–316]
  [Roth2006]
-/

public section

namespace Cslib.Code

open Finset Polynomial Cslib.ForMathlib.PowerSeries

variable {p : ℕ} [Fact p.Prime] {ι E : Type*} [Fintype ι] [Field E]

/-! ### Membership and integer representatives -/

/-- Membership in the normalized alternant code of redundancy `ϱ`: the power sums
`∑ c_j α_j ^ ℓ` vanish for `ℓ < ϱ`. -/
theorem mem_alternantCode_one_iff {F : Type*} [Field F] [Algebra F E] {α : ι → E} {ϱ : ℕ}
    {c : ι → F} :
    c ∈ alternantCode F α 1 (ϱ + 1) ↔
      ∀ ℓ < ϱ, ∑ j, algebraMap F E (c j) * α j ^ ℓ = 0 := by
  rw [alternantCode, mem_subfieldSubcode, mem_parityCheckCode_grsParityCheck, Nat.add_sub_cancel]
  simp

/-- The Lee weight is the sum of the positive entries plus the sum of the negative entries of the
representatives of least absolute value. -/
theorem leeNorm_eq_sum_toNat_add {q : ℕ} (c : ι → ZMod q) :
    leeNorm c = ∑ j, (c j).valMinAbs.toNat + ∑ j, (-(c j).valMinAbs).toNat := by
  rw [leeNorm, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by omega

private theorem sum_toNat_sub (m : ι → ℤ) :
    ((∑ j, (m j).toNat : ℕ) : ℤ) - ((∑ j, (-m j).toNat : ℕ) : ℤ) = ∑ j, m j := by
  push_cast
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by omega

section Extension

variable [Algebra (ZMod p) E]

/-- In an extension of `ZMod p` the positive integers below `p` are not zero. -/
theorem natCast_ne_zero_of_lt {i : ℕ} (hi0 : 0 < i) (hi : i < p) : (i : E) ≠ 0 := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  rw [Ne, CharP.cast_eq_zero_iff E p]
  exact Nat.not_dvd_of_pos_of_lt hi0 hi

private theorem algebraMap_eq_intCast (a : ZMod p) :
    algebraMap (ZMod p) E a = (a.valMinAbs : E) := by
  rw [← map_intCast (algebraMap (ZMod p) E), ZMod.coe_valMinAbs]

omit [Fintype ι] in
private theorem eq_zero_of_valMinAbs {q : ℕ} {c : ι → ZMod q}
    (h : (fun j => (c j).valMinAbs) = 0) : c = 0 :=
  funext fun j => (ZMod.valMinAbs_eq_zero _).1 (congrFun h j)

/-! ### Alternant codes -/

/-- **Minimum Lee distance of alternant codes** [Roth2006], Theorem 10.4, p. 303: a normalized
alternant code over `ZMod p` with distinct locators and redundancy `ϱ ≤ p / 2` has minimum Lee
distance at least `2 ϱ`. The book assumes that the locators and the code are nonzero. Here one
locator may be zero, and the zero code has distance `⊤`. -/
theorem two_mul_le_minLeeDist_alternantCode {α : ι → E} (hα : Function.Injective α)
    {ϱ : ℕ} (hϱ : 2 * ϱ ≤ p) :
    ((2 * ϱ : ℕ) : ℕ∞) ≤ minLeeDist (alternantCode (ZMod p) α 1 (ϱ + 1) : Set (ι → ZMod p)) := by
  classical
  rw [le_minLeeDist_iff_leeNorm]
  intro c hc hc0
  rw [Nat.cast_le]
  by_contra! hlt
  rw [mem_alternantCode_one_iff] at hc
  have hsum := leeNorm_eq_sum_toNat_add c
  -- the sum of the representatives is a multiple of `p` of absolute value less than `p`
  have hdvd : (p : ℤ) ∣ ∑ j, (c j).valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := hc 0 (by omega)
    simp only [pow_zero, mul_one, ← map_sum, map_eq_zero] at h
    simpa using h
  rw [← sum_toNat_sub] at hdvd
  have heq := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; omega)
  have hz : ∑ j, (c j).valMinAbs = 0 := by rw [← sum_toNat_sub, heq]
  -- the checks of positive exponent determine the entries at the nonzero locators
  have hne (j : ι) (hj : α j ≠ 0) : (c j).valMinAbs = 0 := by
    have hp := Fintype.sum_subtype_add_sum_subtype (fun j => α j ≠ 0)
      fun j => ((c j).valMinAbs).toNat
    have hn := Fintype.sum_subtype_add_sum_subtype (fun j => α j ≠ 0)
      fun j => (-(c j).valMinAbs).toNat
    refine congrFun (eq_zero_of_sum_mul_pow_eq_zero (α := fun j : {j // α j ≠ 0} => α j)
      (m := fun j => (c j).valMinAbs) (hα.comp Subtype.val_injective) (fun j => j.property) (N := ϱ)
      (fun i hi0 hi => natCast_ne_zero_of_lt (p := p) hi0 (by omega)) (by omega) (by omega)
      fun ℓ hℓ0 hℓ => ?_) ⟨j, hj⟩
    have h := hc ℓ hℓ
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => α j ≠ 0),
      sum_eq_zero (s := (univ : Finset {j // ¬α j ≠ 0})) fun j _ => by
        rw [not_not.1 j.property, zero_pow hℓ0.ne', mul_zero], add_zero] at h
    simpa only [algebraMap_eq_intCast] using h
  -- at most one locator is zero, and its entry is the sum of all entries
  refine hc0 (eq_zero_of_valMinAbs (funext fun j => ?_))
  by_cases hj : α j = 0
  · rwa [sum_eq_single j (fun i _ hij => hne i fun hi => hij (hα (hi.trans hj.symm)))
      (by simp)] at hz
  · exact hne j hj

/-- **The bound for alternant codes needs a condition on the redundancy** [Roth2006], p. 304: if
the locators include all `b + a` with `a ∈ ZMod p`, then the code has a word of Lee weight `p` for
every redundancy `ϱ < p`. -/
theorem minLeeDist_alternantCode_le {α : ι → E} {ϱ : ℕ} (hϱ : ϱ < p)
    (b : E) (e : ZMod p → ι) (he : ∀ a, α (e a) = b + algebraMap (ZMod p) E a) :
    minLeeDist (alternantCode (ZMod p) α 1 (ϱ + 1) : Set (ι → ZMod p)) ≤ p := by
  classical
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have heinj : Function.Injective e := fun a a' h => by
    have := (he a).symm.trans ((congrArg α h).trans (he a'))
    exact (algebraMap (ZMod p) E).injective (add_left_cancel this)
  set c : ι → ZMod p := fun i => if i ∈ univ.image e then 1 else 0 with hc
  have hmem : c ∈ alternantCode (ZMod p) α 1 (ϱ + 1) := by
    rw [mem_alternantCode_one_iff]
    intro ℓ hℓ
    have h1 : ∑ j, algebraMap (ZMod p) E (c j) * α j ^ ℓ =
        ∑ a : ZMod p, (b + algebraMap (ZMod p) E a) ^ ℓ := by
      simp only [hc, apply_ite (algebraMap (ZMod p) E), map_one, map_zero, ite_mul, one_mul,
        zero_mul, sum_ite_mem, univ_inter]
      rw [sum_image fun a _ a' _ h => heinj h]
      exact sum_congr rfl fun a _ => by rw [he]
    rw [h1]
    simp only [add_pow]
    rw [sum_comm]
    refine sum_eq_zero fun i hi => ?_
    rw [← sum_mul, ← mul_sum]
    have h2 : ∑ a : ZMod p, algebraMap (ZMod p) E a ^ (ℓ - i) = 0 := by
      simp only [← map_pow, ← map_sum]
      rw [FiniteField.sum_pow_lt_card_sub_one, map_zero]
      rw [ZMod.card]
      omega
    rw [h2, mul_zero, zero_mul]
  have hne : c ≠ 0 := fun h => by
    have := congrFun h (e 0)
    simp [hc] at this
  refine (minLeeDist_le_leeDist hmem (zero_mem _) hne).trans ?_
  rw [leeDist_zero_right, Nat.cast_le]
  calc leeNorm c ≤ ∑ i, ((if i ∈ univ.image e then 1 else 0 : ℤ)).natAbs := by
        convert leeNorm_intCast_le (q := p) fun i => if i ∈ univ.image e then (1 : ℤ) else 0
          using 2
        simp [hc]
    _ = p := by
        simp only [apply_ite Int.natAbs, Int.natAbs_one, Int.natAbs_zero, sum_ite_mem, univ_inter]
        rw [sum_const, card_image_of_injective _ heinj, card_univ, ZMod.card, smul_eq_mul, mul_one]

end Extension

/-! ### GRS codes over the prime field -/

section PrimeField

variable {α : ι → ZMod p}

private theorem pow_sub_one_add (h0 : ∀ j, α j ≠ 0) (m : ι → ℤ) (ℓ : ℕ) :
    ∑ j, (m j : ZMod p) * α j ^ (p - 1 + ℓ) = ∑ j, (m j : ZMod p) * α j ^ ℓ :=
  sum_congr rfl fun j _ => by rw [pow_add, ZMod.pow_card_sub_one_eq_one (h0 j), one_mul]

private theorem eq_zero_of_forall_sum_eq_zero (hα : Function.Injective α) {c : ι → ZMod p}
    (h : ∀ ℓ < Fintype.card ι, ∑ j, c j * α j ^ ℓ = 0) : c = 0 := by
  let e := Fintype.equivFin ι
  have := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f := α ∘ e.symm) (v := c ∘ e.symm)
    (hα.comp e.symm.injective) fun i => by
      rw [← h i i.isLt, ← e.symm.sum_comp]
      rfl
  funext j
  simpa using congrFun this (e j)

/-- The case of [Roth2006], Theorem 10.5, in which the positive and the negative entries differ
by `p`. Since the power sums have period `p - 1`, the ratio of the two locators is a polynomial of
degree at most `p`, so there are no negative entries. Comparing the coefficients at twice the
first index with a nonzero power sum shows that all power sums vanish. -/
private theorem sum_toNat_ne_add_prime (hα : Function.Injective α) (h0 : ∀ j, α j ≠ 0) {ϱ : ℕ}
    (hϱ0 : 0 < ϱ) (hϱ : ϱ < p) {m : ι → ℤ} (hm : ∀ j, (m j).natAbs < p)
    (hS : ∀ ℓ < ϱ, ∑ j, (m j : ZMod p) * α j ^ ℓ = 0)
    (hlt : ∑ j, (m j).toNat + ∑ j, (-m j).toNat < 2 * ϱ) :
    ∑ j, (m j).toNat ≠ ∑ j, (-m j).toNat + p := by
  intro hpq
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set S : ℕ → ZMod p := fun ℓ => ∑ j, (m j : ZMod p) * α j ^ ℓ with hSdef
  have hper (ℓ : ℕ) : S (p - 1 + ℓ) = S ℓ := pow_sub_one_add h0 m ℓ
  have hS' : ∀ ℓ < ϱ, S ℓ = 0 := hS
  set u : ℕ → ZMod p := fun i => PowerSeries.coeff i (locatorRatio α m) with hudef
  have hu0 : u 0 = 1 := coeff_zero_locatorRatio α m
  have hnewton (i : ℕ) (hi : 0 < i) : ∑ ℓ ∈ range i, u ℓ * S (i - ℓ) = -(i * u i) :=
    isNewtonPair_locatorRatio α m (i + 1) i hi (Nat.lt_succ_self i)
  have hcast (i : ℕ) (hi : 0 < i) (hi2 : i < 2 * p) (hip : i ≠ p) : (i : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    rcases lt_or_gt_of_ne hip with h | h
    · exact Nat.not_dvd_of_pos_of_lt hi h
    · exact Nat.not_dvd_of_lt_of_lt_mul_succ (k := 1) (by omega) (by omega)
  -- as long as the power sums below `t` vanish, so do the coefficients
  have hprefix (t : ℕ) (ht : t ≤ p) (hz : ∀ ℓ < t, S ℓ = 0) : ∀ i, 0 < i → i < t → u i = 0 := by
    intro i hi hit
    have h := hnewton i hi
    rw [sum_eq_zero fun ℓ _ => by rw [hz (i - ℓ) (by omega), mul_zero]] at h
    exact (mul_eq_zero.1 (neg_eq_zero.1 h.symm)).resolve_left (hcast i hi (by omega) (by omega))
  have hsmall := hprefix ϱ hϱ.le hS'
  have hlarge (i : ℕ) (hi : p < i) (hi2 : i < 2 * ϱ) : u i = 0 := by
    have h := hnewton i (by omega)
    rw [sum_eq_zero fun ℓ hℓ => ?_] at h
    · exact (mul_eq_zero.1 (neg_eq_zero.1 h.symm)).resolve_left
        (hcast i (by omega) (by omega) (by omega))
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ0
    · rw [Nat.sub_zero, show i = p - 1 + (i - (p - 1)) by omega, hper, hS' _ (by omega), mul_zero]
    · rcases lt_or_ge ℓ ϱ with hℓϱ | hℓϱ
      · rw [hsmall ℓ hℓ0 hℓϱ, zero_mul]
      · rw [hS' (i - ℓ) (by omega), mul_zero]
  -- the ratio is a polynomial, so there are no negative entries
  have hnonneg := nonneg_of_coeff_locatorRatio_eq_zero hα h0 (d := p) (N := 2 * ϱ) (by omega)
    (by omega) hlarge
  have hdeg : ∑ j, (-m j).toNat = 0 :=
    sum_eq_zero fun j _ => Int.toNat_of_nonpos (neg_nonpos.2 (hnonneg j))
  have hneg : posLocator α (-m) = 1 := posLocator_of_nonpos α fun j => neg_nonpos.2 (hnonneg j)
  have hucoeff (i : ℕ) : u i = (posLocator α m).coeff i := by
    have h := locatorRatio_mul α m
    rw [hneg, Polynomial.coe_one, mul_one] at h
    rw [hudef]
    simp only [h, coeff_coe]
  have hubig (i : ℕ) (hi : p < i) : u i = 0 := by
    rw [hucoeff, coeff_eq_zero_of_natDegree_lt]
    rw [natDegree_posLocator h0]
    omega
  -- all power sums vanish
  have hall (ℓ : ℕ) : S ℓ = 0 := by
    induction ℓ using Nat.strong_induction_on with
    | _ t ih =>
      rcases lt_or_ge t ϱ with ht | ht
      · exact hS' t ht
      rcases le_or_gt (p - 1) t with ht1 | ht1
      · rw [show t = p - 1 + (t - (p - 1)) by omega, hper]
        exact ih _ (by omega)
      have hupre := hprefix t (by omega) ih
      have h1 := hnewton t (by omega)
      rw [sum_eq_single 0 (fun ℓ hℓ hℓ0 => by
        rw [ih (t - ℓ) (by omega), mul_zero]) fun h => absurd (mem_range.2 (by omega)) h,
        hu0, one_mul, Nat.sub_zero] at h1
      have h2 := hnewton (2 * t) (by omega)
      rw [hubig (2 * t) (by omega), mul_zero, neg_zero, sum_eq_single t (fun ℓ hℓ hℓt => ?_)
        fun h => absurd (mem_range.2 (by omega)) h, show 2 * t - t = t by omega] at h2
      · rcases mul_eq_zero.1 h2 with h | h
        · rw [h1, h, mul_zero, neg_zero]
        · exact h
      · rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ0
        · rw [Nat.sub_zero, show 2 * t = p - 1 + (2 * t - (p - 1)) by omega, hper,
            ih _ (by omega), mul_zero]
        · rcases lt_or_ge ℓ t with h | h
          · rw [hupre ℓ hℓ0 h, zero_mul]
          · rw [ih (2 * t - ℓ) (by omega), mul_zero]
  have hm0 := eq_zero_of_forall_sum_eq_zero hα (c := fun j => (m j : ZMod p)) fun ℓ _ => hall ℓ
  have : ∑ j, (m j).toNat = 0 := sum_eq_zero fun j _ => by
    have h := Int.eq_zero_of_abs_lt_dvd
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun hm0 j))
      (by rw [Int.abs_eq_natAbs]; exact_mod_cast hm j)
    rw [h, Int.toNat_zero]
  omega

/-- **Minimum Lee distance of GRS codes over a prime field** [Roth2006], Theorem 10.5, p. 305: a
normalized GRS code over `ZMod p` with distinct nonzero locators and redundancy `ϱ` has minimum
Lee distance at least `2 ϱ`. The book assumes `1 ≤ ϱ < n`. For `ϱ ≥ n` the code is zero and its
distance is `⊤`. -/
theorem two_mul_le_minLeeDist_grs (hα : Function.Injective α) (h0 : ∀ j, α j ≠ 0) (ϱ : ℕ) :
    ((2 * ϱ : ℕ) : ℕ∞) ≤
      minLeeDist (parityCheckCode (grsParityCheck α 1 ϱ) : Set (ι → ZMod p)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [le_minLeeDist_iff_leeNorm]
  intro c hc hc0
  rw [Nat.cast_le]
  by_contra! hlt
  rw [mem_parityCheckCode_grsParityCheck] at hc
  replace hc : ∀ ℓ < ϱ, ∑ j, ((c j).valMinAbs : ZMod p) * α j ^ ℓ = 0 := by simpa using hc
  have hcard : Fintype.card ι < p := by
    rw [← ZMod.card p]
    exact Fintype.card_lt_of_injective_of_notMem α hα (b := 0) fun ⟨j, hj⟩ => h0 j hj
  rcases le_or_gt p ϱ with hϱ | hϱ
  · exact hc0 (eq_zero_of_forall_sum_eq_zero hα fun ℓ hℓ => by simpa using hc ℓ (by omega))
  have hsum := leeNorm_eq_sum_toNat_add c
  have hdvd : (p : ℤ) ∣ ∑ j, (c j).valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using hc 0 (by omega)
  rw [← sum_toNat_sub] at hdvd
  have hm (j : ι) : ((c j).valMinAbs).natAbs < p :=
    (ZMod.natAbs_valMinAbs_le _).trans_lt (Nat.div_lt_self (by omega) one_lt_two)
  obtain ⟨k, hk⟩ := hdvd
  have hk1 : -2 < k := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg p)
    omega
  have hk2 : k < 2 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg p)
    omega
  obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  · refine sum_toNat_ne_add_prime hα h0 (by omega) hϱ (m := fun j => -(c j).valMinAbs)
      (fun j => by rw [Int.natAbs_neg]; exact hm j) (fun ℓ hℓ => ?_) ?_ ?_
    · simpa using hc ℓ hℓ
    · simp only [neg_neg]
      omega
    · simp only [neg_neg]
      omega
  · refine hc0 (eq_zero_of_valMinAbs (eq_zero_of_sum_mul_pow_eq_zero hα h0 (N := ϱ)
      (fun i hi0 hi => ?_) (by omega) (by omega) fun ℓ _ hℓ => hc ℓ hℓ))
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hi0 (by omega)
  · exact sum_toNat_ne_add_prime hα h0 (by omega) hϱ hm hc (by omega) (by omega)

end PrimeField

/-! ### Berlekamp codes -/

section Berlekamp

variable [Algebra (ZMod p) E]

/-- The *Berlekamp code* over `ZMod p` with locators `β` in an extension field: the words `c` with
`∑ c_j β_j ^ (2 u + 1) = 0` for `u < τ` (`mem_berlekampCode_iff`). It is the alternant code with
locators `β_j ^ 2`, multipliers `β_j` and redundancy `τ`. -/
noncomputable abbrev berlekampCode (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E] (β : ι → E)
    (τ : ℕ) : Submodule (ZMod p) (ι → ZMod p) :=
  alternantCode (ZMod p) (fun j => β j ^ 2) β (τ + 1)

/-- The parity-check matrix (10.17) of [Roth2006], p. 314. -/
theorem mem_berlekampCode_iff {β : ι → E} {τ : ℕ} {c : ι → ZMod p} :
    c ∈ berlekampCode p β τ ↔
      ∀ u < τ, ∑ j, algebraMap (ZMod p) E (c j) * β j ^ (2 * u + 1) = 0 := by
  rw [berlekampCode, alternantCode, mem_subfieldSubcode, mem_parityCheckCode_grsParityCheck,
    Nat.add_sub_cancel]
  refine forall₂_congr fun u _ => Eq.congr_left (sum_congr rfl fun j _ => ?_)
  simp only [Pi.mul_apply]
  ring

omit [Fintype ι] in
/-- The locators `β_j, -β_j` of the alternant code of length `2 n` in [Roth2006], (10.18). -/
theorem injective_sumElim_neg (hp : p ≠ 2) {β : ι → E} (hβ : Function.Injective β)
    (h0 : ∀ j, β j ≠ 0) (hneg : ∀ i j, i ≠ j → β i + β j ≠ 0) :
    Function.Injective (Sum.elim β (-β)) := by
  have h2 : (2 : E) ≠ 0 := by
    exact_mod_cast natCast_ne_zero_of_lt (p := p) two_pos
      (lt_of_le_of_ne (Fact.out : p.Prime).two_le hp.symm)
  have hne (i j : ι) : β i + β j ≠ 0 := by
    rcases eq_or_ne i j with rfl | hij
    · rw [← two_mul]
      exact mul_ne_zero h2 (h0 i)
    · exact hneg i j hij
  refine hβ.sumElim (neg_injective.comp hβ) fun i j h => hne i j ?_
  rw [h, Pi.neg_apply, neg_add_cancel]

/-- **Minimum Lee distance of Berlekamp codes** [Roth2006], Theorem 10.9, p. 316: if the locators
are distinct, nonzero and have nonzero pairwise sums, then the Berlekamp code with
`τ < p / 2` has minimum Lee distance at least `2 τ + 1`. The book assumes that the code is
nonzero. Here the zero code has distance `⊤`. -/
theorem two_mul_add_one_le_minLeeDist_berlekampCode {β : ι → E} (hβ : Function.Injective β)
    (h0 : ∀ j, β j ≠ 0) (hneg : ∀ i j, i ≠ j → β i + β j ≠ 0) {τ : ℕ} (hτ : 2 * τ < p) :
    ((2 * τ + 1 : ℕ) : ℕ∞) ≤ minLeeDist (berlekampCode p β τ : Set (ι → ZMod p)) := by
  rw [le_minLeeDist_iff_leeNorm]
  intro c hc hc0
  rw [Nat.cast_le]
  rcases Nat.eq_zero_or_pos τ with rfl | hτ0
  · have := leeNorm_pos_iff.2 hc0
    omega
  by_contra! hlt
  rw [mem_berlekampCode_iff] at hc
  have hsum := leeNorm_eq_sum_toNat_add c
  -- the word `(c, -c)` has positive part and negative part `leeNorm c`, and its even power
  -- sums vanish
  set m : ι ⊕ ι → ℤ := Sum.elim (fun j => (c j).valMinAbs) (fun j => -(c j).valMinAbs) with hm
  have hm0 : m = 0 := by
    refine eq_zero_of_sum_mul_pow_eq_zero
      (injective_sumElim_neg (p := p) (by omega) hβ h0 hneg) (N := 2 * τ + 1) ?_ ?_ ?_ ?_ ?_
    · rintro (j | j)
      · exact h0 j
      · exact neg_ne_zero.2 (h0 j)
    · exact fun i hi0 hi => natCast_ne_zero_of_lt (p := p) hi0 (by omega)
    · rw [Fintype.sum_sum_type]
      simp only [hm, Sum.elim_inl, Sum.elim_inr]
      omega
    · rw [Fintype.sum_sum_type]
      simp only [hm, Sum.elim_inl, Sum.elim_inr, neg_neg]
      omega
    · intro ℓ hℓ0 hℓ
      rw [Fintype.sum_sum_type]
      simp only [hm, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Int.cast_neg]
      rcases Nat.even_or_odd' ℓ with ⟨u, rfl | rfl⟩
      · rw [← sum_add_distrib]
        refine sum_eq_zero fun j _ => ?_
        rw [(even_two_mul u).neg_pow]
        ring
      · have h := hc u (by omega)
        simp only [algebraMap_eq_intCast] at h
        have h2 : ∑ j, -((c j).valMinAbs : E) * (-β j) ^ (2 * u + 1) = 0 := by
          rw [← h]
          refine sum_congr rfl fun j _ => ?_
          rw [(odd_two_mul_add_one u).neg_pow]
          ring
        rw [h, h2, add_zero]
  exact hc0 (eq_zero_of_valMinAbs (funext fun j => congrFun hm0 (Sum.inl j)))

end Berlekamp

end Cslib.Code
