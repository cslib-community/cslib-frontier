/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.RingTheory.PowerSeries.PowerSums
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.LinearCombination

/-!
# Error locators with multiplicities

An error word with integer values `m` and locators `α` has two locator polynomials: the product of
`(1 - α_j X) ^ m_j` over the positive entries, and the product of `(1 - α_j X) ^ (-m_j)` over the
negative ones. The first is `posLocator α m` and the second is `posLocator α (-m)`. They play the
part of the error-locator polynomial when errors are counted in the Lee metric [Roth2006],
§§10.3–10.4.

## Main definitions

* `Cslib.Code.posLocator`: the locator polynomial of the positive part of an integer word.
* `Cslib.Code.locatorRatio`: the power series of the ratio of the two locator polynomials.

## Main results

* `Cslib.Code.rootMultiplicity_posLocator`: the multiplicity of `α_i⁻¹` is the positive part of
  the entry at `i`.
* `Cslib.Code.isCoprime_posLocator_neg`: the two locator polynomials are coprime.
* `Cslib.Code.isNewtonPair_locatorRatio`: Newton's identities for the ratio of the two and the
  syndrome of the word.
* `Cslib.Code.nonneg_of_coeff_locatorRatio_eq_zero`: a word has no negative entries if enough
  coefficients of the ratio vanish.
* `Cslib.Code.eq_zero_of_sum_mul_pow_eq_zero`: an integer word whose positive and negative parts
  are both less than `N` is zero if its power sums at `1, …, N - 1` vanish.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §§10.3–10.4, pp. 302–311][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Polynomial Cslib.ForMathlib.PowerSeries

variable {ι E : Type*} [Fintype ι] [Field E] {α : ι → E} {m : ι → ℤ}

/-- The product of `(1 - α_j X) ^ m_j` over the positive entries of an integer word `m`. The
product over the negative entries is `posLocator α (-m)`. -/
noncomputable def posLocator (α : ι → E) (m : ι → ℤ) : E[X] :=
  ∏ j, (1 - C (α j) * X) ^ (m j).toNat

private theorem one_sub_eq {a : E} (ha : a ≠ 0) :
    (1 - C a * X : E[X]) = C (-a) * (X - C a⁻¹) := by
  rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ ha]
  simp only [C_neg, C_1]
  ring

private theorem one_sub_ne_zero (a : E) : (1 - C a * X : E[X]) ≠ 0 := fun h => by
  simpa using congrArg (eval 0) h

private theorem isCoprime_one_sub {a b : E} (hab : a ≠ b) :
    IsCoprime (1 - C a * X : E[X]) (1 - C b * X) := by
  have hne : a - b ≠ 0 := sub_ne_zero.2 hab
  refine ⟨C (-(a - b)⁻¹ * b), C ((a - b)⁻¹ * a), ?_⟩
  have h1 : C ((a - b)⁻¹) * (C a - C b) = (1 : E[X]) := by
    rw [← C_sub, ← C_mul, inv_mul_cancel₀ hne, C_1]
  simp only [C_mul, C_neg]
  linear_combination h1

theorem posLocator_ne_zero (α : ι → E) (m : ι → ℤ) : posLocator α m ≠ 0 :=
  prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (one_sub_ne_zero _)

@[simp]
theorem coeff_zero_posLocator (α : ι → E) (m : ι → ℤ) : (posLocator α m).coeff 0 = 1 := by
  simp [posLocator, coeff_zero_eq_eval_zero, eval_prod]

theorem posLocator_of_nonpos (α : ι → E) (h : ∀ j, m j ≤ 0) : posLocator α m = 1 :=
  prod_eq_one fun j _ => by rw [Int.toNat_of_nonpos (h j), pow_zero]

theorem natDegree_posLocator (h0 : ∀ j, α j ≠ 0) (m : ι → ℤ) :
    (posLocator α m).natDegree = ∑ j, (m j).toNat := by
  rw [posLocator, natDegree_prod _ _ fun _ _ => pow_ne_zero _ (one_sub_ne_zero _)]
  refine sum_congr rfl fun j _ => ?_
  rw [natDegree_pow, one_sub_eq (h0 j), natDegree_C_mul (neg_ne_zero.2 (h0 j)),
    natDegree_X_sub_C, mul_one]

/-- The multiplicity of `α_i⁻¹` as a root of the locator is the positive part of the entry at
`i`. -/
theorem rootMultiplicity_posLocator (hα : Function.Injective α) (h0 : ∀ j, α j ≠ 0) (m : ι → ℤ)
    (i : ι) : (posLocator α m).rootMultiplicity (α i)⁻¹ = (m i).toNat := by
  classical
  rw [← count_roots, posLocator,
    roots_prod _ _ (prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (one_sub_ne_zero _)),
    Multiset.count_bind, ← Finset.sum_eq_multiset_sum, sum_eq_single i]
  · rw [roots_pow, one_sub_eq (h0 i), roots_C_mul _ (neg_ne_zero.2 (h0 i)), roots_X_sub_C,
      Multiset.count_nsmul, Multiset.count_singleton_self, mul_one]
  · intro j _ hj
    rw [roots_pow, one_sub_eq (h0 j), roots_C_mul _ (neg_ne_zero.2 (h0 j)), roots_X_sub_C,
      Multiset.count_nsmul, Multiset.count_singleton,
      ite_eq_right fun h => hj (hα (inv_injective h)).symm, mul_zero]
  · simp

/-- The locators of the positive and the negative entries are coprime. -/
theorem isCoprime_posLocator_neg (hα : Function.Injective α) (m : ι → ℤ) :
    IsCoprime (posLocator α m) (posLocator α (-m)) := by
  refine IsCoprime.prod_left fun i _ => IsCoprime.prod_right fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    rcases le_total (m i) 0 with h | h
    · rw [Int.toNat_of_nonpos h, pow_zero]
      exact isCoprime_one_left
    · rw [Pi.neg_apply, Int.toNat_of_nonpos (by omega : -m i ≤ 0), pow_zero]
      exact isCoprime_one_right
  · exact (isCoprime_one_sub fun h => hij (hα h)).pow

/-- A polynomial whose multiplicity at every `α_j⁻¹` is at least the positive part of the entry at
`j` is a multiple of the locator. -/
theorem posLocator_dvd (hα : Function.Injective α) (h0 : ∀ j, α j ≠ 0) {P : E[X]}
    (h : ∀ j, (m j).toNat ≤ P.rootMultiplicity (α j)⁻¹) : posLocator α m ∣ P := by
  rcases eq_or_ne P 0 with rfl | hP
  · exact dvd_zero _
  refine Finset.prod_dvd_of_coprime
    (fun i _ j _ hij => (isCoprime_one_sub fun h => hij (hα h)).pow) fun j _ => ?_
  rw [one_sub_eq (h0 j), mul_pow, ← C_pow,
    (isUnit_C.2 (pow_ne_zero _ (neg_ne_zero.2 (h0 j))).isUnit).mul_left_dvd]
  exact (le_rootMultiplicity_iff hP).1 (h j)

private theorem coe_posLocator (α : ι → E) (m : ι → ℤ) :
    (posLocator α m : PowerSeries E) =
      ∏ j, (1 - PowerSeries.C (α j) * PowerSeries.X) ^ (m j).toNat := by
  rw [posLocator, ← coeToPowerSeries.ringHom_apply, map_prod]
  simp

/-- The ratio of the locators of the positive and the negative entries, as a power series. -/
noncomputable def locatorRatio (α : ι → E) (m : ι → ℤ) : PowerSeries E :=
  posLocator α m * (posLocator α (-m) : PowerSeries E)⁻¹

theorem locatorRatio_mul (α : ι → E) (m : ι → ℤ) :
    locatorRatio α m * (posLocator α (-m) : PowerSeries E) = posLocator α m := by
  rw [locatorRatio, mul_assoc, PowerSeries.inv_mul_cancel, mul_one]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe, coeff_zero_posLocator]
  exact one_ne_zero

@[simp]
theorem coeff_zero_locatorRatio (α : ι → E) (m : ι → ℤ) :
    PowerSeries.coeff 0 (locatorRatio α m) = 1 := by
  have h := congrArg (PowerSeries.coeff 0) (locatorRatio_mul α m)
  rwa [PowerSeries.coeff_mul, Nat.antidiagonal_zero, sum_singleton, coeff_coe, coeff_coe,
    coeff_zero_posLocator, coeff_zero_posLocator, mul_one] at h

/-- **Newton's identities for an integer word**: the ratio of the two locator polynomials and the
power sums `∑ m_j α_j ^ ℓ`, `ℓ ≥ 1`. -/
theorem isNewtonPair_locatorRatio (α : ι → E) (m : ι → ℤ) (N : ℕ) :
    IsNewtonPair (fun i => PowerSeries.coeff i (locatorRatio α m))
      (fun ℓ => ∑ j, (m j : E) * α j ^ ℓ) N := by
  intro i hi hN
  have h := ratio_mul_powerSumSeries univ univ (fun j => (m j).toNat) (fun j => ((-m) j).toNat)
    α α (ψ := locatorRatio α m) (by rw [← coe_posLocator, ← coe_posLocator, locatorRatio_mul])
  rw [← isNewtonPair_of_mul_eq (by rw [map_sub, coeff_powerSumSeries,
    coeff_powerSumSeries, ite_eq_left rfl, ite_eq_left rfl, sub_zero]) h N i hi hN]
  refine sum_congr rfl fun ℓ hℓ => congrArg (_ * ·) ?_
  have hne : i - ℓ ≠ 0 := (Nat.sub_pos_of_lt (mem_range.1 hℓ)).ne'
  beta_reduce
  rw [map_sub, coeff_powerSumSeries, coeff_powerSumSeries, ite_eq_right hne, ite_eq_right hne,
    ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sub_mul, Pi.neg_apply]
  congr 1
  exact_mod_cast congrArg (Int.cast (R := E)) (Int.toNat_sub_toNat_neg (m j)).symm

/-- If the coefficients of the ratio of the locators vanish strictly between `d` and `N`, and `N`
exceeds both the sum of the positive entries and `d` plus the sum of the negative entries, then the
ratio is a polynomial. Since the locators are coprime, the word has no negative entries. -/
theorem nonneg_of_coeff_locatorRatio_eq_zero (hα : Function.Injective α) (h0 : ∀ j, α j ≠ 0)
    {d N : ℕ} (hp : ∑ j, (m j).toNat < N) (hn : d + ∑ j, (-m j).toNat < N)
    (h : ∀ i, d < i → i < N → PowerSeries.coeff i (locatorRatio α m) = 0) (j : ι) : 0 ≤ m j := by
  set φ : E[X] := PowerSeries.trunc N (locatorRatio α m) with hφdef
  have hφ (i : ℕ) : φ.coeff i = if i < N then PowerSeries.coeff i (locatorRatio α m) else 0 :=
    PowerSeries.coeff_trunc _ _ _
  have hφdeg : φ.natDegree ≤ d := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [hφ]
    split_ifs with hiN
    exacts [h i hi hiN, rfl]
  have hdvd : posLocator α (-m) ∣ posLocator α m := by
    refine ⟨φ, ?_⟩
    rw [mul_comm]
    ext i
    rcases lt_or_ge i N with hi | hi
    · rw [← coeff_coe, ← locatorRatio_mul, PowerSeries.coeff_mul, coeff_mul]
      refine sum_congr rfl fun ab hab => ?_
      have := mem_antidiagonal.1 hab
      rw [hφ, ite_eq_left (by omega), coeff_coe]
    · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt]
      · refine natDegree_mul_le.trans_lt ?_
        rw [natDegree_posLocator h0]
        simp only [Pi.neg_apply]
        omega
      · rw [natDegree_posLocator h0]
        omega
  have hdeg := natDegree_eq_zero_of_isUnit
    ((isCoprime_posLocator_neg hα m).symm.isUnit_of_dvd' dvd_rfl hdvd)
  rw [natDegree_posLocator h0] at hdeg
  have := Int.toNat_eq_zero.1 (sum_eq_zero_iff.1 hdeg j (mem_univ j))
  rw [Pi.neg_apply] at this
  omega

/-- An integer word is zero if its power sums at `1, …, N - 1` vanish and the sums of its positive
and of its negative entries are less than `N`. The positive integers below `N` must be nonzero in
the field. This is the common step of [Roth2006], Theorems 10.4 and 10.9. -/
theorem eq_zero_of_sum_mul_pow_eq_zero (hα : Function.Injective α) (h0 : ∀ j, α j ≠ 0) {N : ℕ}
    (hN : ∀ i : ℕ, 0 < i → i < N → (i : E) ≠ 0) (hp : ∑ j, (m j).toNat < N)
    (hn : ∑ j, (-m j).toNat < N)
    (hS : ∀ ℓ, 0 < ℓ → ℓ < N → ∑ j, (m j : E) * α j ^ ℓ = 0) : m = 0 := by
  have hone : IsNewtonPair (fun i => if i = 0 then (1 : E) else 0) (fun _ => 0) N := by
    intro i hi _
    simp [hi.ne']
  have key (m : ι → ℤ) (hp : ∑ j, (m j).toNat < N) (hn : ∑ j, (-m j).toNat < N)
      (hS : ∀ ℓ, 0 < ℓ → ℓ < N → ∑ j, (m j : E) * α j ^ ℓ = 0) (j : ι) : 0 ≤ m j := by
    refine nonneg_of_coeff_locatorRatio_eq_zero hα h0 (d := 0) hp (by omega) (fun i hi0 hi => ?_) j
    have h := (isNewtonPair_locatorRatio α m N).eq_of_eq hone (by simp) hS
      (fun i hi0 hi => mul_right_injective₀ (hN i hi0 hi)) i hi
    simpa [hi0.ne'] using h
  funext j
  have h1 := key m hp hn hS j
  have h2 := key (-m) (by simpa using hn) (by simpa using hp)
    (fun ℓ hℓ0 hℓ => by simpa using hS ℓ hℓ0 hℓ) j
  rw [Pi.neg_apply] at h2
  rw [Pi.zero_apply]
  omega

end Cslib.Code
