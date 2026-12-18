/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.LpNorm
public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.BooleanAnalysis.LinearityRejection
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeGranularity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural properties of Boolean Fourier spectra

Several foundational facts on the Fourier spectrum of Boolean functions from
[O'Donnell, Section 1.7][ODonnell2014]:

* **Odd-cardinality support** (`BitString.fourierCoeff_bitVal_ne_zero_of_odd_card`, Exercise 1.3):
  if a Boolean function `f` takes the value `true` on an odd number of inputs, then every Fourier
  coefficient of its `{0, 1}` indicator `bitVal ℝ ∘ f` is nonzero.
* **At most one coefficient above `1 / 2`** (`BitString.eq_of_one_half_lt_abs_fourierCoeff_signVal`,
  `BitString.exists_lpNorm_two_eq_one_two_large_fourierCoeff`, Exercise 1.5): a `±1`-valued
  Boolean function has at most one Fourier coefficient of magnitude strictly exceeding `1 / 2`,
  whereas for any nonempty coordinate type there exists a real function with `‖f‖₂ = 1` having two
  such coefficients.
* **Random Boolean functions** (`BitString.expect_fourierCoeff_signVal`,
  `BitString.expect_fourierCoeff_signVal_sq`, `BitString.variance_fourierCoeff_signVal`,
  Exercise 1.7): for a uniformly random Boolean function on `n` bits, every Fourier coefficient
  `f̂(S)` has mean `0` and variance `2⁻ⁿ`.
* **Sparsity obstruction for 2 and 3 coefficients**
  (`BitString.four_le_card_fourierSupport_signVal`,
  `BitString.card_fourierSupport_signVal_ne_two_and_three`, Exercise 1.21): a `±1`-valued Boolean
  function with at least two nonzero Fourier coefficients has at least four, so no Boolean function
  has exactly `2` or `3` nonzero Fourier coefficients.
* **Degree-2 Boolean functions** (`BitString.exists_card_le_four_dependsOn_of_mem_lowDegree_two`,
  `BitString.exists_levelWeight_two_signVal_eq_one_four_relevant`, Exercise 1.19(c)): every
  Boolean function with `W^{≤2}[f] = 1` (equivalently `deg(f) ≤ 2`) depends on at most `4`
  coordinates, and this bound is sharp—there exists a `4`-bit Boolean function with `W²[f] = 1`
  whose four coordinates are all relevant (disproving bounds of `2` or `3`, even for `W²[f] = 1`).

## Main results

* `Cslib.BitString.fourierCoeff_bitVal_ne_zero_of_odd_card`: odd support implies all Fourier
  coefficients are nonzero.
* `Cslib.BitString.eq_of_one_half_lt_abs_fourierCoeff_signVal`,
  `Cslib.BitString.exists_lpNorm_two_eq_one_two_large_fourierCoeff`: at most one coefficient
  exceeds `1 / 2` for Boolean functions, false for unit-`L²` real functions.
* `Cslib.BitString.expect_fourierCoeff_signVal`,
  `Cslib.BitString.expect_fourierCoeff_signVal_sq`,
  `Cslib.BitString.variance_fourierCoeff_signVal`: mean `0` and variance `2⁻ⁿ` for random Boolean
  functions.
* `Cslib.BitString.four_le_card_fourierSupport_signVal`,
  `Cslib.BitString.card_fourierSupport_signVal_ne_two_and_three`: no Boolean function has `2` or
  `3` nonzero Fourier coefficients.
* `Cslib.BitString.exists_card_le_four_dependsOn_of_mem_lowDegree_two`,
  `Cslib.BitString.exists_levelWeight_two_signVal_eq_one_four_relevant`: sharp `4`-coordinate
  characterization for degree-`2` Boolean functions.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators symmDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Odd-cardinality support (Exercise 1.3) -/

/-- **Odd-cardinality support implies all Fourier coefficients are nonzero**
[O'Donnell, Exercise 1.3][ODonnell2014]: if `#{x | f x = true}` is odd, then every Fourier
coefficient of the `{0, 1}` indicator `bitVal ℝ ∘ f` is nonzero. Holds for every finite `ι`. -/
theorem fourierCoeff_bitVal_ne_zero_of_odd_card (f : (ι → Bool) → Bool)
    (hodd : Odd #{x : ι → Bool | f x = true}) (S : Finset ι) :
    fourierCoeff (fun x => bitVal ℝ (f x)) S ≠ 0 := by
  rw [fourierCoeff_eq_sum]
  refine div_ne_zero ?_ (by positivity)
  have hsum : ∑ x, bitVal ℝ (f x) * chi ℝ S x =
      ((∑ x ∈ univ.filter (fun x => f x = true), chi ℤ S x : ℤ) : ℝ) := by
    rw [Int.cast_sum, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    cases hfx : f x <;> simp [chi, bitVal]
  rw [hsum, Int.cast_ne_zero]
  intro hzero
  have hmod : ((∑ x ∈ univ.filter (fun x => f x = true), chi ℤ S x : ℤ) : ZMod 2) = 0 := by
    rw [hzero, Int.cast_zero]
  have hchi_mod (x : ι → Bool) : (chi ℤ S x : ZMod 2) = 1 := by
    rw [chi_eq_neg_one_pow_parityOn]
    cases parityOn S x <;> decide
  rw [Int.cast_sum] at hmod
  simp only [hchi_mod, sum_const, nsmul_eq_mul, mul_one] at hmod
  obtain ⟨k, hk⟩ := hodd
  rw [hk] at hmod
  push_cast at hmod
  have htwo : (2 : ZMod 2) = 0 := rfl
  rw [htwo, zero_mul, zero_add] at hmod
  exact one_ne_zero hmod

/-! ### At most one Fourier coefficient exceeding `1 / 2` (Exercise 1.5) -/

/-- **At most one Fourier coefficient exceeds `1 / 2` in magnitude**
[O'Donnell, Exercise 1.5][ODonnell2014]: a `±1`-valued Boolean function cannot have two distinct
Fourier coefficients both of absolute value strictly greater than `1 / 2`. -/
theorem eq_of_one_half_lt_abs_fourierCoeff_signVal (f : (ι → Bool) → Bool) {S T : Finset ι}
    (hS : 1 / 2 < |fourierCoeff (fun x => signVal (f x)) S|)
    (hT : 1 / 2 < |fourierCoeff (fun x => signVal (f x)) T|) : S = T := by
  by_contra hne
  let b : Bool := decide (fourierCoeff (fun x => signVal (f x)) T < 0)
  let g : (ι → Bool) → Bool := fun x => b ^^ f x
  have hcoeff (U : Finset ι) :
      fourierCoeff (fun x => signVal (g x)) U =
        signVal b * fourierCoeff (fun x => signVal (f x)) U := by
    have hg : (fun x => signVal (g x)) = fun x => signVal b * signVal (f x) :=
      funext fun x => signVal_xor b (f x)
    rw [hg, fourierCoeff_const_mul]
  have hposT : 1 / 2 < fourierCoeff (fun x => signVal (g x)) T := by
    rw [hcoeff T]
    by_cases hneg : fourierCoeff (fun x => signVal (f x)) T < 0
    · simp only [b, decide_eq_true_eq.mpr hneg, signVal_true, neg_one_mul]
      rwa [abs_of_neg hneg] at hT
    · simp only [b, decide_eq_false hneg, signVal_false, one_mul]
      rwa [abs_of_nonneg (not_lt.mp hneg)] at hT
  have hleS : |fourierCoeff (fun x => signVal (g x)) S| ≤
      2 * ((hammingDist g (parityOn T) : ℝ) / 2 ^ Fintype.card ι) :=
    abs_fourierCoeff_signVal_le_of_ne g hne
  have hvalT : fourierCoeff (fun x => signVal (g x)) T =
      1 - 2 * ((hammingDist g (parityOn T) : ℝ) / 2 ^ Fintype.card ι) := by
    rw [fourierCoeff_signVal]; ring
  have habsS : |fourierCoeff (fun x => signVal (g x)) S| =
      |fourierCoeff (fun x => signVal (f x)) S| := by
    rw [hcoeff S, abs_mul]
    cases b <;> simp
  linarith

/-- The `1 / 2` uniqueness bound fails for general real functions with `‖f‖₂ = 1` whenever the cube
has at least one coordinate [O'Donnell, Exercise 1.5][ODonnell2014]. -/
theorem exists_lpNorm_two_eq_one_two_large_fourierCoeff [Nonempty ι] :
    ∃ f : (ι → Bool) → ℝ, lpNorm 2 f = 1 ∧
      ∃ S T : Finset ι, S ≠ T ∧ 1 / 2 < |fourierCoeff f S| ∧ 1 / 2 < |fourierCoeff f T| := by
  let i₀ : ι := Classical.arbitrary ι
  have hne : (∅ : Finset ι) ≠ {i₀} := (singleton_nonempty i₀).ne_empty.symm
  let f : (ι → Bool) → ℝ := fun x => (chi ℝ ∅ x + chi ℝ {i₀} x) / Real.sqrt 2
  have hcoeff (U : Finset ι) :
      fourierCoeff f U =
        ((if ∅ = U then (1 : ℝ) else 0) + (if {i₀} = U then (1 : ℝ) else 0)) / Real.sqrt 2 := by
    have hf : f = fun x => (Real.sqrt 2)⁻¹ * (chi ℝ ∅ x + chi ℝ {i₀} x) :=
      funext fun x => by simp [f, div_eq_inv_mul]
    rw [hf, fourierCoeff_const_mul, fourierCoeff_add, fourierCoeff_chi, fourierCoeff_chi,
      div_eq_inv_mul]
  have h0 : fourierCoeff f ∅ = 1 / Real.sqrt 2 := by simp [hcoeff, hne.symm]
  have h1 : fourierCoeff f {i₀} = 1 / Real.sqrt 2 := by simp [hcoeff, hne]
  have hsq : ∑ U : Finset ι, fourierCoeff f U ^ 2 = 1 := by
    have hsum : ∑ U : Finset ι, fourierCoeff f U ^ 2 =
        ∑ U ∈ ({∅, {i₀}} : Finset (Finset ι)), fourierCoeff f U ^ 2 := by
      refine (sum_subset (subset_univ _) fun U _ hU => ?_).symm
      simp only [mem_insert, mem_singleton, not_or] at hU
      simp [hcoeff U, Ne.symm hU.1, Ne.symm hU.2]
    rw [hsum, sum_pair hne, h0, h1, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hnorm : lpNorm 2 f = 1 := by
    rw [lpNorm_two, expect_sq_eq_sum_fourierCoeff_sq, hsq, Real.sqrt_one]
  have hlt : (1 / 2 : ℝ) < 1 / Real.sqrt 2 := by
    have hsq2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
    linarith
  exact ⟨f, hnorm, ∅, {i₀}, hne, by rwa [h0, abs_of_pos (by positivity)],
    by rwa [h1, abs_of_pos (by positivity)]⟩

/-! ### Moments of Fourier coefficients of a random Boolean function (Exercise 1.7) -/

/-- **Mean of a random Boolean function's Fourier coefficient is `0`**
[O'Donnell, Exercise 1.7][ODonnell2014]. -/
theorem expect_fourierCoeff_signVal (S : Finset ι) :
    𝔼 f : (ι → Bool) → Bool, fourierCoeff (fun x => signVal (f x)) S = 0 := by
  let e : ((ι → Bool) → Bool) ≃ ((ι → Bool) → Bool) :=
    Equiv.ofBijective (fun f x => !f x)
      (Function.involutive_iff_iter_2_eq_id.mpr (by ext f x; simp)).bijective
  have hneg (f : (ι → Bool) → Bool) :
      fourierCoeff (fun x => signVal (e f x)) S = -fourierCoeff (fun x => signVal (f x)) S := by
    have h : (fun x => signVal (e f x)) = fun x => (-1 : ℝ) * signVal (f x) :=
      funext fun x => by simp [e, signVal_not]
    rw [h, fourierCoeff_const_mul]
    ring
  have heq := Fintype.expect_equiv e
    (fun f => fourierCoeff (fun x => signVal (e f x)) S)
    (fun f => fourierCoeff (fun x => signVal (f x)) S)
    fun _ => rfl
  simp only [hneg, expect_neg_distrib] at heq
  linarith

/-- **Second moment of a random Boolean function's Fourier coefficient is `2⁻ⁿ`**
[O'Donnell, Exercise 1.7][ODonnell2014], proved via Parseval and character-shift symmetry. -/
theorem expect_fourierCoeff_signVal_sq (S : Finset ι) :
    𝔼 f : (ι → Bool) → Bool, fourierCoeff (fun x => signVal (f x)) S ^ 2 =
      (2 : ℝ)⁻¹ ^ Fintype.card ι := by
  have hshift (T : Finset ι) :
      𝔼 f : (ι → Bool) → Bool, fourierCoeff (fun x => signVal (f x)) T ^ 2 =
        𝔼 f : (ι → Bool) → Bool, fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
    let e : ((ι → Bool) → Bool) ≃ ((ι → Bool) → Bool) :=
      Equiv.ofBijective (fun f x => parityOn (T ∆ S) x ^^ f x)
        (Function.involutive_iff_iter_2_eq_id.mpr (by ext f x; simp)).bijective
    have hcoeff (f : (ι → Bool) → Bool) :
        fourierCoeff (fun x => signVal (e f x)) T = fourierCoeff (fun x => signVal (f x)) S := by
      have h : (fun x => signVal (e f x)) = fun x => chi ℝ (T ∆ S) x * signVal (f x) :=
        funext fun x => by rw [chi_eq_signVal_parityOn, ← signVal_xor]; rfl
      rw [h, fourierCoeff_chi_mul, symmDiff_comm T S, symmDiff_symmDiff_cancel_right]
    exact (Fintype.expect_equiv e
      (fun f => fourierCoeff (fun x => signVal (f x)) S ^ 2)
      (fun f => fourierCoeff (fun x => signVal (f x)) T ^ 2)
      fun f => by rw [hcoeff f]).symm
  have hsum : ∑ T : Finset ι,
      𝔼 f : (ι → Bool) → Bool, fourierCoeff (fun x => signVal (f x)) T ^ 2 = 1 := by
    rw [← expect_sum_comm]
    simp only [sum_fourierCoeff_sq_signVal, Fintype.expect_const]
  have hconst : ∑ T : Finset ι,
      𝔼 f : (ι → Bool) → Bool, fourierCoeff (fun x => signVal (f x)) T ^ 2 =
        (2 : ℝ) ^ Fintype.card ι *
          𝔼 f : (ι → Bool) → Bool, fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
    simp only [hshift, sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [hconst] at hsum
  rw [inv_pow]
  exact eq_inv_of_mul_eq_one_right hsum

/-- **Variance of a random Boolean function's Fourier coefficient is `2⁻ⁿ`**
[O'Donnell, Exercise 1.7][ODonnell2014]. -/
theorem variance_fourierCoeff_signVal (S : Finset ι) :
    𝔼 f : (ι → Bool) → Bool,
      (fourierCoeff (fun x => signVal (f x)) S -
        𝔼 g : (ι → Bool) → Bool, fourierCoeff (fun x => signVal (g x)) S) ^ 2 =
      (2 : ℝ)⁻¹ ^ Fintype.card ι := by
  simp only [expect_fourierCoeff_signVal, sub_zero, expect_fourierCoeff_signVal_sq]

/-! ### Sparsity obstruction (Exercise 1.21) and degree-2 juntas (Exercise 1.19(c)) -/

/-- The Fourier coefficient of `f ^ 2` at `U` is the sum of `f̂(A) f̂(B)` over `A ∆ B = U`. -/
private theorem fourierCoeff_sq_eq_sum_symmDiff (f : (ι → Bool) → ℝ) (U : Finset ι) :
    fourierCoeff (fun x => f x ^ 2) U =
      ∑ A : Finset ι, ∑ B : Finset ι,
        if A ∆ B = U then fourierCoeff f A * fourierCoeff f B else 0 := by
  have hexp (x : ι → Bool) :
      f x ^ 2 * chi ℝ U x =
        ∑ A : Finset ι, ∑ B : Finset ι,
          fourierCoeff f A * fourierCoeff f B * (chi ℝ (A ∆ B) x * chi ℝ U x) := by
    rw [sq, ← sum_fourierCoeff_mul_chi f x, sum_mul, sum_mul]
    refine sum_congr rfl fun A _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun B _ => ?_
    rw [← chi_mul_chi A B x]
    ring
  rw [fourierCoeff]
  simp only [hexp, expect_sum_comm, ← mul_expect, expect_chi_mul_chi, mul_ite, mul_one, mul_zero]

/-- If a `±1`-valued Boolean function has two distinct nonzero Fourier coefficients at `S` and `T`,
there exist two further distinct nonzero Fourier coefficients at `A` and `B` with `A ∆ B = S ∆ T`.
This single cancellation lemma yields both Exercise 1.21 (no 2- or 3-sparse Boolean functions) and
the sharp `4`-coordinate bound for degree-`2` Boolean functions in Exercise 1.19(c). -/
private theorem exists_four_symmDiff_eq_of_fourierCoeff_signVal_ne_zero (f : (ι → Bool) → Bool)
    {S T : Finset ι} (hST : S ≠ T)
    (hS : fourierCoeff (fun x => signVal (f x)) S ≠ 0)
    (hT : fourierCoeff (fun x => signVal (f x)) T ≠ 0) :
    ∃ A B : Finset ι,
      fourierCoeff (fun x => signVal (f x)) A ≠ 0 ∧
      fourierCoeff (fun x => signVal (f x)) B ≠ 0 ∧
      A ≠ S ∧ A ≠ T ∧ B ≠ S ∧ B ≠ T ∧ A ≠ B ∧ A ∆ B = S ∆ T := by
  have hU : S ∆ T ≠ ∅ := by rw [← bot_eq_empty]; exact mt symmDiff_eq_bot.mp hST
  have hsq : (fun x => signVal (f x) ^ 2) = fun _ => (1 : ℝ) :=
    funext fun x => by cases f x <;> norm_num [signVal]
  have hzero : ∑ A : Finset ι, ∑ B : Finset ι,
      (if A ∆ B = S ∆ T then
        fourierCoeff (fun x => signVal (f x)) A * fourierCoeff (fun x => signVal (f x)) B
      else 0) = 0 := by
    rw [← fourierCoeff_sq_eq_sum_symmDiff, hsq, fourierCoeff_const, ite_eq_right_iff]
    exact fun h => absurd h hU
  by_contra hnone
  push Not at hnone
  have hpair (A B : Finset ι) :
      (if A ∆ B = S ∆ T then
        fourierCoeff (fun x => signVal (f x)) A * fourierCoeff (fun x => signVal (f x)) B
      else 0) =
      if (A = S ∧ B = T) ∨ (A = T ∧ B = S) then
        fourierCoeff (fun x => signVal (f x)) S * fourierCoeff (fun x => signVal (f x)) T
      else 0 := by
    by_cases h1 : (A = S ∧ B = T) ∨ (A = T ∧ B = S)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp [symmDiff_comm, mul_comm]
    · simp only [h1, ↓reduceIte]
      split_ifs with heq
      · by_contra hmul
        have hA : fourierCoeff (fun x => signVal (f x)) A ≠ 0 := left_ne_zero_of_mul hmul
        have hB : fourierCoeff (fun x => signVal (f x)) B ≠ 0 := right_ne_zero_of_mul hmul
        have hAS : A ≠ S := fun h => h1 (Or.inl ⟨h, by simpa [h] using heq⟩)
        have hAT : A ≠ T := fun h => h1 (Or.inr ⟨h, by
          have : T ∆ B = T ∆ S := by simpa [h, symmDiff_comm] using heq
          exact symmDiff_right_inj.mp this⟩)
        have hBS : B ≠ S := fun h => h1 (Or.inr ⟨by
          have : S ∆ A = S ∆ T := by simpa [h, symmDiff_comm] using heq
          exact symmDiff_right_inj.mp this, h⟩)
        have hBT : B ≠ T := fun h => h1 (Or.inl ⟨by
          have : T ∆ A = T ∆ S := by simpa [h, symmDiff_comm] using heq
          exact symmDiff_right_inj.mp this, h⟩)
        have hAB : A ≠ B := fun h => hU (by rw [← heq, h, symmDiff_self, bot_eq_empty])
        exact hnone A B hA hB hAS hAT hBS hBT hAB heq
      · rfl
  simp_rw [hpair] at hzero
  have heval : ∑ A : Finset ι, ∑ B : Finset ι,
      (if (A = S ∧ B = T) ∨ (A = T ∧ B = S) then
        fourierCoeff (fun x => signVal (f x)) S * fourierCoeff (fun x => signVal (f x)) T
      else 0) =
      2 * (fourierCoeff (fun x => signVal (f x)) S * fourierCoeff (fun x => signVal (f x)) T) := by
    rw [← Fintype.sum_prod_type']
    have hp : ((S, T) : Finset ι × Finset ι) ≠ (T, S) := fun h => hST (congrArg Prod.fst h)
    have hiff (p : Finset ι × Finset ι) :
        ((p.1 = S ∧ p.2 = T) ∨ (p.1 = T ∧ p.2 = S)) ↔ p ∈ ({(S, T), (T, S)} : Finset _) := by
      simp [Prod.ext_iff]
    simp_rw [hiff]
    rw [sum_ite_mem, univ_inter, sum_pair hp]
    ring
  rw [heval] at hzero
  exact mul_ne_zero hS hT (by linarith)

/-- **Sparsity jump for Boolean functions**: any `±1`-valued Boolean function with at least two
nonzero Fourier coefficients has at least four [O'Donnell, Exercise 1.21][ODonnell2014]. -/
theorem four_le_card_fourierSupport_signVal (f : (ι → Bool) → Bool)
    (h2 : 2 ≤ #{S : Finset ι | fourierCoeff (fun x => signVal (f x)) S ≠ 0}) :
    4 ≤ #{S : Finset ι | fourierCoeff (fun x => signVal (f x)) S ≠ 0} := by
  set supp := univ.filter fun S : Finset ι => fourierCoeff (fun x => signVal (f x)) S ≠ 0
  obtain ⟨S, hS, T, hT, hST⟩ := one_lt_card.mp (by omega : 1 < #supp)
  obtain ⟨A, B, hA, hB, hAS, hAT, hBS, hBT, hAB, _⟩ :=
    exists_four_symmDiff_eq_of_fourierCoeff_signVal_ne_zero f hST
      (mem_filter.mp hS).2 (mem_filter.mp hT).2
  have hsub : ({S, T, A, B} : Finset (Finset ι)) ⊆ supp := by
    intro X hX
    simp only [mem_insert, mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact hS
    · exact hT
    · exact mem_filter.mpr ⟨mem_univ _, hA⟩
    · exact mem_filter.mpr ⟨mem_univ _, hB⟩
  have hcard : #({S, T, A, B} : Finset (Finset ι)) = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hAB]
    · simp [hAT.symm, hBT.symm]
    · simp [hST, hAS.symm, hBS.symm]
  exact hcard ▸ card_le_card hsub

/-- **No Boolean function has `2` or `3` nonzero Fourier coefficients**
[O'Donnell, Exercise 1.21][ODonnell2014]. -/
theorem card_fourierSupport_signVal_ne_two_and_three (f : (ι → Bool) → Bool) :
    #{S : Finset ι | fourierCoeff (fun x => signVal (f x)) S ≠ 0} ≠ 2 ∧
    #{S : Finset ι | fourierCoeff (fun x => signVal (f x)) S ≠ 0} ≠ 3 :=
  ⟨fun h => by have := four_le_card_fourierSupport_signVal f (by omega); omega,
   fun h => by have := four_le_card_fourierSupport_signVal f (by omega); omega⟩

omit [Fintype ι] in
/-- Four sets of cardinality at most `2` satisfying `A ∆ B = S ∆ T` cover at most `4` elements in
their union, because every covered element lies in at least two of the four sets. -/
private theorem card_union_four_le_of_symmDiff_eq {S T A B : Finset ι}
    (hS : #S ≤ 2) (hT : #T ≤ 2) (hA : #A ≤ 2) (hB : #B ≤ 2) (hsymm : A ∆ B = S ∆ T) :
    #(S ∪ T ∪ A ∪ B) ≤ 4 := by
  set U := S ∪ T ∪ A ∪ B
  have htwice (i : ι) (hi : i ∈ U) :
      2 ≤ (if i ∈ S then (1 : ℕ) else 0) + (if i ∈ T then 1 else 0) +
        (if i ∈ A then 1 else 0) + (if i ∈ B then 1 else 0) := by
    have hmem : (i ∈ A ↔ i ∈ B) ↔ (i ∈ S ↔ i ∈ T) := by
      have h := congrArg (fun X => i ∈ X) hsymm
      simp only [mem_symmDiff] at h
      tauto
    simp only [U, mem_union] at hi
    by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;>
      by_cases h3 : i ∈ A <;> by_cases h4 : i ∈ B <;> simp_all
  have hsum_le : ∑ i ∈ U, ((if i ∈ S then (1 : ℕ) else 0) + (if i ∈ T then 1 else 0) +
      (if i ∈ A then 1 else 0) + (if i ∈ B then 1 else 0)) ≤ #S + #T + #A + #B := by
    simp only [sum_add_distrib, sum_boole, Nat.cast_id]
    have h1 : #{i ∈ U | i ∈ S} ≤ #S := card_le_card fun i hi => (mem_filter.mp hi).2
    have h2 : #{i ∈ U | i ∈ T} ≤ #T := card_le_card fun i hi => (mem_filter.mp hi).2
    have h3 : #{i ∈ U | i ∈ A} ≤ #A := card_le_card fun i hi => (mem_filter.mp hi).2
    have h4 : #{i ∈ U | i ∈ B} ≤ #B := card_le_card fun i hi => (mem_filter.mp hi).2
    omega
  have h2U : 2 * #U ≤ ∑ i ∈ U, ((if i ∈ S then (1 : ℕ) else 0) + (if i ∈ T then 1 else 0) +
      (if i ∈ A then 1 else 0) + (if i ∈ B then 1 else 0)) := by
    calc 2 * #U = ∑ _i ∈ U, 2 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum htwice
  omega

private theorem eq_of_eq_on_biUnion_fourierSupport
    (f : (ι → Bool) → Bool) {x y : ι → Bool}
    (hxy : ∀ i ∈ (univ.filter fun S : Finset ι =>
      fourierCoeff (fun z => signVal (f z)) S ≠ 0).biUnion id, x i = y i) :
    f x = f y := by
  have hsign : signVal (f x) = signVal (f y) := by
    rw [← sum_fourierCoeff_mul_chi (fun z => signVal (f z)) x,
      ← sum_fourierCoeff_mul_chi (fun z => signVal (f z)) y]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : fourierCoeff (fun z => signVal (f z)) S ≠ 0
    · congr 1
      simp only [chi_eq_prod_signVal]
      refine prod_congr rfl fun i hi => ?_
      rw [hxy i (mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨mem_univ _, hS⟩, hi⟩)]
    · rw [not_not.mp hS, zero_mul, zero_mul]
  by_contra hne
  cases hfx : f x <;> cases hfy : f y <;> rw [hfx, hfy] at hsign hne
  · exact hne rfl
  · norm_num [signVal] at hsign
  · norm_num [signVal] at hsign
  · exact hne rfl

private theorem card_fourierSupport_le_four_of_mem_lowDegree_two
    (f : (ι → Bool) → Bool) (hf : (fun x => signVal (f x)) ∈ lowDegree ℝ ι 2) :
    #(univ.filter fun S : Finset ι => fourierCoeff (fun x => signVal (f x)) S ≠ 0) ≤ 4 := by
  set supp := univ.filter fun S : Finset ι => fourierCoeff (fun x => signVal (f x)) S ≠ 0
  have hge (S : Finset ι) (hS : S ∈ supp) :
      (1 / 4 : ℝ) ≤ fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
    obtain ⟨z, hz⟩ := exists_fourierCoeff_signVal_eq_intCast_div_two_pow_of_mem_lowDegree f hf S
    have hzne : z ≠ 0 := fun h => (mem_filter.mp hS).2 (by simp [hz, h])
    have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hzne
    rw [hz]
    norm_num
    nlinarith [sq_abs (z : ℝ)]
  have hsum : (#supp : ℝ) * (1 / 4) ≤ 1 := by
    calc (#supp : ℝ) * (1 / 4) = ∑ _S ∈ supp, (1 / 4 : ℝ) := by simp
      _ ≤ ∑ S ∈ supp, fourierCoeff (fun x => signVal (f x)) S ^ 2 := sum_le_sum hge
      _ ≤ ∑ S : Finset ι, fourierCoeff (fun x => signVal (f x)) S ^ 2 :=
          sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = 1 := sum_fourierCoeff_sq_signVal f
  exact_mod_cast (by linarith : (#supp : ℝ) ≤ 4)

omit [Fintype ι] [DecidableEq ι] in
/-- **Degree-`2` Boolean functions are `4`-juntas** [O'Donnell, Exercise 1.19(c)][ODonnell2014]:
every Boolean function with `W^{≤2}[f] = 1` (equivalently `signVal ∘ f ∈ lowDegree ℝ ι 2`) depends
on at most `4` input coordinates. Combined with
`exists_levelWeight_two_signVal_eq_one_four_relevant`, `4` is sharp. -/
theorem exists_card_le_four_dependsOn_of_mem_lowDegree_two [Finite ι] (f : (ι → Bool) → Bool)
    (hf : (fun x => signVal (f x)) ∈ lowDegree ℝ ι 2) :
    ∃ J : Finset ι, #J ≤ 4 ∧ ∀ x y : ι → Bool, (∀ i ∈ J, x i = y i) → f x = f y := by
  have := Fintype.ofFinite ι
  classical
  set supp := univ.filter fun S : Finset ι => fourierCoeff (fun x => signVal (f x)) S ≠ 0
  have hdeg (S : Finset ι) (hS : S ∈ supp) : #S ≤ 2 := by
    by_contra hgt
    exact (mem_filter.mp hS).2 (fourierCoeff_eq_zero_of_mem_lowDegree hf (by omega))
  refine ⟨supp.biUnion id, ?_, fun _ _ hxy => eq_of_eq_on_biUnion_fourierSupport f hxy⟩
  by_cases hle1 : #supp ≤ 1
  · calc #(supp.biUnion id) ≤ ∑ S ∈ supp, #S := card_biUnion_le
      _ ≤ ∑ _S ∈ supp, 2 := sum_le_sum fun S hS => hdeg S hS
      _ = #supp * 2 := by simp
      _ ≤ 4 := by omega
  · have hle4 : #supp ≤ 4 := card_fourierSupport_le_four_of_mem_lowDegree_two f hf
    obtain ⟨S, hS, T, hT, hST⟩ := one_lt_card.mp (by omega : 1 < #supp)
    obtain ⟨A, B, hA, hB, hAS, hAT, hBS, hBT, hAB, hsymm⟩ :=
      exists_four_symmDiff_eq_of_fourierCoeff_signVal_ne_zero f hST
        (mem_filter.mp hS).2 (mem_filter.mp hT).2
    have hAm : A ∈ supp := mem_filter.mpr ⟨mem_univ _, hA⟩
    have hBm : B ∈ supp := mem_filter.mpr ⟨mem_univ _, hB⟩
    have hfour : supp = {S, T, A, B} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro X hX
        simp only [mem_insert, mem_singleton] at hX
        rcases hX with rfl | rfl | rfl | rfl <;> assumption
      · have hc : #({S, T, A, B} : Finset (Finset ι)) = 4 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hAB]
          · simp [hAT.symm, hBT.symm]
          · simp [hST, hAS.symm, hBS.symm]
        omega
    have hunion : supp.biUnion id = S ∪ T ∪ A ∪ B := by
      ext i
      simp [hfour]
    rw [hunion]
    exact card_union_four_le_of_symmDiff_eq (hdeg S hS) (hdeg T hT) (hdeg A hAm) (hdeg B hBm) hsymm

/-- **Sharpness for degree-`2` Boolean functions** [O'Donnell, Exercise 1.19(c)][ODonnell2014]:
there exists a `4`-bit Boolean function `f` with `W²[f] = 1` (hence `W^{≤2}[f] = 1`) that depends
on all `4` input coordinates, showing that neither `W^{≤2}[f] = 1` nor `W²[f] = 1` forces `f` to
depend on at most `2` or `3` coordinates. -/
theorem exists_levelWeight_two_signVal_eq_one_four_relevant :
    ∃ f : (Fin 4 → Bool) → Bool,
      levelWeight 2 (fun x => signVal (f x)) = 1 ∧
      ∀ i : Fin 4, ∃ x : Fin 4 → Bool, f x ≠ f (Function.update x i (!x i)) := by
  let f : (Fin 4 → Bool) → Bool := fun x =>
    if x 0 = x 3 then (x 0 ^^ x 1) else (x 0 ^^ x 2)
  let S₁ : Finset (Fin 4) := {0, 1}
  let S₂ : Finset (Fin 4) := {1, 3}
  let S₃ : Finset (Fin 4) := {0, 2}
  let S₄ : Finset (Fin 4) := {2, 3}
  have hf_exp (x : Fin 4 → Bool) :
      signVal (f x) =
        (1 / 2 : ℝ) * chi ℝ S₁ x + (1 / 2 : ℝ) * chi ℝ S₂ x +
        (1 / 2 : ℝ) * chi ℝ S₃ x + (-1 / 2 : ℝ) * chi ℝ S₄ x := by
    have hx : ∀ b0 b1 b2 b3 : Bool,
        x 0 = b0 → x 1 = b1 → x 2 = b2 → x 3 = b3 →
        signVal (f x) =
          (1 / 2 : ℝ) * chi ℝ S₁ x + (1 / 2 : ℝ) * chi ℝ S₂ x +
          (1 / 2 : ℝ) * chi ℝ S₃ x + (-1 / 2 : ℝ) * chi ℝ S₄ x := by
      intro b0 b1 b2 b3 h0 h1 h2 h3
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
        simp [f, S₁, S₂, S₃, S₄, chi, signVal, h0, h1, h2, h3] <;> norm_num
    exact hx (x 0) (x 1) (x 2) (x 3) rfl rfl rfl rfl
  have hcoeff (U : Finset (Fin 4)) :
      fourierCoeff (fun x => signVal (f x)) U =
        (if U = S₁ then (1 / 2 : ℝ) else 0) + (if U = S₂ then (1 / 2 : ℝ) else 0) +
        (if U = S₃ then (1 / 2 : ℝ) else 0) + (if U = S₄ then (-1 / 2 : ℝ) else 0) := by
    rw [show (fun x => signVal (f x)) =
        fun x => (1 / 2 : ℝ) * chi ℝ S₁ x + (1 / 2 : ℝ) * chi ℝ S₂ x +
          (1 / 2 : ℝ) * chi ℝ S₃ x + (-1 / 2 : ℝ) * chi ℝ S₄ x from funext hf_exp]
    simp only [fourierCoeff_add, fourierCoeff_const_mul, fourierCoeff_chi, mul_ite, mul_one,
      mul_zero, eq_comm]
  have h12 : S₁ ≠ S₂ := by decide
  have h13 : S₁ ≠ S₃ := by decide
  have h14 : S₁ ≠ S₄ := by decide
  have h23 : S₂ ≠ S₃ := by decide
  have h24 : S₂ ≠ S₄ := by decide
  have h34 : S₃ ≠ S₄ := by decide
  refine ⟨f, ?_, ?_⟩
  · rw [levelWeight]
    have hsub : ({S₁, S₂, S₃, S₄} : Finset (Finset (Fin 4))) ⊆
        univ.filter fun S : Finset (Fin 4) => #S = 2 := by decide
    rw [← sum_subset hsub]
    · rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
      simp only [hcoeff, ↓reduceIte, h12, h13, h14, h23, h24, h34,
        h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
      norm_num
    · intro U _ hU
      have h1 : U ≠ S₁ := fun h => hU (by simp [h])
      have h2 : U ≠ S₂ := fun h => hU (by simp [h])
      have h3 : U ≠ S₃ := fun h => hU (by simp [h])
      have h4 : U ≠ S₄ := fun h => hU (by simp [h])
      simp [hcoeff U, h1, h2, h3, h4]
  · intro i
    fin_cases i
    · exact ⟨fun _ => false, by decide⟩
    · exact ⟨fun _ => false, by decide⟩
    · exact ⟨fun j => decide (j = 3), by decide⟩
    · exact ⟨fun j => decide (j = 1), by decide⟩

end Cslib.BitString
