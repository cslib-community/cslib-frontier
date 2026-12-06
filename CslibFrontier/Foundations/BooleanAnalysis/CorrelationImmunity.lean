/-
Copyright (c) 2026 Vincent Liew, Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Jiahao Zhang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.ZModTwoDegree
import CslibFrontier.Foundations.BooleanAnalysis.FourierBitVal
import CslibFrontier.Foundations.BooleanAnalysis.Subcube
import CslibFrontier.Foundations.Data.BitString.AgreeExpect

/-!
# Correlation immunity and Siegenthaler's theorem

A Boolean function `f` is *`k`th-order correlation immune* if, read as signs, its Fourier
coefficients vanish on every nonempty set of at most `k` coordinates
(`Cslib.BitString.IsCorrelationImmune`); it is *`k`-resilient* if it is moreover unbiased,
`𝔼 x, signVal (f x) = 0` [O'Donnell, Definition 6.15][ODonnell2014]. Fixing at most `k`
coordinates of a correlation immune function then leaves the proportion of its true points
unchanged (`Cslib.BitString.IsCorrelationImmune.card_filter_mul_two_pow`), the direction
(1) ⇒ (2) of [O'Donnell, Corollary 6.14][ODonnell2014] for Boolean functions.

**Siegenthaler's Theorem** bounds the `𝔽₂`-degree of such functions: a `k`th-order correlation
immune function on `n` coordinates has `𝔽₂`-degree at most `n - k`
(`Cslib.BitString.IsCorrelationImmune.totalDegree_le_card_sub`), and a `k`-resilient one with
`k < n - 1` has `𝔽₂`-degree at most `n - k - 1`
(`Cslib.BitString.IsCorrelationImmune.totalDegree_le_card_sub_sub_one`)
[O'Donnell, Siegenthaler's Theorem and Proposition 6.24][ODonnell2014]. Both bounds hold for the
total degree over every commutative ring of characteristic two, of which `ZMod 2` is the instance
in the source. The proof is the counting argument of the source. The coefficient of the monomial
of `S` is the parity of the number of true points in the subcube where the coordinates outside `S`
are `false` (`Cslib.BitString.subsetMobius_bitVal_eq_zero_iff`). When `S` has more than `n - k`
elements that subcube fixes fewer than `k` coordinates, so it and its half where one more
coordinate of `S` is `false` both hold their proportional share of the true points, and the first
count is twice the second. For a resilient function the share of a subcube fixing
`m ≤ k ≤ n - 2` coordinates is `2 ^ (n - m - 1)`, which is even.

The definitions, statements and proofs here are O'Donnell's, checked against the arXiv edition of
the book. The book names the theorem after Siegenthaler [Siegenthaler1984]; that 1984 paper was
not read, so nothing here is checked against it.

## Main definitions

* `Cslib.BitString.IsCorrelationImmune`: `k`th-order correlation immunity.

## Main results

* `Cslib.BitString.IsCorrelationImmune.card_filter_mul_two_pow`: fixing at most `k` coordinates
  keeps the proportion of true points.
* `Cslib.BitString.IsCorrelationImmune.totalDegree_le_card_sub`: Siegenthaler's Theorem.
* `Cslib.BitString.IsCorrelationImmune.totalDegree_le_card_sub_sub_one`: Proposition 6.24.

## Usage

Open `Cslib.BitString`. The definition is exposed, so a client proves `IsCorrelationImmune k f`
by `fun S hS hk => …` from the vanishing of each coefficient; `fourierCoeff_signVal` turns a
coefficient into a Hamming distance to a parity, which `decide` evaluates for small fixed `ι`.
`k`-resilience is the pair of hypotheses `IsCorrelationImmune k f` and `𝔼 x, signVal (f x) = 0`
taken by `IsCorrelationImmune.totalDegree_le_card_sub_sub_one`; it has no separate name because
`Cslib.BitString.IsResilient` already names resilience against coalitions, a different notion.
The source states Siegenthaler's Theorem for `k < n`; with truncated subtraction the bound
`n - k` also holds for `k ≥ n`, where correlation immunity forces `f` to be constant. The
hypothesis `k < n - 1` of Proposition 6.24 is written `k + 1 < Fintype.card ι` and is needed: at
`k = n - 1` the parity of all coordinates is `k`-resilient and has `𝔽₂`-degree `1`.
The checked clients in
[CslibFrontierTests/BooleanAnalysisCorrelationImmunity.lean](https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/BooleanAnalysisCorrelationImmunity.lean)
attain both bounds: `(x₀ ⊕ x₁) ∧ (x₁ ⊕ x₂)`, the case `m = 1` of
[O'Donnell, Example 6.16][ODonnell2014], is first-order correlation immune, true on a quarter of
the cube and of `𝔽₂`-degree `2 = 3 - 1`, and `x₀ ⊕ x₁ ⊕ (x₂ ∧ x₃)` is `1`-resilient of
`𝔽₂`-degree `2 = 4 - 1 - 1`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [T. Siegenthaler, *Correlation-immunity of nonlinear combining functions for cryptographic
  applications*][Siegenthaler1984]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Boolean function is **`k`th-order correlation immune** if, read as signs, its Fourier
coefficients vanish on every nonempty set of at most `k` coordinates: it is `(0, k)`-regular
[O'Donnell, Definitions 6.11 and 6.15][ODonnell2014]. Not to be confused with
`Cslib.BitString.IsResilient`, resilience against coalitions. -/
@[expose] def IsCorrelationImmune (k : ℕ) (f : (ι → Bool) → Bool) : Prop :=
  ∀ S : Finset ι, S.Nonempty → #S ≤ k → fourierCoeff (fun x => signVal (f x)) S = 0

/-- The uniform average of an indicator on the cube is its number of points over `2 ^ n`. -/
private theorem expect_ite_eq_card_div (p : (ι → Bool) → Prop) [DecidablePred p] :
    𝔼 x, (if p x then (1 : ℝ) else 0) = #{x | p x} / 2 ^ Fintype.card ι := by
  simpa [Set.indicator_apply, dens, Fintype.card_fun] using
    expect_indicator_one (K := ℝ) ({x | p x} : Finset (ι → Bool))

/-- **Fixing at most `k` coordinates keeps the proportion of true points**
[O'Donnell, Corollary 6.14, (1) ⇒ (2)][ODonnell2014]: if `f` is `k`th-order correlation immune
and `#K ≤ k`, the subcube where the coordinates in `K` agree with `b` holds a `2 ^ (-#K)` share of
the true points of `f`. The proof is Plancherel's identity against the indicator of the subcube,
whose Fourier coefficients vanish outside the subsets of `K`. -/
theorem IsCorrelationImmune.card_filter_mul_two_pow {k : ℕ} {f : (ι → Bool) → Bool}
    (hf : IsCorrelationImmune k f) {K : Finset ι} (hK : #K ≤ k) (b : ι → Bool) :
    #{x | (∀ i ∈ K, x i = b i) ∧ f x = true} * 2 ^ #K = #{x | f x = true} := by
  have hcov : 𝔼 x, bitVal ℝ (f x) * (if ∀ i ∈ K, x i = b i then 1 else 0) =
      (𝔼 x, bitVal ℝ (f x)) * 2⁻¹ ^ #K := by
    rw [expect_mul_eq_sum_fourierCoeff_mul, sum_eq_single ∅, fourierCoeff_empty,
      fourierCoeff_empty, expect_ite_forall_mem_eq]
    · intro S _ hS
      by_cases hSK : S ⊆ K
      · have hS' := ne_empty_iff_nonempty.1 hS
        rw [fourierCoeff_bitVal_of_nonempty f hS', hf S hS' ((card_le_card hSK).trans hK),
          neg_zero, zero_div, zero_mul]
      · rw [fourierCoeff_ite_forall_mem_eq, ite_eq_right hSK, mul_zero]
    · exact fun h => absurd (mem_univ _) h
  have hprod (x : ι → Bool) : bitVal ℝ (f x) * (if ∀ i ∈ K, x i = b i then 1 else 0) =
      if (∀ i ∈ K, x i = b i) ∧ f x = true then 1 else 0 := by
    cases f x <;> simp
  simp only [hprod] at hcov
  simp only [bitVal, expect_ite_eq_card_div] at hcov
  rw [div_mul_eq_mul_div, div_left_inj₀ (pow_ne_zero _ two_ne_zero), inv_pow, ← div_eq_mul_inv,
    eq_div_iff (pow_ne_zero _ two_ne_zero)] at hcov
  exact_mod_cast hcov

/-- **Siegenthaler's Theorem** [O'Donnell, Siegenthaler's Theorem][ODonnell2014], named there
after [Siegenthaler1984]: a `k`th-order correlation immune Boolean function on `n` coordinates has
`𝔽₂`-degree at most `n - k`. The source assumes `k < n`; for `k ≥ n` the bound `0` also holds. -/
theorem IsCorrelationImmune.totalDegree_le_card_sub {R : Type*} [CommRing R] [CharP R 2] {k : ℕ}
    {f : (ι → Bool) → Bool} (hf : IsCorrelationImmune k f) :
    totalDegree (fun x => bitVal R (f x)) ≤ Fintype.card ι - k := by
  rw [totalDegree_le_iff_mem_lowDegree, mem_lowDegree_iff_subsetMobius_eq_zero]
  intro S hS
  have hSc : #Sᶜ < k := by rw [card_compl]; have := card_le_univ S; omega
  obtain ⟨i, hi⟩ : S.Nonempty := card_pos.1 (by omega)
  have hiS : i ∉ Sᶜ := fun h => mem_compl.1 h hi
  have h1 := hf.card_filter_mul_two_pow hSc.le fun _ => false
  have h2 := hf.card_filter_mul_two_pow (K := insert i Sᶜ)
    (by rw [card_insert_of_notMem hiS]; omega) fun _ => false
  rw [card_insert_of_notMem hiS, pow_succ', ← mul_assoc, ← h1] at h2
  rw [subsetMobius_bitVal_eq_zero_iff]
  exact ⟨_, (Nat.eq_of_mul_eq_mul_right (pow_pos two_pos _) h2).symm.trans (mul_two _)⟩

/-- **Resilient functions have lower `𝔽₂`-degree** [O'Donnell, Proposition 6.24][ODonnell2014]:
a `k`-resilient Boolean function, `k`th-order correlation immune and unbiased, on `n > k + 1`
coordinates has `𝔽₂`-degree at most `n - k - 1`. -/
theorem IsCorrelationImmune.totalDegree_le_card_sub_sub_one {R : Type*} [CommRing R] [CharP R 2]
    {k : ℕ} {f : (ι → Bool) → Bool} (hf : IsCorrelationImmune k f)
    (hbal : 𝔼 x, signVal (f x) = 0) (hk : k + 1 < Fintype.card ι) :
    totalDegree (fun x => bitVal R (f x)) ≤ Fintype.card ι - k - 1 := by
  have hw : #{x | f x = true} * 2 = 2 ^ Fintype.card ι := by
    have hb : 𝔼 x, signVal (f x) = 1 - 2 * 𝔼 x, bitVal ℝ (f x) := by
      simp_rw [signVal_eq_one_sub_two_mul_bitVal]
      rw [expect_sub_distrib, expect_const univ_nonempty, mul_expect]
    simp only [hbal, bitVal, expect_ite_eq_card_div] at hb
    have h2 : (#{x | f x = true} : ℝ) / 2 ^ Fintype.card ι * 2 = 1 := by linarith
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq (pow_ne_zero _ two_ne_zero)] at h2
    exact_mod_cast h2
  rw [totalDegree_le_iff_mem_lowDegree, mem_lowDegree_iff_subsetMobius_eq_zero]
  intro S hS
  have hSc : #Sᶜ + 2 ≤ Fintype.card ι ∧ #Sᶜ ≤ k := by
    rw [card_compl]; have := card_le_univ S; omega
  have h1 := hf.card_filter_mul_two_pow hSc.2 fun _ => false
  rw [subsetMobius_bitVal_eq_zero_iff]
  refine ⟨2 ^ (Fintype.card ι - #Sᶜ - 2),
    Nat.eq_of_mul_eq_mul_right (pow_pos two_pos (#Sᶜ + 1)) ?_⟩
  calc _ = #{x | f x = true} * 2 := by rw [pow_succ, ← mul_assoc, h1]
    _ = 2 ^ Fintype.card ι := hw
    _ = _ := by
      rw [← two_mul, ← pow_succ', ← pow_add]
      congr 1
      omega

end Cslib.BitString
