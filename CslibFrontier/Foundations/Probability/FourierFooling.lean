/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Fooling
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourier-growth fooling, XOR bias amplification, and `k`-wise hash bridges

This module builds a pure-1P Fourier-analytic fooling layer uniting
`CslibFrontier.Foundations.BooleanAnalysis.Fourier`, `CslibFrontier.Probability.SmallBias`,
`CslibFrontier.Probability.KWiseIndependent`, and `CslibFrontier.Probability.Fooling`.

## Overview

For any distribution `X : PMF (ι → Bool)` and real function `f : (ι → Bool) → ℝ` on the Boolean
cube, the fooling error decomposes over nonempty Fourier characters as
`(∑ x, (X x).toReal * f x) - 𝔼 x, f x = ∑ S ∈ univ.erase ∅, fourierCoeff f S * bias X S`
(`Cslib.Probability.sum_mul_sub_expect_eq_sum_erase_empty`). Grouping characters by cardinality
`k = #S` yields:

* **Level-`k` Fourier `ℓ₁` norm and tail:** `Cslib.Probability.levelL1Norm f k` sums
  `|fourierCoeff f S|` over `k`-element sets `S`, and `Cslib.Probability.highDegreeL1 f k` sums
  over sets of size strictly greater than `k`.
* **Level-`k` maximum bias:** `Cslib.Probability.maxLevelBias X k` is the maximum of `|bias X S|`
  over `k`-element sets `S` (and `0` when `k > Fintype.card ι`).
* **Level-weighted, small-bias, `k`-wise, and geometric Fourier-growth fooling:**
  `Cslib.Probability.fools_sum_maxLevelBias_mul_levelL1Norm` bounds the fooling error by
  `∑ k ∈ Icc 1 n, maxLevelBias X k * levelL1Norm f k`. Specializing yields:
  - sharpened small-bias fooling over nonempty sets
    (`Cslib.Probability.fools_nonempty_L1_of_isSmallBias`) [ODonnell2014];
  - `k`-wise `ε`-biased tail fooling (`Cslib.Probability.fools_of_isKWiseSmallBias`)
    [AlonGoldreichHastadPeralta1992];
  - exact `k`-wise independence tail and low-degree fooling
    (`Cslib.Probability.fools_highDegreeL1_of_isKWiseIndependent`,
    `Cslib.Probability.sum_mul_eq_expect_of_isKWiseIndependent_of_fourierCoeff_eq_zero`)
    [Braverman2010];
  - geometric Fourier-growth fooling templates (Chattopadhyay–Hatami–Reingold–Tal style, both
    exact finite-sum and closed-form geometric series, optionally boosted by `k`-wise
    independence: `Cslib.Probability.fools_of_fourierGrowth_finSum`,
    `Cslib.Probability.fools_of_isKWiseIndependent_fourierGrowth`,
    `Cslib.Probability.fools_of_fourierGrowth`).
* **Independent XOR convolution and bias amplification:** `Cslib.Probability.xorPMF` and its
  `r`-fold iteration `Cslib.Probability.xorPowPMF` multiply biases
  (`Cslib.Probability.bias_xorPMF`, `Cslib.Probability.bias_xorPowPMF`), amplify small bias
  (`Cslib.Probability.isSmallBias_xorPMF`, `Cslib.Probability.isSmallBias_xorPowPMF`), preserve
  `k`-wise small bias (`Cslib.Probability.isKWiseSmallBias_xorPMF_left`,
  `Cslib.Probability.isKWiseSmallBias_xorPMF_right`), and combine a small-bias distribution `X`
  with a `k`-wise independent distribution `Y` to fool `f` within `ε * highDegreeL1 f k`
  (`Cslib.Probability.fools_xorPMF_of_isSmallBias_isKWiseIndependent`) [NaorNaor1993],
  [Viola2009].
* **`k`-wise independent hash bridge:** `Cslib.Probability.hashPMF` packages the uniform-seed
  pushforward of `h : σ → X → Bool`, bridging `Cslib.Probability.IsKWiseIndependentHash` to
  `IsKWiseSmallBias k 0` (`Cslib.Probability.isKWiseSmallBias_hashPMF`) and giving direct Fourier
  tail and low-degree expectation bounds for seeded hash families
  (`Cslib.Probability.fools_highDegreeL1_hashPMF`,
  `Cslib.Probability.abs_expect_comp_hash_sub_expect_le_highDegreeL1`,
  `Cslib.Probability.expect_comp_hash_eq_expect_of_fourierCoeff_eq_zero`) [Vadhan2012].

## Main definitions

* `Cslib.Probability.levelL1Norm`: level-`k` Fourier `ℓ₁` weight `∑_{|S| = k} |f̂(S)|`.
* `Cslib.Probability.highDegreeL1`: degree-`> k` Fourier `ℓ₁` tail `∑_{|S| > k} |f̂(S)|`.
* `Cslib.Probability.maxLevelBias`: maximum absolute bias over `k`-element sets of coordinates.
* `Cslib.Probability.xorPMF`: coordinatewise XOR of two independent distributions on `ι → Bool`.
* `Cslib.Probability.xorPowPMF`: `r`-fold independent XOR convolution on `ι → Bool`.
* `Cslib.Probability.hashPMF`: uniform-seed output distribution of a Boolean hash family.

## Main results

* `Cslib.Probability.sum_mul_sub_expect_eq_sum_erase_empty`: fooling error as a sum over nonempty
  Fourier characters.
* `Cslib.Probability.fools_sum_maxLevelBias_mul_levelL1Norm`: master level-weighted fooling bound.
* `Cslib.Probability.fools_nonempty_L1_of_isSmallBias`: small-bias fooling via nonempty spectral
  `ℓ₁` norm.
* `Cslib.Probability.fools_of_isKWiseSmallBias`: `k`-wise small-bias fooling with high-degree tail.
* `Cslib.Probability.fools_highDegreeL1_of_isKWiseIndependent`: `k`-wise independence fools up to
  the degree-`> k` Fourier `ℓ₁` tail.
* `Cslib.Probability.fools_of_fourierGrowth_finSum`, `Cslib.Probability.fools_of_fourierGrowth`,
  `Cslib.Probability.fools_of_isKWiseIndependent_fourierGrowth`: geometric Fourier-growth fooling.
* `Cslib.Probability.bias_xorPMF`, `Cslib.Probability.bias_xorPowPMF`: multiplicativity of bias
  under independent XOR convolution.
* `Cslib.Probability.isSmallBias_xorPMF`, `Cslib.Probability.isSmallBias_xorPowPMF`: XOR bias
  amplification.
* `Cslib.Probability.fools_xorPMF_of_isSmallBias_isKWiseSmallBias`,
  `Cslib.Probability.fools_xorPMF_of_isSmallBias_isKWiseIndependent`: hybrid small-bias plus
  `k`-wise fooling amplification.
* `Cslib.Probability.isKWiseSmallBias_hashPMF`,
  `Cslib.Probability.abs_expect_comp_hash_sub_expect_le_highDegreeL1`: exact bridge from
  `IsKWiseIndependentHash` to `IsKWiseSmallBias k 0` and Fourier tail fooling.

## References

* [N. Alon, O. Goldreich, J. Håstad, R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*][AlonGoldreichHastadPeralta1992]
* [M. Braverman, *Polylogarithmic independence fools `AC⁰` circuits*][Braverman2010]
* [J. Naor, M. Naor, *Small-bias probability spaces: efficient constructions and
  applications*][NaorNaor1993]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [S. P. Vadhan, *Pseudorandomness*, Section 3.5][Vadhan2012]
* [E. Viola, *The sum of `d` small-bias generators fools polynomials of degree `d`*][Viola2009]
-/

public section

namespace Cslib.Probability

open Finset Cslib.BitString
open scoped BigOperators

section LevelNorms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The fooling error of `X` on `f` expands over all nonempty subsets `S` of coordinates as
`∑_{S ≠ ∅} f̂(S) · bias X S`. -/
theorem sum_mul_sub_expect_eq_sum_erase_empty (X : PMF (ι → Bool)) (f : (ι → Bool) → ℝ) :
    (∑ x, (X x).toReal * f x) - 𝔼 x, f x =
      ∑ S ∈ (univ : Finset (Finset ι)).erase ∅, fourierCoeff f S * bias X S := by
  rw [sum_mul_eq_sum_fourierCoeff_mul_bias, ← add_sum_erase _ _ (mem_univ ∅), bias_empty,
    mul_one, fourierCoeff_empty, add_sub_cancel_left]

/-- The level-`k` Fourier `ℓ₁` norm of `f : (ι → Bool) → ℝ`: the sum of `|fourierCoeff f S|` over
all `k`-element subsets `S` of coordinates. -/
noncomputable def levelL1Norm (f : (ι → Bool) → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ (univ : Finset ι).powersetCard k, |fourierCoeff f S|

/-- Defining equation of `levelL1Norm`. -/
theorem levelL1Norm_eq (f : (ι → Bool) → ℝ) (k : ℕ) :
    levelL1Norm f k = ∑ S ∈ (univ : Finset ι).powersetCard k, |fourierCoeff f S| := by
  rfl

/-- `levelL1Norm f k` equals the filtered sum over subsets of cardinality `k`. -/
theorem levelL1Norm_eq_sum_filter (f : (ι → Bool) → ℝ) (k : ℕ) :
    levelL1Norm f k = ∑ S : Finset ι with #S = k, |fourierCoeff f S| := by
  rw [levelL1Norm]
  refine sum_congr ?_ fun _ _ => rfl
  ext S
  simp [mem_powersetCard]

/-- Every level-`k` Fourier `ℓ₁` norm is nonnegative. -/
theorem levelL1Norm_nonneg (f : (ι → Bool) → ℝ) (k : ℕ) : 0 ≤ levelL1Norm f k :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- The level-`0` Fourier `ℓ₁` norm is `|𝔼 x, f x|`. -/
@[simp] theorem levelL1Norm_zero (f : (ι → Bool) → ℝ) : levelL1Norm f 0 = |𝔼 x, f x| := by
  simp [levelL1Norm, powersetCard_zero]

/-- Above the ambient dimension `Fintype.card ι`, every level-`k` Fourier `ℓ₁` norm vanishes. -/
theorem levelL1Norm_eq_zero_of_card_lt (f : (ι → Bool) → ℝ) {k : ℕ} (hk : Fintype.card ι < k) :
    levelL1Norm f k = 0 := by
  rw [levelL1Norm, powersetCard_eq_empty.2 (by simpa using hk), sum_empty]

/-- If every Fourier coefficient of `f` at level `k` vanishes, then `levelL1Norm f k = 0`. -/
theorem levelL1Norm_eq_zero_of_fourierCoeff_eq_zero {f : (ι → Bool) → ℝ} {k : ℕ}
    (hf : ∀ S : Finset ι, #S = k → fourierCoeff f S = 0) : levelL1Norm f k = 0 :=
  sum_eq_zero fun S hS => by rw [hf S (mem_powersetCard.1 hS).2, abs_zero]

/-- Summing `levelL1Norm f k` over `1 ≤ k ≤ n` recovers the nonempty Fourier `ℓ₁` norm. -/
theorem sum_levelL1Norm_Icc (f : (ι → Bool) → ℝ) :
    ∑ k ∈ Icc 1 (Fintype.card ι), levelL1Norm f k =
      ∑ S ∈ (univ : Finset (Finset ι)).erase ∅, |fourierCoeff f S| := by
  simp only [levelL1Norm_eq_sum_filter]
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (Finset ι)).erase ∅)
    (t := Icc 1 (Fintype.card ι)) (g := card) fun S hS =>
      mem_Icc.2 ⟨card_pos.2 (ne_empty_iff_nonempty.1 (ne_of_mem_erase hS)), card_le_univ S⟩]
  refine sum_congr rfl fun k hk => sum_congr ?_ fun _ _ => rfl
  ext S
  have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
  simp only [mem_filter, mem_univ, true_and, mem_erase]
  refine ⟨fun h => ⟨⟨fun h0 => by simp [h0] at h; omega, trivial⟩, h⟩, fun h => h.2⟩

/-- The degree-`> k` Fourier `ℓ₁` tail of `f : (ι → Bool) → ℝ`: the sum of `levelL1Norm f j` over
levels `k < j ≤ Fintype.card ι`. -/
noncomputable def highDegreeL1 (f : (ι → Bool) → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Ioc k (Fintype.card ι), levelL1Norm f j

/-- Defining equation of `highDegreeL1`. -/
theorem highDegreeL1_eq (f : (ι → Bool) → ℝ) (k : ℕ) :
    highDegreeL1 f k = ∑ j ∈ Ioc k (Fintype.card ι), levelL1Norm f j := by
  rfl

/-- `highDegreeL1 f k` equals the sum of `|fourierCoeff f S|` over subsets `S` with `#S > k`. -/
theorem highDegreeL1_eq_sum_filter (f : (ι → Bool) → ℝ) (k : ℕ) :
    highDegreeL1 f k = ∑ S : Finset ι with k < #S, |fourierCoeff f S| := by
  rw [highDegreeL1]
  simp only [levelL1Norm_eq_sum_filter]
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun S : Finset ι => k < #S)
    (t := Ioc k (Fintype.card ι)) (g := card) fun S hS =>
      mem_Ioc.2 ⟨(mem_filter.1 hS).2, card_le_univ S⟩]
  refine sum_congr rfl fun j hj => sum_congr ?_ fun _ _ => rfl
  ext S
  have hkj : k < j := (mem_Ioc.1 hj).1
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ hkj, h⟩, fun h => h.2⟩

/-- Every degree-`> k` Fourier `ℓ₁` tail is nonnegative. -/
theorem highDegreeL1_nonneg (f : (ι → Bool) → ℝ) (k : ℕ) : 0 ≤ highDegreeL1 f k :=
  sum_nonneg fun _ _ => levelL1Norm_nonneg f _

/-- The degree-`> 0` Fourier `ℓ₁` tail is the nonempty Fourier `ℓ₁` norm. -/
@[simp] theorem highDegreeL1_zero (f : (ι → Bool) → ℝ) :
    highDegreeL1 f 0 = ∑ S ∈ (univ : Finset (Finset ι)).erase ∅, |fourierCoeff f S| := by
  rw [highDegreeL1, ← sum_levelL1Norm_Icc]
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [mem_Ioc, mem_Icc]
  omega

/-- At or above the ambient dimension `Fintype.card ι`, the high-degree Fourier `ℓ₁` tail is `0`. -/
theorem highDegreeL1_eq_zero_of_card_le (f : (ι → Bool) → ℝ) {k : ℕ} (hk : Fintype.card ι ≤ k) :
    highDegreeL1 f k = 0 := by
  rw [highDegreeL1, Ioc_eq_empty (not_lt.2 hk), sum_empty]

/-- If all Fourier coefficients above degree `k` vanish, then `highDegreeL1 f k = 0`. -/
theorem highDegreeL1_eq_zero_of_fourierCoeff_eq_zero {f : (ι → Bool) → ℝ} {k : ℕ}
    (hf : ∀ S : Finset ι, k < #S → fourierCoeff f S = 0) : highDegreeL1 f k = 0 := by
  rw [highDegreeL1_eq_sum_filter]
  exact sum_eq_zero fun S hS => by rw [hf S (mem_filter.1 hS).2, abs_zero]

/-- Functions of total degree at most `k` have zero degree-`> k` Fourier `ℓ₁` tail. -/
theorem highDegreeL1_eq_zero_of_mem_lowDegree {f : (ι → Bool) → ℝ} {k : ℕ}
    (hf : f ∈ lowDegree ℝ ι k) : highDegreeL1 f k = 0 :=
  highDegreeL1_eq_zero_of_fourierCoeff_eq_zero fun _ hS =>
    fourierCoeff_eq_zero_of_mem_lowDegree hf hS

/-- Splitting the nonempty Fourier `ℓ₁` norm at level `k` gives levels `1..k` plus the degree-`> k`
tail. -/
theorem sum_levelL1Norm_add_highDegreeL1 (f : (ι → Bool) → ℝ) (k : ℕ) :
    (∑ j ∈ Icc 1 k, levelL1Norm f j) + highDegreeL1 f k =
      ∑ S ∈ (univ : Finset (Finset ι)).erase ∅, |fourierCoeff f S| := by
  rw [← sum_levelL1Norm_Icc, highDegreeL1]
  rcases le_total k (Fintype.card ι) with hk | hk
  · have hunion : Icc 1 (Fintype.card ι) = Icc 1 k ∪ Ioc k (Fintype.card ι) := by
      ext j
      simp only [mem_Icc, mem_union, mem_Ioc]
      omega
    have hdisj : Disjoint (Icc 1 k) (Ioc k (Fintype.card ι)) :=
      disjoint_left.2 fun j hj1 hj2 => by
        simp only [mem_Icc, mem_Ioc] at hj1 hj2
        omega
    rw [hunion, sum_union hdisj]
  · rw [Ioc_eq_empty (not_lt.2 hk), sum_empty, add_zero]
    exact (sum_subset (Icc_subset_Icc_right hk) fun j hj1 hj2 =>
      levelL1Norm_eq_zero_of_card_lt f (by
        simp only [mem_Icc, not_and_or, not_le] at hj1 hj2
        omega)).symm

/-- The maximum absolute bias of `X` over `k`-element sets of coordinates, defined to be `0` when
no `k`-element subset exists (`k > Fintype.card ι`). -/
noncomputable def maxLevelBias (X : PMF (ι → Bool)) (k : ℕ) : ℝ :=
  if h : ((univ : Finset ι).powersetCard k).Nonempty then
    ((univ : Finset ι).powersetCard k).sup' h (fun S => |bias X S|)
  else 0

/-- `maxLevelBias X k` is always nonnegative. -/
theorem maxLevelBias_nonneg (X : PMF (ι → Bool)) (k : ℕ) : 0 ≤ maxLevelBias X k := by
  unfold maxLevelBias
  split_ifs with h
  · obtain ⟨S, hS⟩ := h
    exact (abs_nonneg _).trans (le_sup' (fun T => |bias X T|) hS)
  · exact le_rfl

/-- `maxLevelBias X k` is at most `1`. -/
theorem maxLevelBias_le_one (X : PMF (ι → Bool)) (k : ℕ) : maxLevelBias X k ≤ 1 := by
  unfold maxLevelBias
  split_ifs with h
  · exact sup'_le h _ fun S _ => abs_bias_le_one X S
  · exact zero_le_one

/-- At level `0`, every distribution has `maxLevelBias X 0 = 1`. -/
@[simp] theorem maxLevelBias_zero (X : PMF (ι → Bool)) : maxLevelBias X 0 = 1 := by
  have hne : ((univ : Finset ι).powersetCard 0).Nonempty := ⟨∅, by simp⟩
  rw [maxLevelBias, dite_eq_left hne]
  refine le_antisymm (sup'_le hne _ fun S hS => ?_) ?_
  · rw [card_eq_zero.1 (mem_powersetCard.1 hS).2, bias_empty, abs_one]
  · have hmem : (∅ : Finset ι) ∈ (univ : Finset ι).powersetCard 0 := by simp
    simpa only [bias_empty, abs_one] using le_sup' (fun S => |bias X S|) hmem

/-- Above the ambient dimension `Fintype.card ι`, `maxLevelBias X k = 0`. -/
theorem maxLevelBias_eq_zero_of_card_lt (X : PMF (ι → Bool)) {k : ℕ}
    (hk : Fintype.card ι < k) : maxLevelBias X k = 0 := by
  have hempty : (univ : Finset ι).powersetCard k = ∅ :=
    powersetCard_eq_empty.2 (by simpa using hk)
  rw [maxLevelBias, dite_eq_right (by simp [hempty])]

/-- Every bias `|bias X S|` is bounded by `maxLevelBias X #S`. -/
theorem abs_bias_le_maxLevelBias (X : PMF (ι → Bool)) (S : Finset ι) :
    |bias X S| ≤ maxLevelBias X #S := by
  have hmem : S ∈ (univ : Finset ι).powersetCard #S := mem_powersetCard.2 ⟨subset_univ S, rfl⟩
  rw [maxLevelBias, dite_eq_left ⟨S, hmem⟩]
  exact le_sup' (fun T => |bias X T|) hmem

/-- Characterization of upper bounds on `maxLevelBias X k` for nonnegative `b`. -/
theorem maxLevelBias_le_iff {X : PMF (ι → Bool)} {k : ℕ} {b : ℝ} (hb : 0 ≤ b) :
    maxLevelBias X k ≤ b ↔ ∀ S : Finset ι, #S = k → |bias X S| ≤ b := by
  constructor
  · intro h S hS
    exact (abs_bias_le_maxLevelBias X S).trans (hS ▸ h)
  · intro h
    unfold maxLevelBias
    split_ifs with hne
    · exact sup'_le hne _ fun S hS => h S (mem_powersetCard.1 hS).2
    · exact hb

/-- The uniform distribution has `maxLevelBias` equal to `0` at every positive level. -/
theorem maxLevelBias_uniformOfFintype {k : ℕ} (hk : 1 ≤ k) :
    maxLevelBias (PMF.uniformOfFintype (ι → Bool)) k = 0 := by
  refine le_antisymm ((maxLevelBias_le_iff le_rfl).2 fun S hS => ?_) (maxLevelBias_nonneg _ _)
  have hne : S ≠ ∅ := by
    rintro rfl
    simp only [card_empty] at hS
    omega
  rw [bias_uniformOfFintype, ite_eq_right hne, abs_zero]

/-- For an `ε`-biased distribution with `0 ≤ ε`, every positive level has `maxLevelBias ≤ ε`. -/
theorem maxLevelBias_le_of_isSmallBias {ε : ℝ} (hε : 0 ≤ ε) {X : PMF (ι → Bool)}
    (hX : IsSmallBias ε X) {k : ℕ} (hk : 1 ≤ k) : maxLevelBias X k ≤ ε :=
  (maxLevelBias_le_iff hε).2 fun S hS => hX S (card_pos.1 (by omega))

/-- For a `m`-wise `ε`-biased distribution with `0 ≤ ε`, every level `1 ≤ k ≤ m` has
`maxLevelBias ≤ ε`. -/
theorem maxLevelBias_le_of_isKWiseSmallBias {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {X : PMF (ι → Bool)}
    (hX : IsKWiseSmallBias m ε X) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    maxLevelBias X k ≤ ε :=
  (maxLevelBias_le_iff hε).2 fun S hS => hX S (card_pos.1 (by omega)) (hS ▸ hkm)

/-- For an exact `m`-wise independent distribution, `maxLevelBias X k = 0` for `1 ≤ k ≤ m`. -/
theorem maxLevelBias_eq_zero_of_isKWiseIndependent {m : ℕ} {X : PMF (ι → Bool)}
    (hX : IsKWiseIndependent m X) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    maxLevelBias X k = 0 :=
  le_antisymm (maxLevelBias_le_of_isKWiseSmallBias le_rfl hX hk1 hkm) (maxLevelBias_nonneg X k)

end LevelNorms

/-! ### Master level-weighted, small-bias, `k`-wise, and Fourier-growth fooling bounds -/

section MasterFooling

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Master level-weighted fooling bound**: the fooling error of `X` on `f` is at most
`∑_{k = 1}^{|ι|} maxLevelBias X k · levelL1Norm f k`. -/
theorem fools_sum_maxLevelBias_mul_levelL1Norm (X : PMF (ι → Bool)) (f : (ι → Bool) → ℝ) :
    Fools X (∑ k ∈ Icc 1 (Fintype.card ι), maxLevelBias X k * levelL1Norm f k) f := by
  rw [Fools, sum_mul_sub_expect_eq_sum_erase_empty]
  calc |∑ S ∈ (univ : Finset (Finset ι)).erase ∅, fourierCoeff f S * bias X S|
      ≤ ∑ S ∈ (univ : Finset (Finset ι)).erase ∅, |fourierCoeff f S| * |bias X S| :=
        (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _)
    _ ≤ ∑ S ∈ (univ : Finset (Finset ι)).erase ∅, maxLevelBias X #S * |fourierCoeff f S| :=
        sum_le_sum fun S _ => by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (abs_bias_le_maxLevelBias X S) (abs_nonneg _)
    _ = ∑ k ∈ Icc 1 (Fintype.card ι),
          ∑ S ∈ ((univ : Finset (Finset ι)).erase ∅).filter (fun S => #S = k),
            maxLevelBias X #S * |fourierCoeff f S| := by
        rw [sum_fiberwise_of_maps_to (g := card) fun S hS =>
          mem_Icc.2 ⟨card_pos.2 (ne_empty_iff_nonempty.1 (ne_of_mem_erase hS)), card_le_univ S⟩]
    _ = ∑ k ∈ Icc 1 (Fintype.card ι), maxLevelBias X k * levelL1Norm f k := by
        refine sum_congr rfl fun k hk => ?_
        rw [levelL1Norm_eq_sum_filter, mul_sum]
        refine sum_congr ?_ fun S hS => by rw [(mem_filter.1 hS).2]
        have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
        ext S
        simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
        exact ⟨fun h => h.2, fun h => ⟨fun h0 => by simp [h0] at h; omega, h⟩⟩

/-- **Sharpened small-bias spectral fooling** [ODonnell2014]: an `ε`-biased distribution fools `f`
within `ε` times the nonempty Fourier `ℓ₁` norm `∑_{S ≠ ∅} |f̂(S)|` (dropping the constant term
`|f̂(∅)|` present in `IsSmallBias.fools`, and requiring no separate `0 ≤ ε` hypothesis). -/
theorem fools_nonempty_L1_of_isSmallBias {ε : ℝ} {X : PMF (ι → Bool)} (hX : IsSmallBias ε X)
    (f : (ι → Bool) → ℝ) :
    Fools X (ε * ∑ S ∈ (univ : Finset (Finset ι)).erase ∅, |fourierCoeff f S|) f := by
  rw [Fools, sum_mul_sub_expect_eq_sum_erase_empty, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S hS => ?_)
  rw [abs_mul, mul_comm ε]
  exact mul_le_mul_of_nonneg_left (hX S (ne_empty_iff_nonempty.1 (ne_of_mem_erase hS)))
    (abs_nonneg _)

/-- Helper: the sum of `|fourierCoeff f S|` over nonempty sets of size at most `k` equals
`∑ j ∈ Icc 1 k, levelL1Norm f j`. -/
private theorem sum_abs_fourierCoeff_filter_le_eq (f : (ι → Bool) → ℝ) (k : ℕ) :
    ∑ S ∈ ((univ : Finset (Finset ι)).erase ∅).filter (fun S => #S ≤ k), |fourierCoeff f S| =
      ∑ j ∈ Icc 1 k, levelL1Norm f j := by
  rw [← sum_fiberwise_of_maps_to (t := Icc 1 k) (g := card) fun S hS => by
    obtain ⟨hSe, hSk⟩ := mem_filter.1 hS
    exact mem_Icc.2 ⟨card_pos.2 (ne_empty_iff_nonempty.1 (ne_of_mem_erase hSe)), hSk⟩]
  refine sum_congr rfl fun j hj => ?_
  rw [levelL1Norm_eq_sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  have hj1 : 1 ≤ j := (mem_Icc.1 hj).1
  have hjk : j ≤ k := (mem_Icc.1 hj).2
  ext S
  simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
  exact ⟨fun h => h.2, fun h => ⟨⟨fun h0 => by simp [h0] at h; omega, h ▸ hjk⟩, h⟩⟩

/-- Helper: splitting the fooling error at degree `k` when biases on `1 ≤ #S ≤ k` are at most `a`
and biases on `#S > k` are at most `b`. -/
private theorem fools_of_low_high_bias_le {k : ℕ} {a b : ℝ} {X : PMF (ι → Bool)}
    (hlow_b : ∀ S : Finset ι, S.Nonempty → #S ≤ k → |bias X S| ≤ a)
    (hhigh_b : ∀ S : Finset ι, k < #S → |bias X S| ≤ b)
    (f : (ι → Bool) → ℝ) :
    Fools X (a * (∑ j ∈ Icc 1 k, levelL1Norm f j) + b * highDegreeL1 f k) f := by
  rw [Fools, sum_mul_sub_expect_eq_sum_erase_empty]
  have hsplit := sum_filter_add_sum_filter_not ((univ : Finset (Finset ι)).erase ∅)
    (fun S => #S ≤ k) (fun S => |fourierCoeff f S * bias X S|)
  have hlow : ∑ S ∈ ((univ : Finset (Finset ι)).erase ∅).filter (fun S => #S ≤ k),
      |fourierCoeff f S * bias X S| ≤ a * ∑ j ∈ Icc 1 k, levelL1Norm f j := by
    rw [← sum_abs_fourierCoeff_filter_le_eq, mul_sum]
    refine sum_le_sum fun S hS => ?_
    obtain ⟨hSe, hSk⟩ := mem_filter.1 hS
    rw [abs_mul, mul_comm a]
    exact mul_le_mul_of_nonneg_left
      (hlow_b S (ne_empty_iff_nonempty.1 (ne_of_mem_erase hSe)) hSk) (abs_nonneg _)
  have hhigh : ∑ S ∈ ((univ : Finset (Finset ι)).erase ∅).filter (fun S => ¬#S ≤ k),
      |fourierCoeff f S * bias X S| ≤ b * highDegreeL1 f k := by
    rw [highDegreeL1_eq_sum_filter, mul_sum]
    refine (sum_le_sum fun S hS => ?_).trans_eq (sum_congr ?_ fun _ _ => rfl)
    · rw [abs_mul, mul_comm b]
      exact mul_le_mul_of_nonneg_left (hhigh_b S (not_le.1 (mem_filter.1 hS).2)) (abs_nonneg _)
    · ext S
      simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, not_le]
      exact ⟨fun h => h.2, fun h => ⟨fun h0 => by simp [h0] at h, h⟩⟩
  exact (abs_sum_le_sum_abs _ _).trans (by linarith)

/-- **`k`-wise small-bias tail fooling** [AlonGoldreichHastadPeralta1992]: a `k`-wise `ε`-biased
distribution fools `f` within `ε · (∑_{1 ≤ j ≤ k} levelL1Norm f j) + highDegreeL1 f k`. -/
theorem fools_of_isKWiseSmallBias {k : ℕ} {ε : ℝ} {X : PMF (ι → Bool)}
    (hX : IsKWiseSmallBias k ε X) (f : (ι → Bool) → ℝ) :
    Fools X (ε * (∑ j ∈ Icc 1 k, levelL1Norm f j) + highDegreeL1 f k) f := by
  simpa only [one_mul] using fools_of_low_high_bias_le hX (fun S _ => abs_bias_le_one X S) f

/-- **Exact `k`-wise independence tail fooling**: a `k`-wise independent distribution fools every
function `f` up to its degree-`> k` Fourier `ℓ₁` tail `highDegreeL1 f k`. -/
theorem fools_highDegreeL1_of_isKWiseIndependent {k : ℕ} {X : PMF (ι → Bool)}
    (hX : IsKWiseIndependent k X) (f : (ι → Bool) → ℝ) :
    Fools X (highDegreeL1 f k) f := by
  simpa only [zero_mul, zero_add] using fools_of_isKWiseSmallBias hX f

/-- A `k`-wise independent distribution gives every function whose Fourier coefficients above
degree `k` vanish its exact uniform expectation [Braverman2010]. -/
theorem sum_mul_eq_expect_of_isKWiseIndependent_of_fourierCoeff_eq_zero {k : ℕ}
    {X : PMF (ι → Bool)} (hX : IsKWiseIndependent k X) {f : (ι → Bool) → ℝ}
    (hf : ∀ S : Finset ι, k < #S → fourierCoeff f S = 0) :
    ∑ x, (X x).toReal * f x = 𝔼 x, f x := by
  have h := fools_highDegreeL1_of_isKWiseIndependent hX f
  rw [Fools, highDegreeL1_eq_zero_of_fourierCoeff_eq_zero hf, abs_nonpos_iff, sub_eq_zero] at h
  exact h

/-- **Geometric Fourier-growth fooling (exact finite-sum form)**: if `levelL1Norm f k ≤ C · t^k`
and `maxLevelBias X k ≤ δ^k` for every `1 ≤ k ≤ |ι|`, then `X` fools `f` within
`C · ∑_{k = 1}^{|ι|} (t · δ)^k`. Requires no convergence hypothesis `t · δ < 1`. -/
theorem fools_of_fourierGrowth_finSum {X : PMF (ι → Bool)} {f : (ι → Bool) → ℝ}
    {C t δ : ℝ}
    (hf : ∀ k ∈ Icc 1 (Fintype.card ι), levelL1Norm f k ≤ C * t ^ k)
    (hX : ∀ k ∈ Icc 1 (Fintype.card ι), maxLevelBias X k ≤ δ ^ k) :
    Fools X (C * ∑ k ∈ Icc 1 (Fintype.card ι), (t * δ) ^ k) f := by
  refine (fools_sum_maxLevelBias_mul_levelL1Norm X f).mono ?_
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  have h1 := mul_le_mul (hX k hk) (hf k hk) (levelL1Norm_nonneg f k)
    ((maxLevelBias_nonneg X k).trans (hX k hk))
  exact h1.trans_eq (by rw [mul_pow]; ring)

/-- Geometric tail sum helper: for `0 ≤ r < 1`, `∑ j ∈ Ioc k n, r ^ j ≤ r ^ (k + 1) / (1 - r)`. -/
private theorem sum_pow_Ioc_le_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k n : ℕ) :
    ∑ j ∈ Ioc k n, r ^ j ≤ r ^ (k + 1) / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  rcases le_total n k with hnk | hkn
  · rw [Ioc_eq_empty (not_lt.2 hnk), sum_empty]
    exact div_nonneg (pow_nonneg hr0 _) h1r.le
  · have hbij : ∑ j ∈ Ioc k n, r ^ j = r ^ (k + 1) * ∑ m ∈ range (n - k), r ^ m := by
      rw [mul_sum]
      refine sum_nbij (fun j => j - (k + 1)) (fun j hj => ?_) ?_ ?_ (fun j hj => ?_)
      · simp only [mem_Ioc, mem_range] at hj ⊢
        omega
      · intro a ha b hb hab
        simp only [mem_coe, mem_Ioc] at ha hb
        dsimp only at hab
        omega
      · intro m hm
        simp only [mem_coe, mem_range] at hm
        exact ⟨m + (k + 1), mem_coe.2 (mem_Ioc.2 ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · simp only [mem_Ioc] at hj
        rw [← pow_add, show k + 1 + (j - (k + 1)) = j by omega]
    rw [hbij, geom_sum_eq hr1.ne, mul_div_assoc', ← neg_div_neg_eq, neg_sub]
    refine div_le_div_of_nonneg_right ?_ h1r.le
    have hpow : 0 ≤ r ^ (n - k) := pow_nonneg hr0 _
    nlinarith [pow_nonneg hr0 (k + 1)]

/-- **`k`-wise-boosted geometric Fourier-growth fooling**: if `X` is `k`-wise independent and for
every level `k < j ≤ |ι|` we have `levelL1Norm f j ≤ C · t^j` and `maxLevelBias X j ≤ δ^j`, with
`0 ≤ C`, `0 ≤ t · δ < 1`, then `X` fools `f` within `C · (t · δ)^(k + 1) / (1 - t · δ)`. -/
theorem fools_of_isKWiseIndependent_fourierGrowth {k : ℕ} {X : PMF (ι → Bool)}
    {f : (ι → Bool) → ℝ} {C t δ : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ t * δ) (hr1 : t * δ < 1)
    (hXk : IsKWiseIndependent k X)
    (hf : ∀ j ∈ Ioc k (Fintype.card ι), levelL1Norm f j ≤ C * t ^ j)
    (hX : ∀ j ∈ Ioc k (Fintype.card ι), maxLevelBias X j ≤ δ ^ j) :
    Fools X (C * (t * δ) ^ (k + 1) / (1 - t * δ)) f := by
  refine (fools_sum_maxLevelBias_mul_levelL1Norm X f).mono ?_
  have hsum : ∑ j ∈ Icc 1 (Fintype.card ι), maxLevelBias X j * levelL1Norm f j ≤
      C * ∑ j ∈ Ioc k (Fintype.card ι), (t * δ) ^ j := by
    rw [mul_sum]
    have hzero : ∑ j ∈ Icc 1 (Fintype.card ι), maxLevelBias X j * levelL1Norm f j =
        ∑ j ∈ Ioc k (Fintype.card ι), maxLevelBias X j * levelL1Norm f j := by
      refine (sum_subset (fun j hj => ?_) fun j hj1 hj2 => ?_).symm
      · simp only [mem_Ioc, mem_Icc] at hj ⊢
        omega
      · simp only [mem_Icc, mem_Ioc, not_and_or, not_lt, not_le] at hj1 hj2
        have hjk : j ≤ k := hj2.resolve_right (not_lt.2 hj1.2)
        rw [maxLevelBias_eq_zero_of_isKWiseIndependent hXk hj1.1 hjk, zero_mul]
    rw [hzero]
    refine sum_le_sum fun j hj => ?_
    have h1 := mul_le_mul (hX j hj) (hf j hj) (levelL1Norm_nonneg f j)
      ((maxLevelBias_nonneg X j).trans (hX j hj))
    exact h1.trans_eq (by rw [mul_pow]; ring)
  calc ∑ j ∈ Icc 1 (Fintype.card ι), maxLevelBias X j * levelL1Norm f j
      ≤ C * ∑ j ∈ Ioc k (Fintype.card ι), (t * δ) ^ j := hsum
    _ ≤ C * ((t * δ) ^ (k + 1) / (1 - t * δ)) :=
        mul_le_mul_of_nonneg_left (sum_pow_Ioc_le_div hr0 hr1 k (Fintype.card ι)) hC
    _ = C * (t * δ) ^ (k + 1) / (1 - t * δ) := by ring

/-- **Geometric Fourier-growth fooling** (Chattopadhyay–Hatami–Reingold–Tal template): if
`levelL1Norm f k ≤ C · t^k` and `maxLevelBias X k ≤ δ^k` for every `1 ≤ k ≤ |ι|`, with `0 ≤ C`
and `0 ≤ t · δ < 1`, then `X` fools `f` within `C · (t · δ) / (1 - t · δ)`. -/
theorem fools_of_fourierGrowth {X : PMF (ι → Bool)} {f : (ι → Bool) → ℝ}
    {C t δ : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ t * δ) (hr1 : t * δ < 1)
    (hf : ∀ k ∈ Icc 1 (Fintype.card ι), levelL1Norm f k ≤ C * t ^ k)
    (hX : ∀ k ∈ Icc 1 (Fintype.card ι), maxLevelBias X k ≤ δ ^ k) :
    Fools X (C * (t * δ) / (1 - t * δ)) f := by
  have h0 : IsKWiseIndependent 0 X := fun S hS hS0 => by
    exact absurd (card_pos.2 hS) (not_lt.2 hS0)
  have hIoc : Ioc 0 (Fintype.card ι) = Icc 1 (Fintype.card ι) := by
    ext j
    simp only [mem_Ioc, mem_Icc]
    omega
  simpa only [zero_add, pow_one] using
    fools_of_isKWiseIndependent_fourierGrowth hC hr0 hr1 h0
      (fun j hj => hf j (hIoc ▸ hj)) (fun j hj => hX j (hIoc ▸ hj))

end MasterFooling

/-! ### Independent XOR convolution, bias amplification, and hybrid fooling -/

section XorConvolution

variable {ι : Type*}

/-- The coordinatewise XOR (`+`) of two independent distributions `X` and `Y` on `ι → Bool`. -/
noncomputable def xorPMF (X Y : PMF (ι → Bool)) : PMF (ι → Bool) :=
  X.bind fun x => Y.map (x + ·)

/-- Defining equation of `xorPMF`. -/
theorem xorPMF_eq (X Y : PMF (ι → Bool)) :
    xorPMF X Y = X.bind fun x => Y.map (x + ·) := by
  rfl

/-- Independent XOR convolution is commutative. -/
theorem xorPMF_comm (X Y : PMF (ι → Bool)) : xorPMF X Y = xorPMF Y X := by
  simp only [xorPMF, ← PMF.bind_pure_comp]
  rw [PMF.bind_comm]
  refine congrArg (Y.bind ·) (funext fun y => congrArg (X.bind ·) (funext fun x => ?_))
  simp only [Function.comp_apply, add_comm]

/-- Independent XOR convolution is associative. -/
theorem xorPMF_assoc (X Y Z : PMF (ι → Bool)) :
    xorPMF (xorPMF X Y) Z = xorPMF X (xorPMF Y Z) := by
  simp only [xorPMF, PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
    add_assoc]

/-- XORing with the point mass at `0` on the right leaves a distribution unchanged. -/
@[simp] theorem xorPMF_pure_zero (X : PMF (ι → Bool)) : xorPMF X (PMF.pure 0) = X := by
  simp [xorPMF]

/-- XORing with the point mass at `0` on the left leaves a distribution unchanged. -/
@[simp] theorem pure_zero_xorPMF (X : PMF (ι → Bool)) : xorPMF (PMF.pure 0) X = X := by
  rw [xorPMF_comm, xorPMF_pure_zero]

/-- XORing any distribution with the uniform distribution on the right yields the uniform
distribution. -/
@[simp] theorem xorPMF_uniformOfFintype_right [Fintype ι] [DecidableEq ι] (X : PMF (ι → Bool)) :
    xorPMF X (PMF.uniformOfFintype (ι → Bool)) = PMF.uniformOfFintype (ι → Bool) := by
  have hshift (x : ι → Bool) :
      (PMF.uniformOfFintype (ι → Bool)).map (x + ·) = PMF.uniformOfFintype (ι → Bool) :=
    PMF.uniformOfFintype_map_equiv (Equiv.addLeft x)
  simp only [xorPMF, hshift, PMF.bind_const]

/-- XORing the uniform distribution on the left with any distribution yields the uniform
distribution. -/
@[simp] theorem xorPMF_uniformOfFintype_left [Fintype ι] [DecidableEq ι] (X : PMF (ι → Bool)) :
    xorPMF (PMF.uniformOfFintype (ι → Bool)) X = PMF.uniformOfFintype (ι → Bool) := by
  rw [xorPMF_comm, xorPMF_uniformOfFintype_right]

/-- The `r`-fold independent coordinatewise XOR convolution of a distribution `X` on `ι → Bool`,
with `xorPowPMF X 0 = PMF.pure 0`. -/
noncomputable def xorPowPMF (X : PMF (ι → Bool)) : ℕ → PMF (ι → Bool)
  | 0 => PMF.pure 0
  | r + 1 => xorPMF X (xorPowPMF X r)

/-- The `0`-fold XOR convolution is the point mass at `0`. -/
@[simp] theorem xorPowPMF_zero (X : PMF (ι → Bool)) : xorPowPMF X 0 = PMF.pure 0 := by
  rfl

/-- Successor recurrence of `xorPowPMF`. -/
theorem xorPowPMF_succ (X : PMF (ι → Bool)) (r : ℕ) :
    xorPowPMF X (r + 1) = xorPMF X (xorPowPMF X r) := by
  rfl

/-- The `1`-fold XOR convolution of `X` is `X`. -/
@[simp] theorem xorPowPMF_one (X : PMF (ι → Bool)) : xorPowPMF X 1 = X := by
  rw [xorPowPMF_succ, xorPowPMF_zero, xorPMF_pure_zero]

/-- `xorPowPMF` turns addition of exponents into independent XOR convolution. -/
theorem xorPowPMF_add (X : PMF (ι → Bool)) (r s : ℕ) :
    xorPowPMF X (r + s) = xorPMF (xorPowPMF X r) (xorPowPMF X s) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.succ_add, xorPowPMF_succ, ih, xorPowPMF_succ, xorPMF_assoc]

variable [Fintype ι] [DecidableEq ι]

/-- **Multiplicativity of parity bias**: the bias of `xorPMF X Y` at `S` is the product of the
biases of `X` and `Y` at `S`. -/
theorem bias_xorPMF (X Y : PMF (ι → Bool)) (S : Finset ι) :
    bias (xorPMF X Y) S = bias X S * bias Y S := by
  rw [bias, xorPMF, PMF.sum_bind_mul]
  simp only [PMF.sum_map_mul, chi_add]
  calc ∑ x, (X x).toReal * ∑ y, (Y y).toReal * (chi ℝ S x * chi ℝ S y)
      = ∑ x, (X x).toReal * (chi ℝ S x * ∑ y, (Y y).toReal * chi ℝ S y) :=
        sum_congr rfl fun x _ => congrArg ((X x).toReal * ·) (by
          rw [mul_sum]
          exact sum_congr rfl fun y _ => by ring)
    _ = (∑ x, (X x).toReal * chi ℝ S x) * ∑ y, (Y y).toReal * chi ℝ S y := by
        rw [sum_mul]
        exact sum_congr rfl fun x _ => by ring

/-- The bias of the `r`-fold independent XOR convolution `xorPowPMF X r` at `S` is
`(bias X S) ^ r`. -/
theorem bias_xorPowPMF (X : PMF (ι → Bool)) (r : ℕ) (S : Finset ι) :
    bias (xorPowPMF X r) S = bias X S ^ r := by
  induction r with
  | zero => simp [bias_pure]
  | succ r ih => rw [xorPowPMF_succ, bias_xorPMF, ih, pow_succ']

/-- `maxLevelBias` is submultiplicative under independent XOR convolution. -/
theorem maxLevelBias_xorPMF_le (X Y : PMF (ι → Bool)) (k : ℕ) :
    maxLevelBias (xorPMF X Y) k ≤ maxLevelBias X k * maxLevelBias Y k := by
  refine (maxLevelBias_le_iff
    (mul_nonneg (maxLevelBias_nonneg X k) (maxLevelBias_nonneg Y k))).2 fun S hS => ?_
  rw [bias_xorPMF, abs_mul]
  exact mul_le_mul (hS ▸ abs_bias_le_maxLevelBias X S) (hS ▸ abs_bias_le_maxLevelBias Y S)
    (abs_nonneg _) (maxLevelBias_nonneg X k)

/-- `maxLevelBias` decays at least as the `r`-th power under `r`-fold independent XOR. -/
theorem maxLevelBias_xorPowPMF_le (X : PMF (ι → Bool)) (r k : ℕ) :
    maxLevelBias (xorPowPMF X r) k ≤ maxLevelBias X k ^ r := by
  refine (maxLevelBias_le_iff (pow_nonneg (maxLevelBias_nonneg X k) r)).2 fun S hS => ?_
  rw [bias_xorPowPMF, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hS ▸ abs_bias_le_maxLevelBias X S) r

/-- **Bias amplification**: XORing an `ε₁`-biased distribution with an independent `ε₂`-biased
distribution yields an `(ε₁ * ε₂)`-biased distribution. -/
theorem isSmallBias_xorPMF {ε₁ ε₂ : ℝ} {X Y : PMF (ι → Bool)}
    (hX : IsSmallBias ε₁ X) (hY : IsSmallBias ε₂ Y) :
    IsSmallBias (ε₁ * ε₂) (xorPMF X Y) := fun S hS => by
  rw [bias_xorPMF, abs_mul]
  exact mul_le_mul (hX S hS) (hY S hS) (abs_nonneg _) ((abs_nonneg _).trans (hX S hS))

/-- **`r`-fold bias amplification**: the `r`-fold independent XOR convolution of an `ε`-biased
distribution is `ε ^ r`-biased (valid for all `r : ℕ`, including `r = 0`). -/
theorem isSmallBias_xorPowPMF {ε : ℝ} {X : PMF (ι → Bool)} (hX : IsSmallBias ε X) (r : ℕ) :
    IsSmallBias (ε ^ r) (xorPowPMF X r) := fun S hS => by
  rw [bias_xorPowPMF, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hX S hS) r

/-- `k`-wise small bias multiplies under independent XOR convolution. -/
theorem isKWiseSmallBias_xorPMF {k : ℕ} {ε₁ ε₂ : ℝ} {X Y : PMF (ι → Bool)}
    (hX : IsKWiseSmallBias k ε₁ X) (hY : IsKWiseSmallBias k ε₂ Y) :
    IsKWiseSmallBias k (ε₁ * ε₂) (xorPMF X Y) := fun S hS hSk => by
  rw [bias_xorPMF, abs_mul]
  exact mul_le_mul (hX S hS hSk) (hY S hS hSk) (abs_nonneg _)
    ((abs_nonneg _).trans (hX S hS hSk))

/-- XORing a `k`-wise `ε`-biased distribution on the left with any independent distribution `Y`
preserves `k`-wise `ε`-bias (in particular, preserves exact `k`-wise independence when `ε = 0`). -/
theorem isKWiseSmallBias_xorPMF_left {k : ℕ} {ε : ℝ} {X Y : PMF (ι → Bool)}
    (hX : IsKWiseSmallBias k ε X) : IsKWiseSmallBias k ε (xorPMF X Y) := fun S hS hSk => by
  rw [bias_xorPMF, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_bias_le_one Y S)).trans (hX S hS hSk)

/-- XORing any independent distribution `X` with a `k`-wise `ε`-biased distribution `Y` on the
right preserves `k`-wise `ε`-bias. -/
theorem isKWiseSmallBias_xorPMF_right {k : ℕ} {ε : ℝ} {X Y : PMF (ι → Bool)}
    (hY : IsKWiseSmallBias k ε Y) : IsKWiseSmallBias k ε (xorPMF X Y) := by
  rw [xorPMF_comm]
  exact isKWiseSmallBias_xorPMF_left hY

/-- **Hybrid small-bias plus `k`-wise small-bias fooling**: XORing an `ε₁`-biased distribution `X`
with an independent `k`-wise `ε₂`-biased distribution `Y` fools `f` within
`ε₁ · (ε₂ · ∑_{1 ≤ j ≤ k} levelL1Norm f j + highDegreeL1 f k)`. -/
theorem fools_xorPMF_of_isSmallBias_isKWiseSmallBias {k : ℕ} {ε₁ ε₂ : ℝ}
    {X Y : PMF (ι → Bool)} (hX : IsSmallBias ε₁ X) (hY : IsKWiseSmallBias k ε₂ Y)
    (f : (ι → Bool) → ℝ) :
    Fools (xorPMF X Y)
      (ε₁ * (ε₂ * (∑ j ∈ Icc 1 k, levelL1Norm f j) + highDegreeL1 f k)) f := by
  have h := fools_of_low_high_bias_le (k := k) (a := ε₁ * ε₂) (b := ε₁)
    (isKWiseSmallBias_xorPMF (hX.isKWiseSmallBias k) hY)
    (fun S hS => by
      rw [bias_xorPMF, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_bias_le_one Y S)).trans
        (hX S (card_pos.1 (Nat.zero_lt_of_lt hS)))) f
  exact h.mono (le_of_eq (by ring))

/-- **Hybrid small-bias plus `k`-wise independence fooling** ([Viola2009], [Braverman2010]):
XORing an `ε`-biased distribution `X` with an independent `k`-wise independent distribution `Y`
kills all Fourier levels `1..k` and damps every higher level by `ε`, fooling `f` within
`ε · highDegreeL1 f k`. -/
theorem fools_xorPMF_of_isSmallBias_isKWiseIndependent {k : ℕ} {ε : ℝ}
    {X Y : PMF (ι → Bool)} (hX : IsSmallBias ε X) (hY : IsKWiseIndependent k Y)
    (f : (ι → Bool) → ℝ) :
    Fools (xorPMF X Y) (ε * highDegreeL1 f k) f := by
  simpa only [zero_mul, zero_add] using
    fools_xorPMF_of_isSmallBias_isKWiseSmallBias hX hY f

end XorConvolution

/-! ### Exact bridge from `IsKWiseIndependentHash` to `IsKWiseSmallBias k 0` -/

section HashBridge

variable {σ X : Type*}

/-- The distribution on `X → Bool` induced by evaluating a hash family `h : σ → X → Bool` on a
uniformly random seed from `σ`. -/
noncomputable def hashPMF [Fintype σ] [Nonempty σ] (h : σ → X → Bool) : PMF (X → Bool) :=
  (PMF.uniformOfFintype σ).map h

/-- Defining equation of `hashPMF`. -/
theorem hashPMF_eq [Fintype σ] [Nonempty σ] (h : σ → X → Bool) :
    hashPMF h = (PMF.uniformOfFintype σ).map h := by
  rfl

/-- Expectation of `f` under `hashPMF h` is the uniform seed average `𝔼 s, f (h s)`. -/
theorem sum_hashPMF_mul [Fintype σ] [Nonempty σ] [Fintype X] [DecidableEq X] (h : σ → X → Bool)
    (f : (X → Bool) → ℝ) :
    ∑ x, (hashPMF h x).toReal * f x = 𝔼 s, f (h s) :=
  PMF.sum_uniformOfFintype_map_mul h f

/-- The bias of `hashPMF h` at `S` is the uniform seed average of `chi ℝ S (h s)`. -/
theorem bias_hashPMF [Fintype σ] [Nonempty σ] [Fintype X] [DecidableEq X]
    (h : σ → X → Bool) (S : Finset X) :
    bias (hashPMF h) S = 𝔼 s, chi ℝ S (h s) :=
  bias_uniformOfFintype_map h S

/-- **Exact bridge from `IsKWiseIndependentHash` to `IsKWiseSmallBias k 0`**: for any `k`-wise
independent Boolean hash family `h`, the induced uniform-seed distribution `hashPMF h` satisfies
`IsKWiseSmallBias k 0 (hashPMF h)` [Vadhan2012]. -/
theorem isKWiseSmallBias_hashPMF [Fintype σ] [Nonempty σ] [Fintype X] [DecidableEq X] {k : ℕ}
    {h : σ → X → Bool} (hh : IsKWiseIndependentHash k h) :
    IsKWiseSmallBias k 0 (hashPMF h) :=
  hh.isKWiseIndependent_map

/-- Every nonempty parity of size at most `k` has exact bias `0` under a `k`-wise independent
hash family. -/
theorem bias_hashPMF_eq_zero [Fintype σ] [Nonempty σ] [Fintype X] [DecidableEq X] {k : ℕ}
    {h : σ → X → Bool} (hh : IsKWiseIndependentHash k h) {S : Finset X} (hS : S.Nonempty)
    (hSk : #S ≤ k) : bias (hashPMF h) S = 0 :=
  abs_nonpos_iff.1 (isKWiseSmallBias_hashPMF hh S hS hSk)

/-- A `k`-wise independent hash family `h` induces a distribution `hashPMF h` that fools every
function `f` up to its degree-`> k` Fourier `ℓ₁` tail `highDegreeL1 f k`. -/
theorem fools_highDegreeL1_hashPMF [Fintype σ] [Nonempty σ] [Fintype X] [DecidableEq X] {k : ℕ}
    {h : σ → X → Bool} (hh : IsKWiseIndependentHash k h) (f : (X → Bool) → ℝ) :
    Fools (hashPMF h) (highDegreeL1 f k) f :=
  fools_highDegreeL1_of_isKWiseIndependent (isKWiseSmallBias_hashPMF hh) f

/-- Seed-average Fourier tail fooling for a `k`-wise independent hash family (no separate
`[Nonempty σ]` hypothesis needed, since `IsKWiseIndependentHash` guarantees a seed). -/
theorem abs_expect_comp_hash_sub_expect_le_highDegreeL1 [Fintype σ] [Fintype X] [DecidableEq X]
    {k : ℕ} {h : σ → X → Bool} (hh : IsKWiseIndependentHash k h) (f : (X → Bool) → ℝ) :
    |𝔼 s, f (h s) - 𝔼 x, f x| ≤ highDegreeL1 f k := by
  have : Nonempty σ := hh.nonempty
  have hfools := fools_highDegreeL1_hashPMF hh f
  rwa [Fools, sum_hashPMF_mul] at hfools

/-- Seed-average exact fooling of degree-`≤ k` functions by a `k`-wise independent hash family. -/
theorem expect_comp_hash_eq_expect_of_fourierCoeff_eq_zero [Fintype σ] [Fintype X] [DecidableEq X]
    {k : ℕ} {h : σ → X → Bool} (hh : IsKWiseIndependentHash k h) {f : (X → Bool) → ℝ}
    (hf : ∀ S : Finset X, k < #S → fourierCoeff f S = 0) :
    𝔼 s, f (h s) = 𝔼 x, f x := by
  have h := abs_expect_comp_hash_sub_expect_le_highDegreeL1 hh f
  rw [highDegreeL1_eq_zero_of_fourierCoeff_eq_zero hf, abs_nonpos_iff, sub_eq_zero] at h
  exact h

end HashBridge

end Cslib.Probability
