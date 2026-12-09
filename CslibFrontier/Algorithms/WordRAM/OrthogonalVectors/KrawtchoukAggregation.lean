/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.PolyTime.BitString.SmallBias
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.SmallBias
import CslibFrontier.Probability.SmallBias.AlmostIndependent
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binomial-Krawtchouk `2`-adic parity conjunction and single-matrix small-bias aggregation

Algebraic foundation for deterministic subquadratic `#OV`, `OV`, and `BatchPartialMatch` on
`WordRAM`, combining the polynomial method of Abboud–Williams–Yu with the deterministic
small-bias derandomization of [ChanWilliams2016] (Theorem 1.2), [AlonGoldreichHastadPeralta1992],
and [Vazirani1986].

## Overview

1. **Single-mask `2`-adic parity polynomial** (`krawtchoukWeight`, `evenMaskPolyEval`):
   For a mask `Z ⊆ Fin d` and Boolean vector `w : Fin d → Bool`, expanding
   `(1 + (-1) ^ y) / 2` via `(-1) ^ y = (1 - 2) ^ y` yields a multilinear polynomial of degree at
   most `ℓ` congruent to `1[Even #{r ∈ Z | w r = true}]` modulo `2 ^ ℓ`
   (`evenMaskPolyEval_modEq`, `evenMaskPolyEval_zmod`).
2. **Sharp degree-`(t + ℓ - 1)` parity conjunction** (`krawtchoukConjunctionCoeff`,
   `krawtchoukConjunction_eval`):
   Taking the product of `t` single-mask polynomials over `ZMod (2 ^ ℓ)` and discarding all
   monomials `I` with `#I ≥ t + ℓ` preserves the exact evaluation on `{0, 1} ^ d`, because any
   union `I = ⋃ h, Js h` of cardinality at least `t + ℓ` carries `2`-adic valuation at least `ℓ`
   by `Finset.card_biUnion_le` (`prod_krawtchoukWeight_eq_zero_of_le_card_biUnion`).
3. **Pre-modular small-bias seed aggregation** (`aggregatedKrawtchoukCoeff`,
   `aggregatedBlockEval`, `aggregatedBlockEval_div_eq_orthCount`):
   Summing the `ZMod (2 ^ ℓ)` coefficients over all AGHP small-bias seeds from
   `Cslib.BitString.poweringMasks` collapses all seeds into a single multilinear polynomial.
   By Vazirani's XOR lemma (`Cslib.BitString.IsSmallBias.dist_uniform_le`), non-orthogonal pairs
   accept on a small fraction of seeds (`seedAcceptCount_nonzero_le`), while orthogonal pairs
   accept on every seed (`seedAcceptCount_false`). When `2 ^ ℓ` exceeds the total pair-seed
   count, a single unsigned integer division recovers the exact count of orthogonal pairs.
4. **Direct dimension-`d` `BatchPartialMatch` shift** (`WildcardSym.Matches`,
   `WildcardSym.mismatch`, `partialMatchShiftCoeff`, `partialMatchShiftCoeff_eval`,
   `aggregatedPartialMatchEval_div_eq_matchCount`,
   `sharpPartialMatch_eq_map_aggregatedEval`):
   Reusing canonical `WildcardSym`, `MatchesWildcard`, `PartialMatchInstance`, `sharpPartialMatch`,
   and `sharpOV` from `CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch`,
   expanding coordinate mismatches `m_r(q, x)` directly over `Finset (Fin d)` avoids doubling
   dimension `d ↦ 2d` and recovers exact match counts per query with one-sided database grouping.

## References

* [T. M. Chan, R. R. Williams, *Deterministic APSP, Orthogonal Vectors, and More: Quickly
  Derandomizing Razborov–Smolensky*][ChanWilliams2016], Theorem 1.2.
* [N. Alon, O. Goldreich, J. Håstad, R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*][AlonGoldreichHastadPeralta1992].
* [U. V. Vazirani, *Randomness, adversaries and computation*][Vazirani1986].
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.OrthogonalVectors

open Finset Cslib.BitString Probability
open scoped BigOperators

/-! ### 1. Binomial-Krawtchouk `2`-adic single-mask parity polynomial -/

/-- Signed `2`-adic Binomial-Krawtchouk weight: `1` at `0`, and `(-1) ^ k * 2 ^ (k - 1)` for
`k ≥ 1`. -/
def krawtchoukWeight : ℕ → ℤ
  | 0 => 1
  | k + 1 => (-1 : ℤ) ^ (k + 1) * (2 : ℤ) ^ k

/-- Single-mask `2`-adic evenness polynomial
`E_ℓ(Z; w) = ∑_{J ⊆ Z, #J ≤ ℓ} krawtchoukWeight #J * ∏_{r ∈ J} w_r`. -/
def evenMaskPolyEval {d : ℕ} (ℓ : ℕ) (Z : Finset (Fin d)) (w : Fin d → Bool) : ℤ :=
  ∑ J ∈ Z.powerset.filter (fun J => #J ≤ ℓ),
    krawtchoukWeight #J * (∏ r ∈ J, if w r then (1 : ℤ) else 0)

private theorem prod_bool_indicator_eq {α R : Type*} [CommRing R] (J : Finset α) (w : α → Bool) :
    (∏ r ∈ J, if w r then (1 : R) else 0) = if ∀ r ∈ J, w r = true then (1 : R) else 0 := by
  split_ifs with h
  · exact prod_eq_one fun r hr => by simp only [h r hr, ↓reduceIte]
  · push Not at h
    obtain ⟨r, hr, hwr⟩ := h
    exact prod_eq_zero hr (by simp only [hwr, Bool.false_eq_true, ↓reduceIte])

/-- Grouping monomials by cardinality expresses `evenMaskPolyEval` as a truncated binomial sum in
the Hamming weight `#{r ∈ Z | w r = true}`. -/
theorem evenMaskPolyEval_eq_sum_choose {d : ℕ} (ℓ : ℕ) (Z : Finset (Fin d)) (w : Fin d → Bool) :
    evenMaskPolyEval ℓ Z w =
      ∑ k ∈ range (ℓ + 1), krawtchoukWeight k * ((#{r ∈ Z | w r = true}).choose k : ℤ) := by
  set S := Z.filter fun r => w r = true
  have h1 : evenMaskPolyEval ℓ Z w =
      ∑ J ∈ S.powerset.filter (fun J => #J ≤ ℓ), krawtchoukWeight #J := by
    unfold evenMaskPolyEval
    trans ∑ J ∈ Z.powerset.filter (fun J => #J ≤ ℓ),
        if J ⊆ S then krawtchoukWeight #J else 0
    · refine sum_congr rfl fun J hJ => ?_
      rw [prod_bool_indicator_eq]
      have hJZ : J ⊆ Z := mem_powerset.mp (mem_filter.mp hJ).1
      have hiff : (∀ r ∈ J, w r = true) ↔ J ⊆ S := by
        constructor
        · intro hw r hr
          exact mem_filter.mpr ⟨hJZ hr, hw r hr⟩
        · intro hJS r hr
          exact (mem_filter.mp (hJS hr)).2
      split_ifs with hwJ hJS hJS
      · exact mul_one _
      · exact absurd (hiff.mp hwJ) hJS
      · exact absurd (hiff.mpr hJS) hwJ
      · exact mul_zero _
    · rw [← sum_filter]
      refine sum_congr (ext fun J => ?_) fun _ _ => rfl
      simp only [mem_filter, mem_powerset]
      exact ⟨fun ⟨⟨_, hle⟩, hJS⟩ => ⟨hJS, hle⟩,
        fun ⟨hJS, hle⟩ => ⟨⟨hJS.trans (filter_subset _ Z), hle⟩, hJS⟩⟩
  rw [h1]
  have hmaps : ∀ J ∈ S.powerset.filter (fun J => #J ≤ ℓ), #J ∈ range (ℓ + 1) := fun J hJ =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hJ).2)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ ℓ := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hfib : (S.powerset.filter (fun J => #J ≤ ℓ)).filter (fun J => #J = k) =
      S.powersetCard k := by
    ext J
    simp only [mem_filter, mem_powerset, mem_powersetCard]
    exact ⟨fun ⟨⟨hJS, _⟩, hcard⟩ => ⟨hJS, hcard⟩,
      fun ⟨hJS, hcard⟩ => ⟨⟨hJS, hcard ▸ hk_le⟩, hcard⟩⟩
  rw [hfib]
  trans ∑ _J ∈ S.powersetCard k, krawtchoukWeight k
  · exact sum_congr rfl fun J hJ => by rw [(mem_powersetCard.mp hJ).2]
  · rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]

/-- Exact untruncated Binomial-Krawtchouk identity over `ℤ`:
`∑_{k=0}^y krawtchoukWeight k * C(y, k) = 1[Even y]`. -/
theorem sum_krawtchoukWeight_mul_choose (y : ℕ) :
    ∑ k ∈ range (y + 1), krawtchoukWeight k * (y.choose k : ℤ) =
      if Even y then (1 : ℤ) else 0 := by
  have hbinom : ((-1 : ℤ)) ^ y = ∑ k ∈ range (y + 1), (-2 : ℤ) ^ k * (y.choose k : ℤ) := by
    have h := add_pow (-2 : ℤ) (1 : ℤ) y
    have h1 : (-2 : ℤ) + 1 = -1 := by norm_num
    rw [h1] at h
    rw [h]
    refine sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one]
  have htwo : (2 : ℤ) * (∑ k ∈ range (y + 1), krawtchoukWeight k * (y.choose k : ℤ)) =
      1 + (-1 : ℤ) ^ y := by
    rw [hbinom, sum_range_succ', sum_range_succ']
    simp only [krawtchoukWeight, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero]
    rw [mul_add, mul_sum]
    have hsum : ∑ k ∈ range y, (2 : ℤ) * (((-1 : ℤ) ^ (k + 1) * (2 : ℤ) ^ k) *
        (y.choose (k + 1) : ℤ)) =
        ∑ k ∈ range y, (-2 : ℤ) ^ (k + 1) * (y.choose (k + 1) : ℤ) := by
      refine sum_congr rfl fun k _ => ?_
      rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by ring, mul_pow, pow_succ]
      ring
    rw [hsum]
    ring
  have heven : (1 : ℤ) + (-1 : ℤ) ^ y = 2 * (if Even y then (1 : ℤ) else 0) := by
    rcases Nat.even_or_odd y with hy | hy
    · simp only [hy, ↓reduceIte, hy.neg_one_pow]
      ring
    · have hne : ¬Even y := Nat.not_even_iff_odd.mpr hy
      simp only [hne, ↓reduceIte, hy.neg_one_pow]
      ring
  linarith

/-- Exact `2`-adic evenness congruence of degree `ℓ`:
`evenMaskPolyEval ℓ Z w ≡ 1[Even #{r ∈ Z | w r = true}] [ZMOD 2 ^ ℓ]`. -/
theorem evenMaskPolyEval_modEq {d : ℕ} (ℓ : ℕ) (Z : Finset (Fin d)) (w : Fin d → Bool) :
    evenMaskPolyEval ℓ Z w ≡
      (if Even #{r ∈ Z | w r = true} then (1 : ℤ) else 0) [ZMOD (2 : ℤ) ^ ℓ] := by
  set y := #{r ∈ Z | w r = true}
  rw [evenMaskPolyEval_eq_sum_choose, ← sum_krawtchoukWeight_mul_choose y]
  rw [Int.modEq_iff_dvd]
  rcases le_or_gt y ℓ with hyl | hly
  · have hsub : range (y + 1) ⊆ range (ℓ + 1) := range_mono (Nat.add_le_add_right hyl 1)
    have heq : ∑ k ∈ range (ℓ + 1), krawtchoukWeight k * (y.choose k : ℤ) =
        ∑ k ∈ range (y + 1), krawtchoukWeight k * (y.choose k : ℤ) := by
      symm
      refine sum_subset hsub fun k _ hk => ?_
      have hky : y < k := Nat.lt_of_not_ge (fun h => hk (mem_range.mpr (Nat.lt_succ_of_le h)))
      rw [Nat.choose_eq_zero_of_lt hky, Nat.cast_zero, mul_zero]
    rw [heq, sub_self]
    exact dvd_zero _
  · have hsub : range (ℓ + 1) ⊆ range (y + 1) :=
      range_mono (Nat.add_le_add_right hly.le 1)
    rw [← sum_sdiff_eq_sub hsub]
    refine dvd_sum fun k hk => ?_
    have hk_gt : ℓ < k := by
      have hnot := (mem_sdiff.mp hk).2
      rw [mem_range] at hnot
      omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hml : ℓ ≤ m := by omega
    simp only [krawtchoukWeight]
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
    exact pow_dvd_pow (2 : ℤ) hml

/-- Cast of `evenMaskPolyEval` into `ZMod (2 ^ ℓ)` computes the exact even-intersection
indicator. -/
theorem evenMaskPolyEval_zmod {d : ℕ} (ℓ : ℕ) (Z : Finset (Fin d)) (w : Fin d → Bool) :
    (evenMaskPolyEval ℓ Z w : ZMod (2 ^ ℓ)) =
      if Even #{r ∈ Z | w r = true} then 1 else 0 := by
  have h := (ZMod.intCast_eq_intCast_iff _ _ (2 ^ ℓ)).mpr
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using evenMaskPolyEval_modEq ℓ Z w)
  rw [h]
  split_ifs <;> simp only [Int.cast_one, Int.cast_zero]

/-! ### 2. Sharp degree-`(t + ℓ - 1)` parity-conjunction polynomial -/

/-- Multilinear coefficients of the parity-conjunction polynomial `P_{z, ℓ}` over `ZMod (2 ^ ℓ)`,
supported on subsets `I ⊆ Fin d` of size at most `t + ℓ - 1`. -/
def krawtchoukConjunctionCoeff {d t : ℕ} (ℓ : ℕ) (z : Fin t → Finset (Fin d))
    (I : Finset (Fin d)) : ZMod (2 ^ ℓ) :=
  if #I ≤ t + ℓ - 1 then
    ∑ Js ∈ (Fintype.piFinset fun h : Fin t =>
        (z h).powerset.filter (fun J => #J ≤ ℓ)).filter
        (fun Js => univ.biUnion Js = I),
      ∏ h : Fin t, (krawtchoukWeight #(Js h) : ZMod (2 ^ ℓ))
  else 0

/-- Every coefficient above degree `t + ℓ - 1` vanishes identically. -/
theorem krawtchoukConjunctionCoeff_eq_zero_of_lt {d t ℓ : ℕ} (z : Fin t → Finset (Fin d))
    {I : Finset (Fin d)} (hI : t + ℓ - 1 < #I) :
    krawtchoukConjunctionCoeff ℓ z I = 0 := by
  unfold krawtchoukConjunctionCoeff
  have hnot : ¬ #I ≤ t + ℓ - 1 := Nat.not_le.mpr hI
  simp only [hnot, ↓reduceIte]

/-- **Graded Union Truncation Lemma**: any `t`-tuple of subsets `Js : Fin t → Finset (Fin d)`
whose union has cardinality at least `t + ℓ` carries `2`-adic valuation at least `ℓ`, so its
product of Binomial-Krawtchouk weights vanishes in `ZMod (2 ^ ℓ)`. -/
theorem prod_krawtchoukWeight_eq_zero_of_le_card_biUnion {d t ℓ : ℕ}
    (Js : Fin t → Finset (Fin d)) (hcard : t + ℓ ≤ #(univ.biUnion Js)) :
    (∏ h : Fin t, (krawtchoukWeight #(Js h) : ZMod (2 ^ ℓ))) = 0 := by
  rw [← Int.cast_prod]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  set M : Finset (Fin t) := univ.filter fun h => (Js h).Nonempty
  have hbi : univ.biUnion Js = M.biUnion Js := by
    ext r
    simp only [mem_biUnion, mem_univ, true_and, M, mem_filter]
    exact ⟨fun ⟨h, hr⟩ => ⟨h, ⟨r, hr⟩, hr⟩, fun ⟨h, _, hr⟩ => ⟨h, hr⟩⟩
  have hsum_card : t + ℓ ≤ ∑ h ∈ M, #(Js h) :=
    hcard.trans (hbi ▸ card_biUnion_le)
  have hM_le : #M ≤ t := by
    calc #M ≤ #(univ : Finset (Fin t)) := card_le_card (filter_subset _ _)
      _ = t := by simp only [card_univ, Fintype.card_fin]
  have hval : ℓ ≤ ∑ h ∈ M, (#(Js h) - 1) := by
    have hM_sum : #M = ∑ _h ∈ M, 1 := by
      simp only [sum_const, smul_eq_mul, mul_one]
    have hadd : (∑ h ∈ M, (#(Js h) - 1)) + #M = ∑ h ∈ M, #(Js h) := by
      rw [hM_sum, ← sum_add_distrib]
      refine sum_congr rfl fun h hh => ?_
      have hpos : 1 ≤ #(Js h) := Finset.card_pos.mpr (mem_filter.mp hh).2
      omega
    omega
  have hprod_eq : ∏ h : Fin t, krawtchoukWeight #(Js h) =
      (∏ h ∈ M, (-1 : ℤ) ^ #(Js h)) * (2 : ℤ) ^ (∑ h ∈ M, (#(Js h) - 1)) := by
    rw [← prod_filter_mul_prod_filter_not (s := univ) (p := fun h => (Js h).Nonempty)]
    have hzero : ∏ h ∈ univ.filter (fun h => ¬(Js h).Nonempty), krawtchoukWeight #(Js h) = 1 := by
      refine prod_eq_one fun h hh => ?_
      have hemp : Js h = ∅ := not_nonempty_iff_eq_empty.mp (mem_filter.mp hh).2
      rw [hemp, card_empty]
      rfl
    rw [hzero, mul_one, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun h hh => ?_
    have hpos : 1 ≤ #(Js h) := Finset.card_pos.mpr (mem_filter.mp hh).2
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : #(Js h) ≠ 0)
    rw [hm, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rfl
  rw [hprod_eq, Nat.cast_pow, Nat.cast_ofNat]
  exact dvd_mul_of_dvd_right (pow_dvd_pow (2 : ℤ) hval) _

/-- **Sharp Degree-`(t + ℓ - 1)` Parity-Conjunction Theorem**: `P_{z, ℓ}(w)` has degree at most
`t + ℓ - 1` over `ZMod (2 ^ ℓ)` and evaluates to `1` if every mask `z h` has even intersection
with `w`, and `0` otherwise. -/
theorem krawtchoukConjunction_eval {d t ℓ : ℕ} (z : Fin t → Finset (Fin d)) (w : Fin d → Bool) :
    (∑ I ∈ (univ : Finset (Fin d)).powerset.filter (fun I => #I ≤ t + ℓ - 1),
      krawtchoukConjunctionCoeff ℓ z I *
        (∏ r ∈ I, if w r then (1 : ZMod (2 ^ ℓ)) else 0)) =
      if ∀ h : Fin t, Even #{r ∈ z h | w r = true} then 1 else 0 := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    have : Subsingleton (ZMod (2 ^ 0)) := by
      rw [pow_zero]
      infer_instance
    exact Subsingleton.elim _ _
  set Pi := Fintype.piFinset fun h : Fin t => (z h).powerset.filter (fun J => #J ≤ ℓ)
  have hprod_eval : (∏ h : Fin t, (evenMaskPolyEval ℓ (z h) w : ZMod (2 ^ ℓ))) =
      if ∀ h : Fin t, Even #{r ∈ z h | w r = true} then (1 : ZMod (2 ^ ℓ)) else 0 := by
    have hcongr : (∏ h : Fin t, (evenMaskPolyEval ℓ (z h) w : ZMod (2 ^ ℓ))) =
        ∏ h : Fin t, if Even #{r ∈ z h | w r = true} then (1 : ZMod (2 ^ ℓ)) else 0 :=
      prod_congr rfl fun h _ => evenMaskPolyEval_zmod ℓ (z h) w
    rw [hcongr]
    split_ifs with hall
    · exact prod_eq_one fun h _ => by simp only [hall h, ↓reduceIte]
    · push Not at hall
      obtain ⟨h, hh⟩ := hall
      have hne : ¬Even #{r ∈ z h | w r = true} := Nat.not_even_iff_odd.mpr hh
      exact prod_eq_zero (mem_univ h) (by simp only [hne, ↓reduceIte])
  rw [← hprod_eval]
  have hexpand : (∏ h : Fin t, (evenMaskPolyEval ℓ (z h) w : ZMod (2 ^ ℓ))) =
      ∑ Js ∈ Pi, (∏ h : Fin t, (krawtchoukWeight #(Js h) : ZMod (2 ^ ℓ))) *
        (∏ r ∈ univ.biUnion Js, if w r then (1 : ZMod (2 ^ ℓ)) else 0) := by
    have hcast : ∀ h : Fin t, (evenMaskPolyEval ℓ (z h) w : ZMod (2 ^ ℓ)) =
        ∑ J ∈ (z h).powerset.filter (fun J => #J ≤ ℓ),
          (krawtchoukWeight #J : ZMod (2 ^ ℓ)) *
            (∏ r ∈ J, if w r then (1 : ZMod (2 ^ ℓ)) else 0) := by
      intro h
      unfold evenMaskPolyEval
      rw [Int.cast_sum]
      refine sum_congr rfl fun J _ => ?_
      rw [Int.cast_mul, Int.cast_prod]
      congr 1
      refine prod_congr rfl fun r _ => ?_
      split_ifs <;> simp only [Int.cast_one, Int.cast_zero]
    simp_rw [hcast]
    rw [Finset.prod_univ_sum]
    refine sum_congr rfl fun Js _ => ?_
    rw [prod_mul_distrib]
    congr 1
    simp_rw [prod_bool_indicator_eq]
    split_ifs with hw
    · refine prod_eq_one fun h _ => ?_
      have hwh : ∀ r ∈ Js h, w r = true := fun r hr => hw r (mem_biUnion.mpr ⟨h, mem_univ h, hr⟩)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hwh)]
    · push Not at hw
      obtain ⟨r, hr, hwr⟩ := hw
      obtain ⟨h, _, hrJs⟩ := mem_biUnion.mp hr
      have hnh : ¬∀ r ∈ Js h, w r = true := fun hall => hwr (hall r hrJs)
      exact prod_eq_zero (mem_univ h) (ite_eq_right_of_eq_false _ _ (eq_false hnh))
  rw [hexpand]
  have hmaps : ∀ Js ∈ Pi, univ.biUnion Js ∈ (univ : Finset (Fin d)).powerset := fun _ _ =>
    mem_powerset.mpr (subset_univ _)
  rw [← sum_fiberwise_of_maps_to hmaps]
  have htrunc : ∑ I ∈ (univ : Finset (Fin d)).powerset,
      ∑ Js ∈ Pi.filter (fun Js => univ.biUnion Js = I),
        (∏ h : Fin t, (krawtchoukWeight #(Js h) : ZMod (2 ^ ℓ))) *
          (∏ r ∈ univ.biUnion Js, if w r then (1 : ZMod (2 ^ ℓ)) else 0) =
      ∑ I ∈ (univ : Finset (Fin d)).powerset.filter (fun I => #I ≤ t + ℓ - 1),
        ∑ Js ∈ Pi.filter (fun Js => univ.biUnion Js = I),
          (∏ h : Fin t, (krawtchoukWeight #(Js h) : ZMod (2 ^ ℓ))) *
            (∏ r ∈ univ.biUnion Js, if w r then (1 : ZMod (2 ^ ℓ)) else 0) := by
    symm
    refine sum_subset (filter_subset _ _) fun I hI hnot => ?_
    have hgt : t + ℓ ≤ #I := by
      have hnotle : ¬ #I ≤ t + ℓ - 1 := fun h => hnot (mem_filter.mpr ⟨hI, h⟩)
      omega
    refine sum_eq_zero fun Js hJs => ?_
    have hcard : t + ℓ ≤ #(univ.biUnion Js) := (mem_filter.mp hJs).2.symm ▸ hgt
    rw [prod_krawtchoukWeight_eq_zero_of_le_card_biUnion Js hcard, zero_mul]
  rw [htrunc]
  refine sum_congr rfl fun I hI => ?_
  have hIle : #I ≤ t + ℓ - 1 := (mem_filter.mp hI).2
  unfold krawtchoukConjunctionCoeff
  simp only [hIle, ↓reduceIte]
  rw [sum_mul]
  refine sum_congr rfl fun Js hJs => ?_
  rw [(mem_filter.mp hJs).2]

/-! ### 3. AGHP small-bias seed aggregation and Vazirani false-acceptance bound -/

/-- Unpack a flat bit-list seed `row` of length `t * d` into `t` coordinate masks over `Fin d`,
reading row-major block `h` at offsets `h * d + r`. -/
def seedToMasks (d t : ℕ) (row : List Bool) (h : Fin t) : Finset (Fin d) :=
  univ.filter fun r : Fin d => row.getD (h.val * d + r.val) false = true

/-- Number of AGHP small-bias seeds in `poweringMasks (t * d) k` whose `t` masks all have even
intersection with `w`. -/
def seedAcceptCount {d : ℕ} (t k : ℕ) (w : Fin d → Bool) : ℕ :=
  ((poweringMasks (t * d) k).filter fun row =>
    ∀ h : Fin t, Even #{r ∈ seedToMasks d t row h | w r = true}).length

/-- Pre-modular aggregated multilinear coefficients `Q^{agg}` over `ZMod (2 ^ ℓ)`, summed once
over all AGHP small-bias seeds in `poweringMasks (t * d) k`. -/
def aggregatedKrawtchoukCoeff (d t k ℓ : ℕ) (I : Finset (Fin d)) : ZMod (2 ^ ℓ) :=
  ((poweringMasks (t * d) k).map fun row =>
    krawtchoukConjunctionCoeff ℓ (seedToMasks d t row) I).sum

private theorem list_sum_map_ite_one_zero {α R : Type*} [Semiring R] (L : List α)
    (P : α → Prop) [DecidablePred P] :
    (L.map fun x => if P x then (1 : R) else 0).sum = ((L.filter P).length : R) := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil, Nat.cast_zero]
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    by_cases ha : P a
    · simp only [ha, decide_true, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_comm]
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]

private theorem finset_sum_list_sum {α β M : Type*} [AddCommMonoid M] (s : Finset α) (L : List β)
    (f : α → β → M) :
    (∑ a ∈ s, (L.map (f a)).sum) = (L.map fun b => ∑ a ∈ s, f a b).sum := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, sum_const_zero]
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

/-- Evaluating the single aggregated polynomial `aggregatedKrawtchoukCoeff d t k ℓ` at `w` equals
the seed acceptance count `seedAcceptCount t k w` modulo `2 ^ ℓ`. -/
theorem aggregatedKrawtchoukCoeff_eval {d t k ℓ : ℕ} (w : Fin d → Bool) :
    (∑ I ∈ (univ : Finset (Fin d)).powerset.filter (fun I => #I ≤ t + ℓ - 1),
      aggregatedKrawtchoukCoeff d t k ℓ I *
        (∏ r ∈ I, if w r then (1 : ZMod (2 ^ ℓ)) else 0)) =
      (seedAcceptCount t k w : ZMod (2 ^ ℓ)) := by
  unfold aggregatedKrawtchoukCoeff seedAcceptCount
  have hmul : ∀ I : Finset (Fin d),
      ((poweringMasks (t * d) k).map fun row =>
        krawtchoukConjunctionCoeff ℓ (seedToMasks d t row) I).sum *
          (∏ r ∈ I, if w r then (1 : ZMod (2 ^ ℓ)) else 0) =
      ((poweringMasks (t * d) k).map fun row =>
        krawtchoukConjunctionCoeff ℓ (seedToMasks d t row) I *
          (∏ r ∈ I, if w r then (1 : ZMod (2 ^ ℓ)) else 0)).sum := by
    intro I
    rw [List.sum_map_mul_right]
  simp_rw [hmul]
  rw [finset_sum_list_sum]
  have hinner : ((poweringMasks (t * d) k).map fun row =>
      ∑ I ∈ (univ : Finset (Fin d)).powerset.filter (fun I => #I ≤ t + ℓ - 1),
        krawtchoukConjunctionCoeff ℓ (seedToMasks d t row) I *
          (∏ r ∈ I, if w r then (1 : ZMod (2 ^ ℓ)) else 0)) =
      ((poweringMasks (t * d) k).map fun row =>
        if ∀ h : Fin t, Even #{r ∈ seedToMasks d t row h | w r = true} then
          (1 : ZMod (2 ^ ℓ))
        else 0) :=
    List.map_congr_left fun row _ => krawtchoukConjunction_eval (seedToMasks d t row) w
  rw [hinner, list_sum_map_ite_one_zero]

/-- The seed acceptance count is at most the total number of AGHP seeds. -/
theorem seedAcceptCount_le_length {d : ℕ} (t k : ℕ) (w : Fin d → Bool) :
    seedAcceptCount t k w ≤ (poweringMasks (t * d) k).length :=
  List.length_filter_le _ _

/-- **One-sided exactness**: the all-`false` vector is accepted by every AGHP seed. -/
theorem seedAcceptCount_false {d : ℕ} (t k : ℕ) :
    seedAcceptCount t k (fun _ : Fin d => false) = (poweringMasks (t * d) k).length := by
  unfold seedAcceptCount
  have hfilt : (poweringMasks (t * d) k).filter (fun row =>
      ∀ h : Fin t, Even #{r ∈ seedToMasks d t row h | false = true}) =
      poweringMasks (t * d) k := by
    refine List.filter_eq_self.mpr fun row _ => decide_eq_true fun h => ?_
    simp only [Bool.false_eq_true, filter_false, card_empty]
    exact ⟨0, rfl⟩
  rw [hfilt]

private theorem card_filter_fin_eq_list_filter_length {α : Type*} (L : List α) (P : α → Prop)
    [DecidablePred P] :
    #{i : Fin L.length | P L[i.val]} = (L.filter P).length := by
  induction L with
  | nil =>
    rw [List.filter_nil]
    exact card_eq_zero.mpr (ext fun i => Fin.elim0 i)
  | cons a L ih =>
    have hsplit : #{i : Fin (a :: L).length | P (a :: L)[i.val]} =
        (if P a then 1 else 0) + #{i : Fin L.length | P L[i.val]} := by
      rw [card_filter]
      change (∑ i : Fin (L.length + 1), if P (a :: L)[i.val] then 1 else 0) = _
      rw [Fin.sum_univ_succ, ← card_filter]
      rfl
    rw [hsplit, ih, List.filter_cons]
    by_cases ha : P a
    · simp only [ha, decide_true, ↓reduceIte, List.length_cons, add_comm]
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]

private theorem dotProduct_block_eq_parityOn {d t : ℕ} (hd : 0 < d) (w : Fin d → Bool)
    (h : Fin t) (x : BitString (t * d)) :
    (fun j : Fin (t * d) =>
        if j.val / d = h.val then w ⟨j.val % d, Nat.mod_lt j.val hd⟩ else false) ⬝ᵥ x =
      parityOn (univ.filter fun r : Fin d =>
        x ⟨h.val * d + r.val, by nlinarith [h.isLt, r.isLt]⟩ = true) w := by
  rw [dotProduct, parityOn_eq_sum]
  have hmul : ∀ j : Fin (t * d),
      (if j.val / d = h.val then w ⟨j.val % d, Nat.mod_lt j.val hd⟩ else false) * x j =
        if j.val / d = h.val then w ⟨j.val % d, Nat.mod_lt j.val hd⟩ * x j else 0 := by
    intro j
    split_ifs
    · rfl
    · rfl
  simp_rw [hmul, ← sum_filter]
  have hbij : ∑ j ∈ univ.filter (fun j : Fin (t * d) => j.val / d = h.val),
      w ⟨j.val % d, Nat.mod_lt j.val hd⟩ * x j =
      ∑ r : Fin d, w r * x ⟨h.val * d + r.val, by nlinarith [h.isLt, r.isLt]⟩ := by
    refine sum_bij (fun j _ => ⟨j.val % d, Nat.mod_lt j.val hd⟩)
      (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro j₁ hj₁ j₂ hj₂ hmod
      have hdiv₁ : j₁.val / d = h.val := (mem_filter.mp hj₁).2
      have hdiv₂ : j₂.val / d = h.val := (mem_filter.mp hj₂).2
      have hmod' : j₁.val % d = j₂.val % d := congrArg Fin.val hmod
      apply Fin.ext
      calc j₁.val = d * (j₁.val / d) + j₁.val % d := (Nat.div_add_mod j₁.val d).symm
        _ = d * (j₂.val / d) + j₂.val % d := by rw [hdiv₁, hdiv₂, hmod']
        _ = j₂.val := Nat.div_add_mod j₂.val d
    · intro r _
      refine ⟨⟨h.val * d + r.val, by nlinarith [h.isLt, r.isLt]⟩, ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        dsimp only
        rw [Nat.mul_comm h.val d, Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
      · apply Fin.ext
        dsimp only
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    · intro j hj
      have hdiv : j.val / d = h.val := (mem_filter.mp hj).2
      congr 2
      apply Fin.ext
      dsimp only
      rw [Nat.mul_comm h.val d, ← hdiv, Nat.div_add_mod]
  rw [hbij]
  have hfilt : ∑ r : Fin d, w r * x ⟨h.val * d + r.val, by nlinarith [h.isLt, r.isLt]⟩ =
      ∑ r : Fin d, if x ⟨h.val * d + r.val, by nlinarith [h.isLt, r.isLt]⟩ = true then w r
        else 0 := by
    refine sum_congr rfl fun r _ => ?_
    cases x ⟨h.val * d + r.val, by nlinarith [h.isLt, r.isLt]⟩ <;> cases w r <;> rfl
  rw [hfilt, ← sum_filter]

/-- **Vazirani / AGHP false-acceptance bound**: for any nonzero vector `w : Fin d → Bool`, the
number of AGHP seeds in `poweringMasks (t * d) k` accepting `w` is at most
`(2 ^ (-t) + √(2 ^ t - 1) / (2 * k)) * |poweringMasks (t * d) k|`. -/
theorem seedAcceptCount_nonzero_le {d t k : ℕ} (hk : 0 < k) {w : Fin d → Bool}
    (hw : ∃ r : Fin d, w r = true) :
    (seedAcceptCount t k w : ℝ) ≤
      (1 / (2 ^ t : ℝ) + Real.sqrt ((2 ^ t : ℝ) - 1) / (2 * (k : ℝ))) *
        ((poweringMasks (t * d) k).length : ℝ) := by
  obtain ⟨r₀, hr₀⟩ := hw
  have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => by
    have := r₀.isLt
    omega
  set S := poweringMasks (t * d) k
  set m := S.length
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  set X : PMF (BitString (t * d)) :=
    (PMF.uniformOfFintype (Fin m)).map fun i => ofList (t * d) (S.getD i.val [])
  have hX : IsSmallBias (1 / (k : ℝ)) X := isSmallBias_poweringMasks (t * d) hk
  let c : Fin t → BitString (t * d) := fun h j =>
    if j.val / d = h.val then w ⟨j.val % d, Nat.mod_lt j.val hd⟩ else false
  have hc : ∀ T : Finset (Fin t), T.Nonempty → #T ≤ t → ∑ h ∈ T, c h ≠ 0 := by
    intro T hT _ hsum
    obtain ⟨h₀, hh₀⟩ := hT
    let j₀ : Fin (t * d) := ⟨h₀.val * d + r₀.val, by nlinarith [h₀.isLt, r₀.isLt]⟩
    have hj₀_div : j₀.val / d = h₀.val := by
      dsimp only [j₀]
      rw [Nat.mul_comm h₀.val d, Nat.mul_add_div hd, Nat.div_eq_of_lt r₀.isLt, Nat.add_zero]
    have hj₀_mod : j₀.val % d = r₀.val := by
      dsimp only [j₀]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r₀.isLt]
    have heval := congrFun hsum j₀
    rw [Finset.sum_apply] at heval
    have hsingle : ∑ h ∈ T, c h j₀ = c h₀ j₀ := by
      refine sum_eq_single h₀ (fun h _ hne => ?_) (fun hnot => absurd hh₀ hnot)
      dsimp only [c]
      have hneq : j₀.val / d ≠ h.val := fun heq => hne (Fin.ext (hj₀_div.symm.trans heq).symm)
      simp only [hneq, ↓reduceIte]
      rfl
    rw [hsingle] at heval
    have htrue : c h₀ j₀ = true := by
      dsimp only [c]
      simp only [hj₀_div, ↓reduceIte]
      have hfin : (⟨j₀.val % d, Nat.mod_lt j₀.val hd⟩ : Fin d) = r₀ := Fin.ext hj₀_mod
      rw [hfin, hr₀]
    rw [htrue] at heval
    exact Bool.noConfusion heval
  set Y : PMF (Fin t → Bool) := X.map fun x h => c h ⬝ᵥ x
  have hY : IsSmallBias (1 / (k : ℝ)) Y :=
    isKWiseSmallBias_card_iff.mp
      (by simpa only [Fintype.card_fin] using hX.isKWiseSmallBias_map_dotProduct hc)
  have hdist := hY.dist_uniform_le
  simp only [Fintype.card_fin] at hdist
  have hpt := Cslib.Probability.PMF.abs_sum_mul_sub_le_dist Y
    (PMF.uniformOfFintype (Fin t → Bool)) (fun y => if y = 0 then (1 : ℝ) else 0)
    (fun y => by split_ifs <;> norm_num) (fun y => by split_ifs <;> norm_num)
  have hsum_zero : ∀ p : PMF (Fin t → Bool),
      (∑ y : Fin t → Bool, (p y).toReal * if y = 0 then (1 : ℝ) else 0) = (p 0).toReal := by
    intro p
    rw [sum_eq_single 0]
    · simp only [↓reduceIte, mul_one]
    · intro y _ hy
      simp only [hy, ↓reduceIte, mul_zero]
    · intro hnot
      exact absurd (mem_univ 0) hnot
  rw [hsum_zero Y, hsum_zero (PMF.uniformOfFintype (Fin t → Bool))] at hpt
  have hunif : ((PMF.uniformOfFintype (Fin t → Bool)) 0).toReal = 1 / (2 ^ t : ℝ) := by
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      one_div]
  have hY0_le : (Y 0).toReal ≤ 1 / (2 ^ t : ℝ) + Real.sqrt ((2 ^ t : ℝ) - 1) / (2 * (k : ℝ)) := by
    have hle := (le_abs_self _).trans (hpt.trans hdist)
    rw [hunif] at hle
    have hrhs : Real.sqrt ((2 ^ t : ℝ) - 1) * (1 / (k : ℝ)) / 2 =
        Real.sqrt ((2 ^ t : ℝ) - 1) / (2 * (k : ℝ)) := by
      ring
    linarith
  have hY0_eq : (Y 0).toReal = (seedAcceptCount t k w : ℝ) / (m : ℝ) := by
    have hYmap : Y = (PMF.uniformOfFintype (Fin m)).map
        (fun i h => c h ⬝ᵥ ofList (t * d) (S.getD i.val [])) := by
      unfold Y X
      rw [PMF.map_comp]
      rfl
    rw [hYmap, PMF.map_apply, tsum_fintype]
    have hsum_eq : (∑ i : Fin m,
        @ite ENNReal ((0 : Fin t → Bool) = fun h => c h ⬝ᵥ ofList (t * d) (S.getD i.val []))
          (Classical.propDecidable _) ((PMF.uniformOfFintype (Fin m)) i) 0) =
        ∑ i : Fin m,
          if (∀ h : Fin t, Even #{r ∈ seedToMasks d t (S.getD i.val []) h | w r = true}) then
            (m : ENNReal)⁻¹ else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [PMF.uniformOfFintype_apply, Fintype.card_fin]
      split_ifs with heq hall hall
      · rfl
      · exfalso
        refine hall fun h => ?_
        have hh := congrFun heq.symm h
        rw [dotProduct_block_eq_parityOn hd w h] at hh
        change parityOn (seedToMasks d t (S.getD i.val []) h) w = false at hh
        unfold parityOn at hh
        rw [decide_eq_false_iff_not] at hh
        exact Nat.even_iff.mpr (by omega)
      · exfalso
        refine heq (funext fun h => ?_)
        symm
        rw [dotProduct_block_eq_parityOn hd w h]
        change parityOn (seedToMasks d t (S.getD i.val []) h) w = false
        unfold parityOn
        rw [decide_eq_false_iff_not]
        have he := Nat.even_iff.mp (hall h)
        omega
      · rfl
    rw [hsum_eq]
    rw [← sum_filter, sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ← div_eq_mul_inv]
    congr 2
    trans #{i : Fin S.length | ∀ h : Fin t, Even #{r ∈ seedToMasks d t S[i.val] h | w r = true}}
    · refine congrArg card (ext fun i => ?_)
      simp only [mem_filter, mem_univ, true_and]
      have hget : S.getD i.val [] = S[i.val] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
        rfl
      rw [hget]
    · exact card_filter_fin_eq_list_filter_length S
        (fun row => ∀ h : Fin t, Even #{r ∈ seedToMasks d t row h | w r = true})
  rw [hY0_eq, div_le_iff₀ hm_real_pos] at hY0_le
  exact hY0_le

/-- Under any parameter choice with Vazirani false-acceptance error `< 1 / M`, every nonzero
vector satisfies `M * seedAcceptCount t k w < |poweringMasks (t * d) k|`. -/
theorem mul_seedAcceptCount_lt_of_bound {d t k M : ℕ} (hk : 0 < k) {w : Fin d → Bool}
    (hw : ∃ r : Fin d, w r = true)
    (hbound : (1 / (2 ^ t : ℝ) + Real.sqrt ((2 ^ t : ℝ) - 1) / (2 * (k : ℝ))) * (M : ℝ) < 1) :
    M * seedAcceptCount t k w < (poweringMasks (t * d) k).length := by
  have hm_pos : (0 : ℝ) < ((poweringMasks (t * d) k).length : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (poweringMasks (t * d) k).length)
  have hle := seedAcceptCount_nonzero_le (t := t) hk hw
  have hreal : ((M * seedAcceptCount t k w : ℕ) : ℝ) < ((poweringMasks (t * d) k).length : ℝ) := by
    rw [Nat.cast_mul]
    calc (M : ℝ) * (seedAcceptCount t k w : ℝ)
        ≤ (M : ℝ) * ((1 / (2 ^ t : ℝ) + Real.sqrt ((2 ^ t : ℝ) - 1) / (2 * (k : ℝ))) *
            ((poweringMasks (t * d) k).length : ℝ)) :=
          mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg M)
      _ = ((1 / (2 ^ t : ℝ) + Real.sqrt ((2 ^ t : ℝ) - 1) / (2 * (k : ℝ))) * (M : ℝ)) *
            ((poweringMasks (t * d) k).length : ℝ) := by ring
      _ < 1 * ((poweringMasks (t * d) k).length : ℝ) :=
          mul_lt_mul_of_pos_right hbound hm_pos
      _ = ((poweringMasks (t * d) k).length : ℝ) := one_mul _
  exact_mod_cast hreal

/-- Purely natural-number parameter certificate for the Vazirani error bound:
`2 * M < 2 ^ t` and `M ^ 2 * 2 ^ t ≤ k ^ 2` (with `0 < k`) imply
`(2 ^ (-t) + √(2 ^ t - 1) / (2 * k)) * M < 1`. -/
theorem errorBound_mul_lt_one {t k M : ℕ} (hk : 0 < k) (ht : 2 * M < 2 ^ t)
    (hk2 : M ^ 2 * 2 ^ t ≤ k ^ 2) :
    (1 / (2 ^ t : ℝ) + Real.sqrt ((2 ^ t : ℝ) - 1) / (2 * (k : ℝ))) * (M : ℝ) < 1 := by
  have h2t_pos : (0 : ℝ) < (2 ^ t : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : (M : ℝ) / (2 ^ t : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ h2t_pos (by norm_num : (0 : ℝ) < 2)]
    have ht_real : (2 : ℝ) * (M : ℝ) < (2 ^ t : ℝ) := by exact_mod_cast ht
    linarith
  have hsqrt : Real.sqrt ((2 ^ t : ℝ) - 1) ≤ Real.sqrt (2 ^ t : ℝ) :=
    Real.sqrt_le_sqrt (by linarith)
  have hmul_le : (M : ℝ) * Real.sqrt (2 ^ t : ℝ) ≤ (k : ℝ) := by
    have hsq : ((M : ℝ) * Real.sqrt (2 ^ t : ℝ)) ^ 2 ≤ (k : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h2t_pos.le]
      exact_mod_cast hk2
    nlinarith [mul_nonneg (Nat.cast_nonneg M) (Real.sqrt_nonneg (2 ^ t : ℝ)), hk_pos]
  have h2 : Real.sqrt ((2 ^ t : ℝ) - 1) / (2 * (k : ℝ)) * (M : ℝ) ≤ 1 / 2 := by
    have hstep : Real.sqrt ((2 ^ t : ℝ) - 1) * (M : ℝ) ≤ (k : ℝ) :=
      (mul_le_mul_of_nonneg_right hsqrt (Nat.cast_nonneg M)).trans (by linarith)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))
      (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsplit : (1 / (2 ^ t : ℝ) + Real.sqrt ((2 ^ t : ℝ) - 1) / (2 * (k : ℝ))) * (M : ℝ) =
      (M : ℝ) / (2 ^ t : ℝ) + Real.sqrt ((2 ^ t : ℝ) - 1) / (2 * (k : ℝ)) * (M : ℝ) := by
    ring
  linarith

/-! ### 4. Single-matrix bilinear `#OV` aggregation and exact count recovery -/

/-- Aggregated `ZMod (2 ^ ℓ)` bilinear block evaluation over `{I | #I ≤ t + ℓ - 1}`. -/
def aggregatedBlockEval {d : ℕ} (t ℓ : ℕ)
    (cAgg : Finset (Fin d) → ZMod (2 ^ ℓ))
    (A B : List (Fin d → Bool)) : ZMod (2 ^ ℓ) :=
  ∑ I ∈ (univ : Finset (Fin d)).powerset.filter (fun I => #I ≤ t + ℓ - 1),
    cAgg I *
      ((A.filter fun a => ∀ r ∈ I, a r = true).length : ZMod (2 ^ ℓ)) *
      ((B.filter fun b => ∀ r ∈ I, b r = true).length : ZMod (2 ^ ℓ))

private theorem filter_all_true_length_eq_sum_prod {d : ℕ} (ℓ : ℕ) (I : Finset (Fin d))
    (L : List (Fin d → Bool)) :
    ((L.filter fun a => ∀ r ∈ I, a r = true).length : ZMod (2 ^ ℓ)) =
      (L.map fun a => ∏ r ∈ I, if a r then (1 : ZMod (2 ^ ℓ)) else 0).sum := by
  rw [← list_sum_map_ite_one_zero]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rw [prod_bool_indicator_eq]
  split_ifs <;> rfl

private theorem prod_bool_and {d : ℕ} (ℓ : ℕ) (I : Finset (Fin d)) (a b : Fin d → Bool) :
    (∏ r ∈ I, if a r then (1 : ZMod (2 ^ ℓ)) else 0) *
        (∏ r ∈ I, if b r then (1 : ZMod (2 ^ ℓ)) else 0) =
      ∏ r ∈ I, if (a r && b r) then (1 : ZMod (2 ^ ℓ)) else 0 := by
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun r _ => ?_
  cases a r <;> cases b r <;> simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, mul_one, mul_zero]

/-- The bilinear block evaluation over `aggregatedKrawtchoukCoeff` equals the total pair-seed
acceptance sum over `A × B` modulo `2 ^ ℓ`. -/
theorem aggregatedBlockEval_eq_sum_seedAcceptCount {d t k ℓ : ℕ}
    (A B : List (Fin d → Bool)) :
    aggregatedBlockEval t ℓ (aggregatedKrawtchoukCoeff d t k ℓ) A B =
      ((A.map fun a =>
        (B.map fun b => seedAcceptCount t k fun r => a r && b r).sum).sum : ZMod (2 ^ ℓ)) := by
  unfold aggregatedBlockEval
  have hterm : ∀ I : Finset (Fin d),
      aggregatedKrawtchoukCoeff d t k ℓ I *
        ((A.filter fun a => ∀ r ∈ I, a r = true).length : ZMod (2 ^ ℓ)) *
        ((B.filter fun b => ∀ r ∈ I, b r = true).length : ZMod (2 ^ ℓ)) =
      (A.map fun a => (B.map fun b =>
        aggregatedKrawtchoukCoeff d t k ℓ I *
          (∏ r ∈ I, if (a r && b r) then (1 : ZMod (2 ^ ℓ)) else 0)).sum).sum := by
    intro I
    rw [filter_all_true_length_eq_sum_prod, filter_all_true_length_eq_sum_prod,
      mul_assoc, ← List.sum_map_mul_right, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun b _ => ?_
    rw [← mul_assoc, mul_assoc (aggregatedKrawtchoukCoeff d t k ℓ I), prod_bool_and]
  simp_rw [hterm]
  rw [finset_sum_list_sum]
  have hswap : (A.map fun a => ∑ I ∈ (univ : Finset (Fin d)).powerset.filter (fun I =>
        #I ≤ t + ℓ - 1),
      (B.map fun b => aggregatedKrawtchoukCoeff d t k ℓ I *
        (∏ r ∈ I, if (a r && b r) then (1 : ZMod (2 ^ ℓ)) else 0)).sum) =
      A.map fun a => (B.map fun b =>
        (seedAcceptCount t k (fun r => a r && b r) : ZMod (2 ^ ℓ))).sum := by
    refine List.map_congr_left fun a _ => ?_
    rw [finset_sum_list_sum]
    congr 1
    refine List.map_congr_left fun b _ => ?_
    exact aggregatedKrawtchoukCoeff_eval (fun r => a r && b r)
  rw [hswap]
  simp only [Nat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply, Nat.cast_list_sum, List.map_map]
  rfl

private theorem list_sum_split_orth {α : Type*} (L : List α) (P : α → Prop) [DecidablePred P]
    (f : α → ℕ) (Slen : ℕ) (hP : ∀ x ∈ L, P x → f x = Slen) :
    (L.map f).sum = (L.filter P).length * Slen + ((L.filter fun x => ¬P x).map f).sum := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil, zero_mul,
      add_zero]
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih (fun x hx => hP x (List.mem_cons_of_mem a hx)),
      List.filter_cons, List.filter_cons]
    by_cases ha : P a
    · simp only [ha, decide_true, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, hP a List.mem_cons_self ha]
      ring
    · simp only [ha, decide_false, Bool.false_eq_true, not_false_eq_true, decide_true, ↓reduceIte,
        List.map_cons, List.sum_cons]
      ring

private theorem list_sum_map_le_mul {α : Type*} (L : List α) (f : α → ℕ) (B : ℕ)
    (hB : ∀ x ∈ L, f x ≤ B) :
    (L.map f).sum ≤ L.length * B := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, zero_mul, le_refl]
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := hB a List.mem_cons_self
    have hL := ih (fun x hx => hB x (List.mem_cons_of_mem a hx))
    omega

private theorem list_sum_map_real_le_mul {α : Type*} (L : List α) (f : α → ℕ) (B : ℝ)
    (hB : ∀ x ∈ L, (f x : ℝ) ≤ B) :
    ((L.map f).sum : ℝ) ≤ (L.length : ℝ) * B := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, Nat.cast_zero, List.length_nil, zero_mul, le_refl]
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    have ha := hB a List.mem_cons_self
    have hL := ih (fun x hx => hB x (List.mem_cons_of_mem a hx))
    linarith

/-- **Exact Single-Matrix `#OV` Block Count Recovery Theorem**: under Vazirani-certified `(t, k)`
and `2 ^ ℓ > |S| * |A| * |B|`, unsigned integer floor division of `aggregatedBlockEval` by
`|S| = (poweringMasks (t * d) k).length` recovers the exact count of orthogonal pairs in
`A × B`. -/
theorem aggregatedBlockEval_div_eq_orthCount {d t k ℓ : ℕ} (hk : 0 < k)
    (A B : List (Fin d → Bool))
    (hmod : (poweringMasks (t * d) k).length * A.length * B.length < 2 ^ ℓ)
    (hbound : (1 / (2 ^ t : ℝ) + Real.sqrt ((2 ^ t : ℝ) - 1) / (2 * (k : ℝ))) *
      ((A.length * B.length : ℕ) : ℝ) < 1) :
    (aggregatedBlockEval t ℓ (aggregatedKrawtchoukCoeff d t k ℓ) A B).val /
        (poweringMasks (t * d) k).length =
      (A.map fun a => (B.filter fun b => ∀ r : Fin d, ¬(a r = true ∧ b r = true)).length).sum := by
  set Slen := (poweringMasks (t * d) k).length
  have hSpos : 0 < Slen := Nat.pos_of_ne_zero (NeZero.ne Slen)
  have hSreal : (0 : ℝ) < (Slen : ℝ) := by exact_mod_cast hSpos
  set total := (A.map fun a =>
    (B.map fun b => seedAcceptCount t k fun r => a r && b r).sum).sum
  have htotal_le : total ≤ Slen * A.length * B.length := by
    have hA : total ≤ A.length * (B.length * Slen) := by
      refine list_sum_map_le_mul A _ (B.length * Slen) fun a _ => ?_
      exact list_sum_map_le_mul B _ Slen fun b _ => seedAcceptCount_le_length t k _
    have hcomm : A.length * (B.length * Slen) = Slen * A.length * B.length := by ring
    exact hcomm ▸ hA
  have htotal_lt : total < 2 ^ ℓ := lt_of_le_of_lt htotal_le hmod
  rw [aggregatedBlockEval_eq_sum_seedAcceptCount]
  change (total : ZMod (2 ^ ℓ)).val / Slen = _
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt htotal_lt]
  set C := (A.map fun a =>
    (B.filter fun b => ∀ r : Fin d, ¬(a r = true ∧ b r = true)).length).sum
  set R := (A.map fun a =>
    ((B.filter fun b => ¬∀ r : Fin d, ¬(a r = true ∧ b r = true)).map
      fun b => seedAcceptCount t k fun r => a r && b r).sum).sum
  have hsplit : total = C * Slen + R := by
    have hrow : ∀ a ∈ A, (B.map fun b => seedAcceptCount t k fun r => a r && b r).sum =
        (B.filter fun b => ∀ r : Fin d, ¬(a r = true ∧ b r = true)).length * Slen +
        ((B.filter fun b => ¬∀ r : Fin d, ¬(a r = true ∧ b r = true)).map
          fun b => seedAcceptCount t k fun r => a r && b r).sum := by
      intro a _
      refine list_sum_split_orth B (fun b => ∀ r : Fin d, ¬(a r = true ∧ b r = true))
        (fun b => seedAcceptCount t k fun r => a r && b r) Slen fun b _ horth => ?_
      have hfalse : (fun r => a r && b r) = fun _ => false := by
        funext r
        cases har : a r <;> cases hbr : b r
        · rfl
        · rfl
        · rfl
        · exact absurd ⟨har, hbr⟩ (horth r)
      rw [hfalse]
      exact seedAcceptCount_false t k
    have hmap : A.map (fun a => (B.map fun b => seedAcceptCount t k fun r => a r && b r).sum) =
        A.map (fun a =>
          (B.filter fun b => ∀ r : Fin d, ¬(a r = true ∧ b r = true)).length * Slen +
          ((B.filter fun b => ¬∀ r : Fin d, ¬(a r = true ∧ b r = true)).map
            fun b => seedAcceptCount t k fun r => a r && b r).sum) :=
      List.map_congr_left hrow
    have hsum_add : ∀ (L : List (Fin d → Bool)) (f g : (Fin d → Bool) → ℕ),
        (L.map fun a => f a + g a).sum = (L.map f).sum + (L.map g).sum := by
      intro L f g
      induction L with
      | nil => simp only [List.map_nil, List.sum_nil, add_zero]
      | cons a L ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
    change (A.map _).sum = C * Slen + R
    rw [hmap, hsum_add, ← List.sum_map_mul_right]
  have hR_lt : R < Slen := by
    set err : ℝ := 1 / (2 ^ t : ℝ) + Real.sqrt ((2 ^ t : ℝ) - 1) / (2 * (k : ℝ))
    have herr_nonneg : 0 ≤ err := by positivity
    have hR_real : (R : ℝ) ≤ ((A.length * B.length : ℕ) : ℝ) * (err * (Slen : ℝ)) := by
      have hA : (R : ℝ) ≤ (A.length : ℝ) * ((B.length : ℝ) * (err * (Slen : ℝ))) := by
        refine list_sum_map_real_le_mul A _ ((B.length : ℝ) * (err * (Slen : ℝ))) fun a _ => ?_
        have hB := list_sum_map_real_le_mul
          (B.filter fun b => ¬∀ r : Fin d, ¬(a r = true ∧ b r = true))
          (fun b => seedAcceptCount t k fun r => a r && b r) (err * (Slen : ℝ)) fun b hb => ?_
        · have hlen : ((B.filter fun b => ¬∀ r : Fin d, ¬(a r = true ∧ b r = true)).length : ℝ) ≤
              (B.length : ℝ) := by exact_mod_cast List.length_filter_le _ B
          exact hB.trans (mul_le_mul_of_nonneg_right hlen (mul_nonneg herr_nonneg hSreal.le))
        · have hnot : ¬∀ r : Fin d, ¬(a r = true ∧ b r = true) :=
            of_decide_eq_true (List.mem_filter.mp hb).2
          push Not at hnot
          obtain ⟨r, har, hbr⟩ := hnot
          exact seedAcceptCount_nonzero_le hk ⟨r, by rw [har, hbr]; rfl⟩
      rw [Nat.cast_mul, mul_assoc]
      exact hA
    have hstrict : (R : ℝ) < (Slen : ℝ) := by
      calc (R : ℝ)
          ≤ ((A.length * B.length : ℕ) : ℝ) * (err * (Slen : ℝ)) := hR_real
        _ = (err * ((A.length * B.length : ℕ) : ℝ)) * (Slen : ℝ) := by ring
        _ < 1 * (Slen : ℝ) := mul_lt_mul_of_pos_right hbound hSreal
        _ = (Slen : ℝ) := one_mul _
    exact_mod_cast hstrict
  rw [hsplit, Nat.mul_comm C Slen, Nat.mul_add_div hSpos, Nat.div_eq_of_lt hR_lt, Nat.add_zero]

/-- Purely natural-number parameter specialization of `aggregatedBlockEval_div_eq_orthCount`. -/
theorem aggregatedBlockEval_div_eq_orthCount_of_params {d t k ℓ : ℕ} (hk : 0 < k)
    (A B : List (Fin d → Bool))
    (hmod : (poweringMasks (t * d) k).length * A.length * B.length < 2 ^ ℓ)
    (ht : 2 * (A.length * B.length) < 2 ^ t)
    (hk2 : (A.length * B.length) ^ 2 * 2 ^ t ≤ k ^ 2) :
    (aggregatedBlockEval t ℓ (aggregatedKrawtchoukCoeff d t k ℓ) A B).val /
        (poweringMasks (t * d) k).length =
      (A.map fun a => (B.filter fun b => ∀ r : Fin d, ¬(a r = true ∧ b r = true)).length).sum :=
  aggregatedBlockEval_div_eq_orthCount hk A B hmod (errorBound_mul_lt_one hk ht hk2)

/-- Bridge between canonical `Cslib.Complexity.OV.Orthogonal` on `List Bool` and coordinatewise
disjointness on `Fin d → Bool` when `a.length ≤ d`. -/
theorem ov_orthogonal_iff_fin {d : ℕ} {a b : List Bool} (ha : a.length ≤ d) :
    Cslib.Complexity.OV.Orthogonal a b ↔
      ∀ r : Fin d, ¬(a.getD r.val false = true ∧ b.getD r.val false = true) := by
  rw [Cslib.Complexity.OV.orthogonal_iff_forall_lt]
  constructor
  · intro h r ⟨har, hbr⟩
    by_cases hlt : r.val < a.length
    · rcases h r.val hlt with h0 | h0
      · exact Bool.noConfusion (h0.symm.trans har)
      · exact Bool.noConfusion (h0.symm.trans hbr)
    · have hnone : a.getD r.val false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hlt)]
        rfl
      exact Bool.noConfusion (hnone.symm.trans har)
  · intro h i hi
    have hnot := h ⟨i, lt_of_lt_of_le hi ha⟩
    cases hai : a.getD i false <;> cases hbi : b.getD i false
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd ⟨hai, hbi⟩ hnot

private theorem list_sum_countP_comm {α β : Type*} (A : List α) (B : List β)
    (P : α → β → Bool) :
    (A.map fun a => B.countP fun b => P a b).sum =
      (B.map fun b => A.countP fun a => P a b).sum := by
  induction A with
  | nil =>
    rw [List.map_nil, List.sum_nil]
    induction B with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons, List.sum_cons, List.countP_nil, Nat.zero_add, ih]
  | cons a A ih =>
    rw [List.map_cons, List.sum_cons, ih]
    clear ih
    induction B with
    | nil => rfl
    | cons b B ihB =>
      rw [List.countP_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        List.countP_cons, ← ihB]
      omega

/-- Exact single-matrix recovery of total `#OV` count `(sharpOV (A, B)).sum` for canonical
`List Bool` vector families with `∀ a ∈ A, a.length ≤ d`. -/
theorem sum_sharpOV_eq_aggregatedBlockEval_div {d t k ℓ : ℕ} (hk : 0 < k)
    (A B : List (List Bool)) (hA : ∀ a ∈ A, a.length ≤ d)
    (hmod : (poweringMasks (t * d) k).length * A.length * B.length < 2 ^ ℓ)
    (hbound : (1 / (2 ^ t : ℝ) + Real.sqrt ((2 ^ t : ℝ) - 1) / (2 * (k : ℝ))) *
      ((A.length * B.length : ℕ) : ℝ) < 1) :
    (aggregatedBlockEval t ℓ (aggregatedKrawtchoukCoeff d t k ℓ)
        (A.map fun a => fun r : Fin d => a.getD r.val false)
        (B.map fun b => fun r : Fin d => b.getD r.val false)).val /
      (poweringMasks (t * d) k).length = (sharpOV (A, B)).sum := by
  have hrec := aggregatedBlockEval_div_eq_orthCount (d := d) (t := t) (k := k) (ℓ := ℓ) hk
    (A.map fun a => fun r : Fin d => a.getD r.val false)
    (B.map fun b => fun r : Fin d => b.getD r.val false)
    (by simpa only [List.length_map] using hmod)
    (by simpa only [List.length_map] using hbound)
  rw [hrec]
  unfold sharpOV
  dsimp only
  rw [← list_sum_countP_comm A B fun a b => decide (Cslib.Complexity.OV.Orthogonal a b)]
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  dsimp only [Function.comp_apply]
  rw [List.filter_map, List.length_map, List.countP_eq_length_filter]
  congr 1
  refine List.filter_congr fun b _ => ?_
  dsimp only [Function.comp_apply]
  simp only [decide_eq_decide]
  exact (ov_orthogonal_iff_fin (hA a ha)).symm

/-! ### 5. Direct dimension-`d` `BatchPartialMatch` mismatch shift and exact recovery -/

/-- Exact ternary coordinate match predicate on canonical `WildcardSym`. -/
def WildcardSym.Matches : WildcardSym → Bool → Prop
  | .zero, b => b = false
  | .one, b => b = true
  | .star, _ => True

instance (q : WildcardSym) (b : Bool) : Decidable (q.Matches b) := by
  cases q <;> unfold WildcardSym.Matches <;> infer_instance

/-- Boolean mismatch indicator for a ternary `WildcardSym` query bit against a database bit:
`true` iff the coordinate fails to match. -/
def WildcardSym.mismatch : WildcardSym → Bool → Bool
  | .zero, b => b
  | .one, b => !b
  | .star, _ => false

/-- A coordinate mismatches iff it does not satisfy `WildcardSym.Matches`. -/
theorem WildcardSym.mismatch_eq_false_iff (q : WildcardSym) (b : Bool) :
    q.mismatch b = false ↔ q.Matches b := by
  cases q <;> cases b <;>
    simp only [WildcardSym.mismatch, WildcardSym.Matches, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false]

/-- Bridge between canonical `MatchesWildcard` on `List Bool` / `List WildcardSym` and
coordinatewise `WildcardSym.Matches` on `Fin d` when `u.length ≤ d`. -/
theorem matchesWildcard_iff_fin {d : ℕ} {x : List Bool} {u : List WildcardSym}
    (hu : u.length ≤ d) :
    MatchesWildcard x u ↔
      ∀ r : Fin d, (u.getD r.val .star).Matches (x.getD r.val false) := by
  unfold MatchesWildcard
  constructor
  · intro h r
    by_cases hlt : r.val < u.length
    · have hr := h r.val hlt
      cases hq : u.getD r.val .star <;> rw [hq] at hr <;> exact hr
    · have hnone : u.getD r.val .star = .star := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hlt)]
        rfl
      rw [hnone]
      exact trivial
  · intro h i hi
    have hr := h ⟨i, lt_of_lt_of_le hi hu⟩
    dsimp only at hr
    cases hq : u.getD i .star <;> rw [hq] at hr <;> exact hr

/-- Direct dimension-`d` upward binomial shift `Λ(q)_J` transforming `cAgg` over `{I | #I ≤ D}`
so that `∑_J Λ(q)_J x^J = ∑_I cAgg_I m(q, x)^I` directly in dimension `d`. -/
def partialMatchShiftCoeff {d : ℕ} (ℓ D : ℕ) (cAgg : Finset (Fin d) → ZMod (2 ^ ℓ))
    (q : Fin d → WildcardSym) (J : Finset (Fin d)) : ZMod (2 ^ ℓ) :=
  if (#J ≤ D) ∧ (∀ r ∈ J, q r ≠ .star) then
    let signJ : ZMod (2 ^ ℓ) := if Even #{r ∈ J | q r = .one} then 1 else -1
    signJ * ∑ I ∈ (univ : Finset (Fin d)).powerset.filter (fun I =>
        #I ≤ D ∧ J ⊆ I ∧ ∀ r ∈ I \ J, q r = .one),
      cAgg I
  else 0

private theorem prod_mismatch_expand {d : ℕ} (ℓ : ℕ) (I : Finset (Fin d))
    (q : Fin d → WildcardSym) (x : Fin d → Bool) :
    (∏ r ∈ I, if (q r).mismatch (x r) then (1 : ZMod (2 ^ ℓ)) else 0) =
      ∑ J ∈ I.powerset.filter (fun J => (∀ r ∈ J, q r ≠ .star) ∧
          ∀ r ∈ I \ J, q r = .one),
        (if Even #{r ∈ J | q r = .one} then (1 : ZMod (2 ^ ℓ)) else -1) *
          (∏ r ∈ J, if x r then (1 : ZMod (2 ^ ℓ)) else 0) := by
  by_cases hwild : ∃ r ∈ I, q r = .star
  · obtain ⟨r₀, hr₀, hqr₀⟩ := hwild
    have hlhs : (∏ r ∈ I, if (q r).mismatch (x r) then (1 : ZMod (2 ^ ℓ)) else 0) = 0 := by
      refine prod_eq_zero hr₀ ?_
      rw [hqr₀]
      rfl
    have hrhs : (I.powerset.filter fun J => (∀ r ∈ J, q r ≠ .star) ∧
        ∀ r ∈ I \ J, q r = .one) = ∅ := by
      ext J
      simp only [mem_filter, mem_powerset, notMem_empty, iff_false, not_and]
      intro _ hJ hdiff
      by_cases hmem : r₀ ∈ J
      · exact hJ r₀ hmem hqr₀
      · have h1 := hdiff r₀ (mem_sdiff.mpr ⟨hr₀, hmem⟩)
        rw [hqr₀] at h1
        exact WildcardSym.noConfusion h1
    rw [hlhs, hrhs, sum_empty]
  · push Not at hwild
    set I₀ := I.filter fun r => q r = .zero
    set I₁ := I.filter fun r => q r = .one
    have hdisj : Disjoint I₀ I₁ := by
      refine disjoint_left.mpr fun r hr₀ hr₁ => ?_
      have h0 := (mem_filter.mp hr₀).2
      have h1 := (mem_filter.mp hr₁).2
      rw [h0] at h1
      exact WildcardSym.noConfusion h1
    have hunion : I = I₀ ∪ I₁ := by
      ext r
      simp only [mem_union, mem_filter, I₀, I₁]
      constructor
      · intro hr
        cases hqr : q r
        · exact Or.inl ⟨hr, rfl⟩
        · exact Or.inr ⟨hr, rfl⟩
        · exact absurd hqr (hwild r hr)
      · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
    have hprod_split : (∏ r ∈ I, if (q r).mismatch (x r) then (1 : ZMod (2 ^ ℓ)) else 0) =
        (∏ r ∈ I₀, if x r then (1 : ZMod (2 ^ ℓ)) else 0) *
          (∏ r ∈ I₁, (1 + (-(if x r then (1 : ZMod (2 ^ ℓ)) else 0)))) := by
      rw [hunion, prod_union hdisj]
      congr 1
      · refine prod_congr rfl fun r hr => ?_
        rw [(mem_filter.mp hr).2]
        rfl
      · refine prod_congr rfl fun r hr => ?_
        rw [(mem_filter.mp hr).2]
        cases x r <;> simp only [WildcardSym.mismatch, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, neg_zero, add_zero, add_neg_cancel]
    rw [hprod_split, prod_one_add, mul_sum]
    refine sum_bij (fun K _ => I₀ ∪ K) ?_ ?_ ?_ ?_
    · intro K hK
      have hKI₁ : K ⊆ I₁ := mem_powerset.mp hK
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_, ?_⟩
      · rw [hunion]
        exact union_subset_union_right hKI₁
      · intro r hr
        have hrI : r ∈ I := by
          rw [hunion]
          exact union_subset_union_right hKI₁ hr
        exact hwild r hrI
      · intro r hr
        have hrI : r ∈ I := (mem_sdiff.mp hr).1
        have hrnot : r ∉ I₀ ∪ K := (mem_sdiff.mp hr).2
        rw [hunion, mem_union] at hrI
        rcases hrI with hr0 | hr1
        · exact absurd (mem_union_left K hr0) hrnot
        · exact (mem_filter.mp hr1).2
    · intro K₁ hK₁ K₂ hK₂ heq
      have hd₁ : Disjoint I₀ K₁ := disjoint_of_subset_right (mem_powerset.mp hK₁) hdisj
      have hd₂ : Disjoint I₀ K₂ := disjoint_of_subset_right (mem_powerset.mp hK₂) hdisj
      ext r
      constructor
      · intro hr
        have hmem : r ∈ I₀ ∪ K₂ := heq ▸ mem_union_right I₀ hr
        rcases mem_union.mp hmem with hr0 | hr2
        · exact absurd hr (disjoint_left.mp hd₁ hr0)
        · exact hr2
      · intro hr
        have hmem : r ∈ I₀ ∪ K₁ := heq.symm ▸ mem_union_right I₀ hr
        rcases mem_union.mp hmem with hr0 | hr1
        · exact absurd hr (disjoint_left.mp hd₂ hr0)
        · exact hr1
    · intro J hJ
      obtain ⟨hJI, _, hdiff⟩ := mem_filter.mp hJ
      have hJI' : J ⊆ I := mem_powerset.mp hJI
      have hI₀J : I₀ ⊆ J := by
        intro r hr0
        by_contra hrnot
        have h1 := hdiff r (mem_sdiff.mpr ⟨(mem_filter.mp hr0).1, hrnot⟩)
        have h0 := (mem_filter.mp hr0).2
        rw [h0] at h1
        exact WildcardSym.noConfusion h1
      refine ⟨J ∩ I₁, mem_powerset.mpr inter_subset_right, ?_⟩
      ext r
      simp only [mem_union, mem_inter]
      constructor
      · rintro (hr0 | ⟨hrJ, _⟩)
        · exact hI₀J hr0
        · exact hrJ
      · intro hrJ
        have hrI := hJI' hrJ
        rw [hunion, mem_union] at hrI
        rcases hrI with hr0 | hr1
        · exact Or.inl hr0
        · exact Or.inr ⟨hrJ, hr1⟩
    · intro K hK
      have hKI₁ : K ⊆ I₁ := mem_powerset.mp hK
      have hd : Disjoint I₀ K := disjoint_of_subset_right hKI₁ hdisj
      have hK_eq : (I₀ ∪ K).filter (fun r => q r = .one) = K := by
        ext r
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hr0 | hrK, h1⟩
          · have h0 := (mem_filter.mp hr0).2
            rw [h0] at h1
            exact WildcardSym.noConfusion h1
          · exact hrK
        · intro hrK
          exact ⟨Or.inr hrK, (mem_filter.mp (hKI₁ hrK)).2⟩
      rw [hK_eq, prod_union hd, prod_neg]
      have hsign : (-1 : ZMod (2 ^ ℓ)) ^ #K = if Even #K then (1 : ZMod (2 ^ ℓ)) else -1 := by
        rcases Nat.even_or_odd #K with he | ho
        · simp only [he, ↓reduceIte, he.neg_one_pow]
        · have hne : ¬Even #K := Nat.not_even_iff_odd.mpr ho
          simp only [hne, ↓reduceIte, ho.neg_one_pow]
      rw [hsign]
      ring

/-- **Direct Dimension-`d` `BatchPartialMatch` Polynomial Identity**: shifting the coefficients
`cAgg` via `partialMatchShiftCoeff` computes the exact evaluation of `cAgg` on the mismatch
vector `(q r).mismatch (x r)` directly over subsets `J ⊆ Fin d` of size at most `D`. -/
theorem partialMatchShiftCoeff_eval {d : ℕ} (ℓ D : ℕ) (cAgg : Finset (Fin d) → ZMod (2 ^ ℓ))
    (q : Fin d → WildcardSym) (x : Fin d → Bool) :
    (∑ J ∈ (univ : Finset (Fin d)).powerset.filter (fun J => #J ≤ D),
      partialMatchShiftCoeff ℓ D cAgg q J *
        (∏ r ∈ J, if x r then (1 : ZMod (2 ^ ℓ)) else 0)) =
      ∑ I ∈ (univ : Finset (Fin d)).powerset.filter (fun I => #I ≤ D),
        cAgg I * (∏ r ∈ I, if (q r).mismatch (x r) then (1 : ZMod (2 ^ ℓ)) else 0) := by
  simp_rw [prod_mismatch_expand ℓ _ q x, mul_sum]
  let P : Finset (Fin d) → Finset (Fin d) → Prop := fun I J =>
    #I ≤ D ∧ J ⊆ I ∧ (∀ r ∈ J, q r ≠ .star) ∧ ∀ r ∈ I \ J, q r = .one
  have hlhs : (∑ J ∈ (univ : Finset (Fin d)).powerset.filter (fun J => #J ≤ D),
      partialMatchShiftCoeff ℓ D cAgg q J *
        (∏ r ∈ J, if x r then (1 : ZMod (2 ^ ℓ)) else 0)) =
      ∑ J ∈ (univ : Finset (Fin d)).powerset.filter (fun J => #J ≤ D),
        ∑ I ∈ (univ : Finset (Fin d)).powerset.filter (fun I => #I ≤ D),
          if P I J then
            cAgg I * ((if Even #{r ∈ J | q r = .one} then (1 : ZMod (2 ^ ℓ)) else -1) *
              (∏ r ∈ J, if x r then (1 : ZMod (2 ^ ℓ)) else 0))
          else 0 := by
    refine sum_congr rfl fun J hJ => ?_
    have hJle : #J ≤ D := (mem_filter.mp hJ).2
    unfold partialMatchShiftCoeff
    by_cases hJw : ∀ r ∈ J, q r ≠ .star
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hJle, hJw⟩), mul_sum, sum_mul, ← sum_filter]
      have hfilt : ((univ : Finset (Fin d)).powerset.filter (fun I => #I ≤ D)).filter
          (fun I => P I J) =
          (univ : Finset (Fin d)).powerset.filter
            (fun I => #I ≤ D ∧ J ⊆ I ∧ ∀ r ∈ I \ J, q r = .one) := by
        ext I
        simp only [mem_filter, mem_powerset, P]
        exact ⟨fun ⟨⟨hIu, hIle⟩, _, hJI, _, hdiff⟩ => ⟨hIu, hIle, hJI, hdiff⟩,
          fun ⟨hIu, hIle, hJI, hdiff⟩ => ⟨⟨hIu, hIle⟩, hIle, hJI, hJw, hdiff⟩⟩
      rw [hfilt]
      refine sum_congr rfl fun I _ => by ring
    · have hnot : ¬(#J ≤ D ∧ ∀ r ∈ J, q r ≠ .star) := fun h => hJw h.2
      simp only [hnot, ↓reduceIte, zero_mul]
      symm
      refine sum_eq_zero fun I _ => ?_
      have hnP : ¬P I J := fun hP => hJw hP.2.2.1
      simp only [hnP, ↓reduceIte]
  have hrhs : (∑ I ∈ (univ : Finset (Fin d)).powerset.filter (fun I => #I ≤ D),
      ∑ J ∈ I.powerset.filter (fun J => (∀ r ∈ J, q r ≠ .star) ∧
          ∀ r ∈ I \ J, q r = .one),
        cAgg I * ((if Even #{r ∈ J | q r = .one} then (1 : ZMod (2 ^ ℓ)) else -1) *
          (∏ r ∈ J, if x r then (1 : ZMod (2 ^ ℓ)) else 0))) =
      ∑ I ∈ (univ : Finset (Fin d)).powerset.filter (fun I => #I ≤ D),
        ∑ J ∈ (univ : Finset (Fin d)).powerset.filter (fun J => #J ≤ D),
          if P I J then
            cAgg I * ((if Even #{r ∈ J | q r = .one} then (1 : ZMod (2 ^ ℓ)) else -1) *
              (∏ r ∈ J, if x r then (1 : ZMod (2 ^ ℓ)) else 0))
          else 0 := by
    refine sum_congr rfl fun I hI => ?_
    have hIle : #I ≤ D := (mem_filter.mp hI).2
    rw [← sum_filter]
    refine sum_congr (ext fun J => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_powerset, P]
    exact ⟨fun ⟨hJI, hJw, hdiff⟩ =>
        ⟨⟨subset_univ _, (card_le_card hJI).trans hIle⟩, hIle, hJI, hJw, hdiff⟩,
      fun ⟨_, _, hJI, hJw, hdiff⟩ => ⟨hJI, hJw, hdiff⟩⟩
  rw [hlhs, hrhs, sum_comm]

/-- Aggregated `ZMod (2 ^ ℓ)` single-query evaluation against a database block `B` directly over
subsets `J ⊆ Fin d` of size at most `t + ℓ - 1`. -/
def aggregatedPartialMatchEval {d : ℕ} (t ℓ : ℕ)
    (cAgg : Finset (Fin d) → ZMod (2 ^ ℓ))
    (q : Fin d → WildcardSym) (B : List (Fin d → Bool)) : ZMod (2 ^ ℓ) :=
  ∑ J ∈ (univ : Finset (Fin d)).powerset.filter (fun J => #J ≤ t + ℓ - 1),
    partialMatchShiftCoeff ℓ (t + ℓ - 1) cAgg q J *
      ((B.filter fun x => ∀ r ∈ J, x r = true).length : ZMod (2 ^ ℓ))

/-- Evaluating `aggregatedPartialMatchEval` over `aggregatedKrawtchoukCoeff` equals the sum of
seed acceptance counts of mismatch vectors across the database block `B` modulo `2 ^ ℓ`. -/
theorem aggregatedPartialMatchEval_eq_sum_seedAcceptCount {d t k ℓ : ℕ}
    (q : Fin d → WildcardSym) (B : List (Fin d → Bool)) :
    aggregatedPartialMatchEval t ℓ (aggregatedKrawtchoukCoeff d t k ℓ) q B =
      ((B.map fun x => seedAcceptCount t k fun r => (q r).mismatch (x r)).sum :
        ZMod (2 ^ ℓ)) := by
  unfold aggregatedPartialMatchEval
  have hterm : ∀ J : Finset (Fin d),
      partialMatchShiftCoeff ℓ (t + ℓ - 1) (aggregatedKrawtchoukCoeff d t k ℓ) q J *
        ((B.filter fun x => ∀ r ∈ J, x r = true).length : ZMod (2 ^ ℓ)) =
      (B.map fun x =>
        partialMatchShiftCoeff ℓ (t + ℓ - 1) (aggregatedKrawtchoukCoeff d t k ℓ) q J *
          (∏ r ∈ J, if x r then (1 : ZMod (2 ^ ℓ)) else 0)).sum := by
    intro J
    rw [filter_all_true_length_eq_sum_prod, ← List.sum_map_mul_left]
  simp_rw [hterm]
  rw [finset_sum_list_sum]
  have hinner : (B.map fun x =>
      ∑ J ∈ (univ : Finset (Fin d)).powerset.filter (fun J => #J ≤ t + ℓ - 1),
        partialMatchShiftCoeff ℓ (t + ℓ - 1) (aggregatedKrawtchoukCoeff d t k ℓ) q J *
          (∏ r ∈ J, if x r then (1 : ZMod (2 ^ ℓ)) else 0)) =
      B.map fun x => (seedAcceptCount t k (fun r => (q r).mismatch (x r)) : ZMod (2 ^ ℓ)) := by
    refine List.map_congr_left fun x _ => ?_
    rw [partialMatchShiftCoeff_eval, aggregatedKrawtchoukCoeff_eval]
  rw [hinner, Nat.cast_list_sum, List.map_map]
  rfl

/-- **Exact Single-Matrix `BatchPartialMatch` Recovery Theorem** (directly in dimension `d` with
one-sided database grouping): under Vazirani-certified `(t, k)` for `|B|` and
`2 ^ ℓ > |S| * |B|`, integer floor division of `aggregatedPartialMatchEval` by `|S|` recovers the
exact number of vectors in `B` matching `q`. -/
theorem aggregatedPartialMatchEval_div_eq_matchCount {d t k ℓ : ℕ} (hk : 0 < k)
    (q : Fin d → WildcardSym) (B : List (Fin d → Bool))
    (hmod : (poweringMasks (t * d) k).length * B.length < 2 ^ ℓ)
    (hbound : (1 / (2 ^ t : ℝ) + Real.sqrt ((2 ^ t : ℝ) - 1) / (2 * (k : ℝ))) *
      (B.length : ℝ) < 1) :
    (aggregatedPartialMatchEval t ℓ (aggregatedKrawtchoukCoeff d t k ℓ) q B).val /
        (poweringMasks (t * d) k).length =
      (B.filter fun x => ∀ r : Fin d, (q r).Matches (x r)).length := by
  set Slen := (poweringMasks (t * d) k).length
  have hSpos : 0 < Slen := Nat.pos_of_ne_zero (NeZero.ne Slen)
  have hSreal : (0 : ℝ) < (Slen : ℝ) := by exact_mod_cast hSpos
  set total := (B.map fun x => seedAcceptCount t k fun r => (q r).mismatch (x r)).sum
  have htotal_le : total ≤ Slen * B.length := by
    have hle := list_sum_map_le_mul B
      (fun x => seedAcceptCount t k fun r => (q r).mismatch (x r)) Slen
      fun x _ => seedAcceptCount_le_length t k _
    rw [Nat.mul_comm] at hle
    exact hle
  have htotal_lt : total < 2 ^ ℓ := lt_of_le_of_lt htotal_le hmod
  rw [aggregatedPartialMatchEval_eq_sum_seedAcceptCount]
  change (total : ZMod (2 ^ ℓ)).val / Slen = _
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt htotal_lt]
  set C := (B.filter fun x => ∀ r : Fin d, (q r).Matches (x r)).length
  set R := ((B.filter fun x => ¬∀ r : Fin d, (q r).Matches (x r)).map
    fun x => seedAcceptCount t k fun r => (q r).mismatch (x r)).sum
  have hsplit : total = C * Slen + R := by
    refine list_sum_split_orth B (fun x => ∀ r : Fin d, (q r).Matches (x r))
      (fun x => seedAcceptCount t k fun r => (q r).mismatch (x r)) Slen fun x _ hmatch => ?_
    have hfalse : (fun r => (q r).mismatch (x r)) = fun _ => false := by
      funext r
      exact (WildcardSym.mismatch_eq_false_iff (q r) (x r)).mpr (hmatch r)
    rw [hfalse]
    exact seedAcceptCount_false t k
  have hR_lt : R < Slen := by
    set err : ℝ := 1 / (2 ^ t : ℝ) + Real.sqrt ((2 ^ t : ℝ) - 1) / (2 * (k : ℝ))
    have herr_nonneg : 0 ≤ err := by positivity
    have hR_real : (R : ℝ) ≤ (B.length : ℝ) * (err * (Slen : ℝ)) := by
      have hB := list_sum_map_real_le_mul
        (B.filter fun x => ¬∀ r : Fin d, (q r).Matches (x r))
        (fun x => seedAcceptCount t k fun r => (q r).mismatch (x r)) (err * (Slen : ℝ))
        fun x hx => ?_
      · have hlen : ((B.filter fun x => ¬∀ r : Fin d, (q r).Matches (x r)).length : ℝ) ≤
            (B.length : ℝ) := by exact_mod_cast List.length_filter_le _ B
        exact hB.trans (mul_le_mul_of_nonneg_right hlen (mul_nonneg herr_nonneg hSreal.le))
      · have hnot : ¬∀ r : Fin d, (q r).Matches (x r) :=
          of_decide_eq_true (List.mem_filter.mp hx).2
        push Not at hnot
        obtain ⟨r, hrm⟩ := hnot
        have hmtrue : (q r).mismatch (x r) = true := by
          cases hm : (q r).mismatch (x r)
          · exact absurd ((WildcardSym.mismatch_eq_false_iff (q r) (x r)).mp hm) hrm
          · rfl
        exact seedAcceptCount_nonzero_le hk ⟨r, hmtrue⟩
    have hstrict : (R : ℝ) < (Slen : ℝ) := by
      calc (R : ℝ)
          ≤ (B.length : ℝ) * (err * (Slen : ℝ)) := hR_real
        _ = (err * (B.length : ℝ)) * (Slen : ℝ) := by ring
        _ < 1 * (Slen : ℝ) := mul_lt_mul_of_pos_right hbound hSreal
        _ = (Slen : ℝ) := one_mul _
    exact_mod_cast hstrict
  rw [hsplit, Nat.mul_comm C Slen, Nat.mul_add_div hSpos, Nat.div_eq_of_lt hR_lt, Nat.add_zero]

/-- Purely natural-number parameter specialization of
`aggregatedPartialMatchEval_div_eq_matchCount`. -/
theorem aggregatedPartialMatchEval_div_eq_matchCount_of_params {d t k ℓ : ℕ} (hk : 0 < k)
    (q : Fin d → WildcardSym) (B : List (Fin d → Bool))
    (hmod : (poweringMasks (t * d) k).length * B.length < 2 ^ ℓ)
    (ht : 2 * B.length < 2 ^ t)
    (hk2 : B.length ^ 2 * 2 ^ t ≤ k ^ 2) :
    (aggregatedPartialMatchEval t ℓ (aggregatedKrawtchoukCoeff d t k ℓ) q B).val /
        (poweringMasks (t * d) k).length =
      (B.filter fun x => ∀ r : Fin d, (q r).Matches (x r)).length :=
  aggregatedPartialMatchEval_div_eq_matchCount hk q B hmod (errorBound_mul_lt_one hk ht hk2)

/-- Exact batch recovery of canonical `sharpPartialMatch I` across all queries in `I.queries`
directly in dimension `d ≥ pmDataDim I` via `aggregatedPartialMatchEval`. -/
theorem sharpPartialMatch_eq_map_aggregatedEval {d t k ℓ : ℕ}
    (I : PartialMatchInstance) (hd : pmDataDim I ≤ d) (hk : 0 < k)
    (hmod : (poweringMasks (t * d) k).length * I.db.length < 2 ^ ℓ)
    (hbound : (1 / (2 ^ t : ℝ) + Real.sqrt ((2 ^ t : ℝ) - 1) / (2 * (k : ℝ))) *
      (I.db.length : ℝ) < 1) :
    sharpPartialMatch I =
      I.queries.map fun u =>
        (aggregatedPartialMatchEval t ℓ (aggregatedKrawtchoukCoeff d t k ℓ)
            (fun r : Fin d => u.getD r.val .star)
            (I.db.map fun x => fun r : Fin d => x.getD r.val false)).val /
          (poweringMasks (t * d) k).length := by
  unfold sharpPartialMatch
  refine List.map_congr_left fun u hu => ?_
  have hu_le : u.length ≤ d :=
    ((Turing.MultiTapeTM.le_listMax (f := List.length) hu).trans (le_max_right _ _)).trans hd
  have hrec := aggregatedPartialMatchEval_div_eq_matchCount (d := d) (t := t) (k := k) (ℓ := ℓ) hk
    (fun r : Fin d => u.getD r.val .star)
    (I.db.map fun x => fun r : Fin d => x.getD r.val false)
    (by simpa only [List.length_map] using hmod)
    (by simpa only [List.length_map] using hbound)
  rw [hrec, List.filter_map, List.length_map, List.countP_eq_length_filter]
  congr 1
  refine List.filter_congr fun x _ => ?_
  dsimp only [Function.comp_apply]
  simp only [decide_eq_decide]
  exact matchesWildcard_iff_fin hu_le

end Cslib.Algorithms.WordRAM.OrthogonalVectors
