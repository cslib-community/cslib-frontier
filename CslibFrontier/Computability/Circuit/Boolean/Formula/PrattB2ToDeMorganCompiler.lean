/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.B2Equivalence
public import CslibFrontier.Foundations.BooleanAnalysis.Monotone
public import CslibFrontier.Foundations.Combinatorics.AffineDisperser.Basic
public import CslibFrontier.Foundations.Combinatorics.AffineDisperser.Li.SumsetExtractor
public import CslibFrontier.Foundations.Data.BitString.AffineSubspace
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.RandomRestriction
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Boolean.Formula.B2Core
import CslibFrontier.Computability.Communication.XorPeriodAndMuxSensitivityKRW
import CslibFrontier.Probability.MinEntropy.ChainRule
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pratt's Constant-1 `B₂ → De Morgan` Compiler and Basis-Shrinkage Dichotomy

This module formalizes three self-contained basis-comparison and shrinkage theorems for Boolean
formulas over the full binary basis `B₂` (`Cslib.Circuits.fullSignature 2 Bool`,
`Cslib.Circuits.fullInterpretation`), upgrading the coarse exponent-`8` translation
`formulaSize_le_two_pow_eight_mul_clog_b2` in `B2Equivalence.lean` and delineating the exact
coordinate- vs. affine-restriction behavior of `B₂` formulas:

1. **Pratt's exact constant-`1` `B₂ → De Morgan` compiler** (Pratt, FOCS 1975): a computable
   compiler `prattB2ToDeMorgan` preserving semantics (`eval_prattB2ToDeMorgan`) and satisfying
   `((prattB2ToDeMorgan F).leafSize : ℝ) ≤ (F.leafSize : ℝ) ^ Real.logb 3 10`
   (`leafSize_prattB2ToDeMorgan_le_rpow`), its exact `3 ^ k ↦ 10 ^ k` integer recurrence bound
   (`leafSize_prattB2ToDeMorgan_le_pow_ten`), the function-level simulation
   `(formulaSize f : ℝ) ≤ (b2FormulaSize f : ℝ) ^ Real.logb 3 10`
   (`formulaSize_le_b2FormulaSize_rpow_logb_three_ten`), and exact tightness on `parity 3`
   (`formulaSize_parity_three_eq_b2FormulaSize_rpow`).
2. **Binary (`B₂`) case of the Chockler–Zwick coordinate-restriction dichotomy** (Chockler and
   Zwick, 2001): exact 14-vs-2 characterization of unate binary operations via `BitString.IsUnate`
   (`isUnate_fin2_iff_not_xor_xnor`, `card_isUnate_fin2`), a computable zero-leaf-blowup compiler
   `unateB2ToDeMorgan` for unate `B₂` formulas (`eval_unateB2ToDeMorgan`,
   `leafSize_unateB2ToDeMorgan_le`, `formulaSize_le_leafSize_of_allUnateB2`), and the exact `R_p`
   expected-size bound pinning `Γ_{B₂} = 1` on `parity n` (`b2FormulaSize_parity_comp_fill`,
   `rpExpect_b2FormulaSize_le`, `rpExpect_b2FormulaSize_parity_eq`).
3. **Greedy `L < 2n` affine-twig base case** (the base regime of Seto and Tamaki, 2013, not their
   full `c · n` `#SAT`/shrinkage theorem): every `B₂` formula `F` on `n` bits is constant on a
   nonempty `𝔽₂`-affine subspace of dimension at least `n - (F.leafSize + 1) / 2`
   (`exists_monochromatic_injective_affine_of_b2Formula`,
   `exists_monochromatic_affineSubspace_of_b2Formula`), yielding the `2 * (n - d) + 1` `B₂`
   formula lower bound for `(n, d)`-affine dispersers
   (`two_mul_sub_add_one_le_b2FormulaSize_of_isAffineDisperser`) and tightness of the greedy
   affine-twig codimension `(L + 1) / 2` bound at `L = 2 * m` on
   `AffineDisperser.Li.splitDotProduct (2 * m)` (`b2FormulaSize_splitDotProduct_even_le`,
   `isAffineDisperser_splitDotProduct_even`).

## Main definitions

* `Cslib.Circuits.Boolean.prattB2ToDeMorgan`: computable Pratt centroid-and-gadget compiler from
  `B₂` formulas to De Morgan formulas.
* `Cslib.Circuits.Boolean.AllUnateB2`, `Cslib.Circuits.Boolean.unateB2ToDeMorgan`: unate `B₂`
  formula predicate (via `Cslib.BitString.IsUnate`) and zero-leaf-blowup De Morgan compilation.
* `Cslib.Circuits.Boolean.b2Restrict`: partial-assignment restriction of a `B₂` formula.

## Main results

* `Cslib.Circuits.Boolean.eval_prattB2ToDeMorgan`,
  `Cslib.Circuits.Boolean.leafSize_prattB2ToDeMorgan_eq_zero`,
  `Cslib.Circuits.Boolean.leafSize_prattB2ToDeMorgan_le_rpow`,
  `Cslib.Circuits.Boolean.leafSize_prattB2ToDeMorgan_le_pow_ten`: semantic correctness and
  constant-`1` `L ^ (log₃ 10)` leaf-size bound for `prattB2ToDeMorgan`.
* `Cslib.Circuits.Boolean.formulaSize_le_b2FormulaSize_rpow_logb_three_ten`,
  `Cslib.Circuits.Boolean.formulaSize_parity_three_eq_b2FormulaSize_rpow`: sharp Pratt basis
  simulation and equality witness at `parity 3`.
* `Cslib.Circuits.Boolean.isUnate_fin2_iff_not_xor_xnor`,
  `Cslib.Circuits.Boolean.card_isUnate_fin2`,
  `Cslib.Circuits.Boolean.eval_unateB2ToDeMorgan`,
  `Cslib.Circuits.Boolean.leafSize_unateB2ToDeMorgan_le`,
  `Cslib.Circuits.Boolean.formulaSize_le_leafSize_of_allUnateB2`: binary (`B₂`) Chockler–Zwick
  14-vs-2 unate classification and zero-blowup compilation.
* `Cslib.Circuits.Boolean.eval_b2Restrict`, `Cslib.Circuits.Boolean.leafSize_b2Restrict`,
  `Cslib.Circuits.Boolean.b2FormulaSize_parity_comp_fill`,
  `Cslib.Circuits.Boolean.rpExpect_b2FormulaSize_le`,
  `Cslib.Circuits.Boolean.rpExpect_b2FormulaSize_parity_eq`: exact `Γ_{B₂} = 1` shrinkage under
  `R_p`.
* `Cslib.Circuits.Boolean.exists_monochromatic_injective_affine_of_b2Formula`,
  `Cslib.Circuits.Boolean.exists_monochromatic_affineSubspace_of_b2Formula`,
  `Cslib.Circuits.Boolean.two_mul_sub_add_one_le_b2FormulaSize_of_isAffineDisperser`,
  `Cslib.Circuits.Boolean.b2FormulaSize_splitDotProduct_even_le`,
  `Cslib.Circuits.Boolean.isAffineDisperser_splitDotProduct_even`: greedy `L < 2n` affine-twig
  monochromatic subspace bound, disperser lower bound, and `splitDotProduct` tightness.

## References

* V. R. Pratt, *The effect of basis on size of Boolean expressions*, 16th Annual Symposium on
  Foundations of Computer Science (FOCS 1975), pp. 119–121 (internal section locators unverified
  offline).
* H. Chockler and U. Zwick, *Which bases admit non-trivial shrinkage of formulae?*, Computational
  Complexity 10(1):28–40, 2001 (internal section locators unverified offline).
* K. Seto and S. Tamaki, *A satisfiability algorithm and average-case hardness for formulas over
  the full binary basis*, Computational Complexity 22(2):245–274, 2013 (internal section locators
  unverified offline).
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [V. M. Khrapchenko, *Complexity of the realization of a linear function in the class of
  Π-circuits*][Khrapchenko1971]
* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Finset

variable {n : ℕ}

/-! ### Section 1: Computable Pratt `B₂ → De Morgan` compiler and `L ^ (log₃ 10)` bound -/

/-! #### Pratt `log₃ 10` convexity arithmetic -/

private theorem rpow_le_convex_endpoints {α a b x : ℝ} (hα : 1 ≤ α) (ha : 0 ≤ a)
    (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    x ^ α ≤ ((b - x) / (b - a)) * a ^ α + ((x - a) / (b - a)) * b ^ α := by
  have hden : 0 < b - a := sub_pos.mpr hab
  have hconv := convexOn_rpow hα
  have h1 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hxb) hden.le
  have h2 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hax) hden.le
  have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hden.ne']; ring
  have hcomb : ((b - x) / (b - a)) • a + ((x - a) / (b - a)) • b = x := by
    simp only [smul_eq_mul]
    field_simp [hden.ne']
    ring
  have hb0 : 0 ≤ b := ha.trans hab.le
  have hle := hconv.2 ha hb0 h1 h2 hsum
  rw [hcomb] at hle
  simpa only [smul_eq_mul] using hle

private theorem logb_three_ten_gt_two : (2 : ℝ) < Real.logb 3 10 := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
  norm_num

private theorem fortyFour_div_twentyOne_le_logb_three_ten :
    (44 : ℝ) / 21 ≤ Real.logb 3 10 := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
  have hpow : ((3 : ℝ) ^ ((44 : ℝ) / 21)) ^ (21 : ℕ) ≤ (10 : ℝ) ^ (21 : ℕ) := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
    have h44 : (44 : ℝ) / 21 * (21 : ℕ) = (44 : ℕ) := by norm_num
    rw [h44, Real.rpow_natCast]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num : (21 : ℕ) ≠ 0) (by norm_num) hpow

private theorem rpow_logb_three_ten_le_of_pow_twentyOne {x u : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hu0 : 0 ≤ u) (hpow : x ^ (44 : ℕ) ≤ u ^ (21 : ℕ)) :
    x ^ Real.logb 3 10 ≤ u := by
  have h1 : x ^ Real.logb 3 10 ≤ x ^ ((44 : ℝ) / 21) :=
    Real.rpow_le_rpow_of_exponent_ge hx0 hx1 fortyFour_div_twentyOne_le_logb_three_ten
  refine h1.trans (le_of_pow_le_pow_left₀ (by norm_num : (21 : ℕ) ≠ 0) hu0 ?_)
  rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0.le]
  have h44 : (44 : ℝ) / 21 * (21 : ℕ) = (44 : ℕ) := by norm_num
  rw [h44, Real.rpow_natCast]
  exact hpow

private theorem rpow_logb_three_ten_five_div_thirteen :
    ((5 : ℝ) / 13) ^ Real.logb 3 10 ≤ 1351 / 10000 :=
  rpow_logb_three_ten_le_of_pow_twentyOne (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem rpow_logb_three_ten_eight_div_thirteen :
    ((8 : ℝ) / 13) ^ Real.logb 3 10 ≤ 3616 / 10000 :=
  rpow_logb_three_ten_le_of_pow_twentyOne (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem rpow_logb_three_ten_three_div_thirteen :
    ((3 : ℝ) / 13) ^ Real.logb 3 10 ≤ 464 / 10000 :=
  rpow_logb_three_ten_le_of_pow_twentyOne (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem rpow_logb_three_ten_one_div_three :
    ((1 : ℝ) / 3) ^ Real.logb 3 10 = 1 / 10 := by
  rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
    (by norm_num), one_div]

private theorem pratt_shannon_bound {L x : ℝ} (hL : 0 < L) (hx1 : 5 * L ≤ 13 * x)
    (hx2 : 2 * x ≤ L) :
    2 * x ^ Real.logb 3 10 + 2 * (L - x) ^ Real.logb 3 10 ≤ L ^ Real.logb 3 10 := by
  set α := Real.logb 3 10
  have hα2 : 2 < α := logb_three_ten_gt_two
  have hα1 : 1 ≤ α := by linarith
  set t := x / L
  have ht1 : (5 : ℝ) / 13 ≤ t := by rw [div_le_div_iff₀ (by norm_num) hL]; linarith
  have ht2 : t ≤ 1 / 2 := by rw [div_le_div_iff₀ hL (by norm_num)]; linarith
  have hx_eq : x = t * L := (div_mul_cancel₀ x hL.ne').symm
  have hLx_eq : L - x = (1 - t) * L := by rw [hx_eq]; ring
  rw [hLx_eq, hx_eq, Real.mul_rpow (by linarith) hL.le, Real.mul_rpow (by linarith) hL.le]
  have hunit : 2 * t ^ α + 2 * (1 - t) ^ α ≤ 1 := by
    have ht_le := rpow_le_convex_endpoints hα1 (by norm_num : (0 : ℝ) ≤ 5 / 13)
      (by norm_num) ht1 ht2
    have h1t_le := rpow_le_convex_endpoints hα1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) (by linarith : (1 : ℝ) / 2 ≤ 1 - t) (by linarith : 1 - t ≤ 8 / 13)
    have hhalf : ((1 : ℝ) / 2) ^ α ≤ 1 / 4 :=
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα2.le).trans
        (by norm_num)
    have h5 : ((5 : ℝ) / 13) ^ α ≤ 1351 / 10000 := rpow_logb_three_ten_five_div_thirteen
    have h8 : ((8 : ℝ) / 13) ^ α ≤ 3616 / 10000 := rpow_logb_three_ten_eight_div_thirteen
    have hcoef1 : 0 ≤ (1 / 2 - t) / (1 / 2 - 5 / 13) := by apply div_nonneg <;> linarith
    have hcoef2 : 0 ≤ (t - 5 / 13) / (1 / 2 - 5 / 13) := by apply div_nonneg <;> linarith
    have hnorm : ((8 : ℝ) / 13 - (1 - t)) / (8 / 13 - 1 / 2) =
        (t - 5 / 13) / (1 / 2 - 5 / 13) := by ring
    have hnorm2 : ((1 - t) - 1 / 2) / (8 / 13 - 1 / 2) =
        (1 / 2 - t) / (1 / 2 - 5 / 13) := by ring
    rw [hnorm, hnorm2] at h1t_le
    set c1 := (1 / 2 - t) / (1 / 2 - 5 / 13)
    set c2 := (t - 5 / 13) / (1 / 2 - 5 / 13)
    have hcsum : c1 + c2 = 1 := by simp only [c1, c2]; ring
    have hb1 : c1 * ((5 : ℝ) / 13) ^ α ≤ c1 * (1351 / 10000) := mul_le_mul_of_nonneg_left h5 hcoef1
    have hb2 : c1 * ((8 : ℝ) / 13) ^ α ≤ c1 * (3616 / 10000) := mul_le_mul_of_nonneg_left h8 hcoef1
    have hb3 : c2 * ((1 : ℝ) / 2) ^ α ≤ c2 * (1 / 4) := mul_le_mul_of_nonneg_left hhalf hcoef2
    linarith
  have hpow : 0 ≤ L ^ α := Real.rpow_nonneg hL.le α
  nlinarith

private theorem pratt_gadget_bound {L x y z : ℝ} (hL : 0 < L) (hxyz : x + y + z = L)
    (hz0 : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (hx : 13 * x ≤ 5 * L) :
    2 * x ^ Real.logb 3 10 + 4 * y ^ Real.logb 3 10 + 4 * z ^ Real.logb 3 10 ≤
      L ^ Real.logb 3 10 := by
  set α := Real.logb 3 10
  have hα1 : 1 ≤ α := by linarith [logb_three_ten_gt_two]
  set tx := x / L
  set ty := y / L
  set tz := z / L
  have htsum : tx + ty + tz = 1 := by
    simp only [tx, ty, tz]; rw [← add_div, ← add_div, hxyz, div_self hL.ne']
  have htz0 : 0 ≤ tz := div_nonneg hz0 hL.le
  have htzy : tz ≤ ty := div_le_div_of_nonneg_right hzy hL.le
  have htyx : ty ≤ tx := div_le_div_of_nonneg_right hyx hL.le
  have htx1 : (1 : ℝ) / 3 ≤ tx := by linarith
  have htx2 : tx ≤ 5 / 13 := by rw [div_le_div_iff₀ hL (by norm_num)]; linarith
  have hyz_le : ty ^ α + tz ^ α ≤ tx ^ α + (1 - 2 * tx) ^ α := by
    have h12tx0 : 0 ≤ 1 - 2 * tx := by linarith
    have h12ty : 1 - 2 * tx ≤ ty := by linarith
    have h12tz : 1 - 2 * tx ≤ tz := by linarith
    by_cases hxeq : 1 - 2 * tx = tx
    · have hty : ty = tx := by linarith
      have htz : tz = tx := by linarith
      rw [hty, htz, hxeq]
    · have hlt : 1 - 2 * tx < tx := lt_of_le_of_ne (by linarith) hxeq
      have hden : tx - (1 - 2 * tx) ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have hyc := rpow_le_convex_endpoints hα1 h12tx0 hlt h12ty htyx
      have hzc := rpow_le_convex_endpoints hα1 h12tx0 hlt h12tz (htzy.trans htyx)
      have hsum1 : (tx - ty) / (tx - (1 - 2 * tx)) + (tx - tz) / (tx - (1 - 2 * tx)) = 1 := by
        rw [← add_div, div_eq_one_iff_eq hden]; linarith
      have hsum2 : (ty - (1 - 2 * tx)) / (tx - (1 - 2 * tx)) +
          (tz - (1 - 2 * tx)) / (tx - (1 - 2 * tx)) = 1 := by
        rw [← add_div, div_eq_one_iff_eq hden]; linarith
      calc ty ^ α + tz ^ α
          ≤ ((tx - ty) / (tx - (1 - 2 * tx)) * (1 - 2 * tx) ^ α +
              (ty - (1 - 2 * tx)) / (tx - (1 - 2 * tx)) * tx ^ α) +
            ((tx - tz) / (tx - (1 - 2 * tx)) * (1 - 2 * tx) ^ α +
              (tz - (1 - 2 * tx)) / (tx - (1 - 2 * tx)) * tx ^ α) := add_le_add hyc hzc
        _ = ((tx - ty) / (tx - (1 - 2 * tx)) + (tx - tz) / (tx - (1 - 2 * tx))) *
              (1 - 2 * tx) ^ α +
            ((ty - (1 - 2 * tx)) / (tx - (1 - 2 * tx)) +
              (tz - (1 - 2 * tx)) / (tx - (1 - 2 * tx))) * tx ^ α := by ring
        _ = tx ^ α + (1 - 2 * tx) ^ α := by rw [hsum1, hsum2]; ring
  have hunit : 6 * tx ^ α + 4 * (1 - 2 * tx) ^ α ≤ 1 := by
    have hxc := rpow_le_convex_endpoints hα1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num) htx1 htx2
    have h2xc := rpow_le_convex_endpoints hα1 (by norm_num : (0 : ℝ) ≤ 3 / 13)
      (by norm_num) (by linarith : (3 : ℝ) / 13 ≤ 1 - 2 * tx)
      (by linarith : 1 - 2 * tx ≤ 1 / 3)
    have h3 : ((1 : ℝ) / 3) ^ α = 1 / 10 := rpow_logb_three_ten_one_div_three
    have h5 : ((5 : ℝ) / 13) ^ α ≤ 1351 / 10000 := rpow_logb_three_ten_five_div_thirteen
    have h313 : ((3 : ℝ) / 13) ^ α ≤ 464 / 10000 := rpow_logb_three_ten_three_div_thirteen
    have hc1 : 0 ≤ (5 / 13 - tx) / (5 / 13 - 1 / 3) := by apply div_nonneg <;> linarith
    have hc2 : 0 ≤ (tx - 1 / 3) / (5 / 13 - 1 / 3) := by apply div_nonneg <;> linarith
    have hn1 : ((1 : ℝ) / 3 - (1 - 2 * tx)) / (1 / 3 - 3 / 13) =
        (tx - 1 / 3) / (5 / 13 - 1 / 3) := by ring
    have hn2 : ((1 - 2 * tx) - 3 / 13) / (1 / 3 - 3 / 13) =
        (5 / 13 - tx) / (5 / 13 - 1 / 3) := by ring
    rw [hn1, hn2] at h2xc
    rw [h3] at hxc h2xc
    set c1 := (5 / 13 - tx) / (5 / 13 - 1 / 3)
    set c2 := (tx - 1 / 3) / (5 / 13 - 1 / 3)
    have hcsum : c1 + c2 = 1 := by simp only [c1, c2]; ring
    have hb1 : c2 * ((5 : ℝ) / 13) ^ α ≤ c2 * (1351 / 10000) := mul_le_mul_of_nonneg_left h5 hc2
    have hb2 : c2 * ((3 : ℝ) / 13) ^ α ≤ c2 * (464 / 10000) := mul_le_mul_of_nonneg_left h313 hc2
    linarith
  have hx_eq : x = tx * L := (div_mul_cancel₀ x hL.ne').symm
  have hy_eq : y = ty * L := (div_mul_cancel₀ y hL.ne').symm
  have hz_eq : z = tz * L := (div_mul_cancel₀ z hL.ne').symm
  rw [hx_eq, hy_eq, hz_eq, Real.mul_rpow (by linarith) hL.le, Real.mul_rpow (by linarith) hL.le,
    Real.mul_rpow htz0 hL.le]
  have hpow : 0 ≤ L ^ α := Real.rpow_nonneg hL.le α
  nlinarith

private theorem pratt_gadget_bound_unsorted {L a b c : ℝ} (hL : 0 < L) (habc : a + b + c = L)
    (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hba : b ≤ a) (hca : c ≤ a)
    (ha : 13 * a ≤ 5 * L) :
    2 * a ^ Real.logb 3 10 + 4 * b ^ Real.logb 3 10 + 4 * c ^ Real.logb 3 10 ≤
      L ^ Real.logb 3 10 := by
  by_cases hcb : c ≤ b
  · exact pratt_gadget_bound hL habc hc0 hcb hba ha
  · have hbc : b ≤ c := le_of_not_ge hcb
    have h := pratt_gadget_bound hL (by linarith : a + c + b = L) hb0 hbc hca ha
    linarith

/-! #### Computable Pratt centroid-and-gadget compiler -/

private def prattCoreAux : B2Core n → Formula signature n
  | .leaf i neg => if neg then (Formula.input i).not else Formula.input i
  | .node op l r =>
    let cur : B2Core n := .node op l r
    let L := cur.leafSize
    have hL2 : 2 ≤ L := by
      have hl := l.one_le_leafSize; have hr := r.one_le_leafSize
      simp only [L, cur, B2Core.leafSize]; omega
    have hsp := findCentroid_spec hL2 [] cur (by omega)
    let sp := findCentroid L [] cur
    let a := sp.left.leafSize
    let b := sp.right.leafSize
    let c := framesLeafSize sp.frames
    have ha1 : 1 ≤ a := sp.left.one_le_leafSize
    have hb1 : 1 ≤ b := sp.right.one_le_leafSize
    have hsum : c + a + b = L := by simpa [c, a, b, sp, framesLeafSize] using hsp.1
    have h2a : 2 * a ≤ L := hsp.2.1
    have h2b : 2 * b ≤ L := hsp.2.2.1
    have h2ab : L < 2 * (a + b) := hsp.2.2.2.1
    have ha_lt : sp.left.leafSize < cur.leafSize := by omega
    have hb_lt : sp.right.leafSize < cur.leafSize := by omega
    let compilePlug (frames : List (B2Frame n)) (k : Bool) (hlt : framesLeafSize frames < L) :
        Formula signature n :=
      match hres : plugFrames frames (.inl k) with
      | .inl val => Formula.const val
      | .inr sub =>
        have hsub : sub.leafSize < cur.leafSize := by
          have hle := resLeafSize_plugFrames_inl_le frames k
          rw [hres, resLeafSize] at hle; omega
        prattCoreAux sub
    if 5 * L ≤ 13 * max a (max b c) then
      if hA : b ≤ a ∧ c ≤ a then
        let framesA := ⟨false, sp.op, sp.right⟩ :: sp.frames
        have hfa : framesLeafSize framesA < L := by simp only [framesA, framesLeafSize]; omega
        dmMux (prattCoreAux sp.left) (compilePlug framesA true hfa) (compilePlug framesA false hfa)
      else if hB : a ≤ b ∧ c ≤ b then
        let framesB := ⟨true, sp.op, sp.left⟩ :: sp.frames
        have hfb : framesLeafSize framesB < L := by simp only [framesB, framesLeafSize]; omega
        dmMux (prattCoreAux sp.right) (compilePlug framesB true hfb) (compilePlug framesB false hfb)
      else
        have hc_pos : 1 ≤ c := by omega
        have hfc : framesLeafSize sp.frames < L := by omega
        have hnode : (B2Core.node sp.op sp.left sp.right).leafSize < cur.leafSize := by
          simp only [B2Core.leafSize]; omega
        dmMux (prattCoreAux (.node sp.op sp.left sp.right))
          (compilePlug sp.frames true hfc) (compilePlug sp.frames false hfc)
    else
      have hfc : framesLeafSize sp.frames < L := by omega
      let u := prattCoreAux sp.left
      let v := prattCoreAux sp.right
      let w1 := compilePlug sp.frames true hfc
      let w0 := compilePlug sp.frames false hfc
      if b ≤ a ∧ c ≤ a then
        dmMux u
          (dmMux (dmPost v (sp.op ![true, false]) (sp.op ![true, true])) w1 w0)
          (dmMux (dmPost v (sp.op ![false, false]) (sp.op ![false, true])) w1 w0)
      else if a ≤ b ∧ c ≤ b then
        dmMux v
          (dmMux (dmPost u (sp.op ![false, true]) (sp.op ![true, true])) w1 w0)
          (dmMux (dmPost u (sp.op ![false, false]) (sp.op ![true, false])) w1 w0)
      else
        let opDM := dmMux u
          (dmPost v (sp.op ![true, false]) (sp.op ![true, true]))
          (dmPost v (sp.op ![false, false]) (sp.op ![false, true]))
        dmMux opDM w1 w0
termination_by t => t.leafSize
decreasing_by
  all_goals first | exact hsub | exact ha_lt | exact hb_lt | exact hnode

private theorem dmMux_leafSize_rpow_le {L s : ℕ} {sel t f : Formula signature n}
    (hLpos : 0 < (L : ℝ)) (hs1 : 5 * L ≤ 13 * s) (hs2 : 2 * s ≤ L)
    (hsel : (sel.leafSize : ℝ) ≤ (s : ℝ) ^ Real.logb 3 10)
    (ht : (t.leafSize : ℝ) ≤ ((L - s : ℕ) : ℝ) ^ Real.logb 3 10)
    (hf : (f.leafSize : ℝ) ≤ ((L - s : ℕ) : ℝ) ^ Real.logb 3 10) :
    ((dmMux sel t f).leafSize : ℝ) ≤ (L : ℝ) ^ Real.logb 3 10 := by
  have hsL : s ≤ L := by omega
  have hsub : ((L - s : ℕ) : ℝ) = (L : ℝ) - (s : ℝ) := Nat.cast_sub hsL
  rw [hsub] at ht hf
  have h5 : 5 * (L : ℝ) ≤ 13 * (s : ℝ) := by exact_mod_cast hs1
  have h2 : 2 * (s : ℝ) ≤ (L : ℝ) := by exact_mod_cast hs2
  rw [leafSize_dmMux]
  cast_linarith [pratt_shannon_bound hLpos h5 h2]

private theorem eval_dmMux_split_left {u v w1 w0 : Formula signature n}
    {op : (Fin 2 → Bool) → Bool} {x : BitString n} {a b r1 r0 : Bool}
    (hu : u.eval interpretation x = a) (hv : v.eval interpretation x = b)
    (h1 : w1.eval interpretation x = r1) (h0 : w0.eval interpretation x = r0) :
    (dmMux u (dmMux (dmPost v (op ![true, false]) (op ![true, true])) w1 w0)
      (dmMux (dmPost v (op ![false, false]) (op ![false, true])) w1 w0)).eval interpretation x =
      if op ![a, b] then r1 else r0 := by
  rw [eval_dmMux, eval_dmMux, eval_dmMux, eval_dmPost, eval_dmPost, hu, hv, h1, h0]
  cases a <;> cases b <;> simp

private theorem eval_dmMux_split_right {u v w1 w0 : Formula signature n}
    {op : (Fin 2 → Bool) → Bool} {x : BitString n} {a b r1 r0 : Bool}
    (hu : u.eval interpretation x = a) (hv : v.eval interpretation x = b)
    (h1 : w1.eval interpretation x = r1) (h0 : w0.eval interpretation x = r0) :
    (dmMux v (dmMux (dmPost u (op ![false, true]) (op ![true, true])) w1 w0)
      (dmMux (dmPost u (op ![false, false]) (op ![true, false])) w1 w0)).eval interpretation x =
      if op ![a, b] then r1 else r0 := by
  rw [eval_dmMux, eval_dmMux, eval_dmMux, eval_dmPost, eval_dmPost, hu, hv, h1, h0]
  cases a <;> cases b <;> simp

private theorem eval_dmMux_outer {u v w1 w0 : Formula signature n}
    {op : (Fin 2 → Bool) → Bool} {x : BitString n} {a b r1 r0 : Bool}
    (hu : u.eval interpretation x = a) (hv : v.eval interpretation x = b)
    (h1 : w1.eval interpretation x = r1) (h0 : w0.eval interpretation x = r0) :
    (dmMux (dmMux u (dmPost v (op ![true, false]) (op ![true, true]))
      (dmPost v (op ![false, false]) (op ![false, true]))) w1 w0).eval interpretation x =
      if op ![a, b] then r1 else r0 := by
  rw [eval_dmMux, eval_dmMux, eval_dmPost, eval_dmPost, hu, hv, h1, h0]
  cases a <;> cases b <;> simp

private theorem dmMux_split_gadget_rpow_le {L a b c : ℕ}
    {sel sub w1 w0 : Formula signature n} {t0 t1 f0 f1 : Bool}
    (hLpos : 0 < (L : ℝ)) (hsum : a + b + c = L) (hba : b ≤ a) (hca : c ≤ a) (ha5 : 13 * a ≤ 5 * L)
    (hsel : (sel.leafSize : ℝ) ≤ (a : ℝ) ^ Real.logb 3 10)
    (hsub : (sub.leafSize : ℝ) ≤ (b : ℝ) ^ Real.logb 3 10)
    (hw1 : (w1.leafSize : ℝ) ≤ (c : ℝ) ^ Real.logb 3 10)
    (hw0 : (w0.leafSize : ℝ) ≤ (c : ℝ) ^ Real.logb 3 10) :
    ((dmMux sel (dmMux (dmPost sub t0 t1) w1 w0)
      (dmMux (dmPost sub f0 f1) w1 w0)).leafSize : ℝ) ≤ (L : ℝ) ^ Real.logb 3 10 := by
  have hp1 := leafSize_dmPost_le sub t0 t1
  have hp0 := leafSize_dmPost_le sub f0 f1
  have hszR : ((dmMux sel (dmMux (dmPost sub t0 t1) w1 w0)
      (dmMux (dmPost sub f0 f1) w1 w0)).leafSize : ℝ) ≤
      2 * (sel.leafSize : ℝ) + 4 * (sub.leafSize : ℝ) +
        2 * (w1.leafSize : ℝ) + 2 * (w0.leafSize : ℝ) := by
    exact_mod_cast (show _ ≤ _ by simp only [leafSize_dmMux]; omega)
  have hbd := pratt_gadget_bound_unsorted hLpos (by exact_mod_cast hsum) (Nat.cast_nonneg b)
    (Nat.cast_nonneg c) (Nat.cast_le.mpr hba) (Nat.cast_le.mpr hca) (by exact_mod_cast ha5)
  linarith

private theorem dmMux_outer_gadget_rpow_le {L a b c : ℕ}
    {u v w1 w0 : Formula signature n} {t0 t1 f0 f1 : Bool}
    (hLpos : 0 < (L : ℝ)) (hsum : c + a + b = L) (hac : a ≤ c) (hbc : b ≤ c) (hc5 : 13 * c ≤ 5 * L)
    (hu : (u.leafSize : ℝ) ≤ (a : ℝ) ^ Real.logb 3 10)
    (hv : (v.leafSize : ℝ) ≤ (b : ℝ) ^ Real.logb 3 10)
    (hw1 : (w1.leafSize : ℝ) ≤ (c : ℝ) ^ Real.logb 3 10)
    (hw0 : (w0.leafSize : ℝ) ≤ (c : ℝ) ^ Real.logb 3 10) :
    ((dmMux (dmMux u (dmPost v t0 t1) (dmPost v f0 f1)) w1 w0).leafSize : ℝ) ≤
      (L : ℝ) ^ Real.logb 3 10 := by
  have hp1 := leafSize_dmPost_le v t0 t1
  have hp0 := leafSize_dmPost_le v f0 f1
  have hszR : ((dmMux (dmMux u (dmPost v t0 t1) (dmPost v f0 f1)) w1 w0).leafSize : ℝ) ≤
      4 * (u.leafSize : ℝ) + 4 * (v.leafSize : ℝ) + (w1.leafSize : ℝ) + (w0.leafSize : ℝ) := by
    exact_mod_cast (show _ ≤ _ by simp only [leafSize_dmMux]; omega)
  have hbd := pratt_gadget_bound_unsorted hLpos (by exact_mod_cast hsum) (Nat.cast_nonneg a)
    (Nat.cast_nonneg b) (Nat.cast_le.mpr hac) (Nat.cast_le.mpr hbc) (by exact_mod_cast hc5)
  linarith

private theorem prattCoreAux_spec (t : B2Core n) :
    (∀ x : BitString n, (prattCoreAux t).eval interpretation x = t.eval x) ∧
    ((prattCoreAux t).leafSize : ℝ) ≤ (t.leafSize : ℝ) ^ Real.logb 3 10 := by
  suffices h : ∀ m (t : B2Core n), t.leafSize = m →
      (∀ x : BitString n, (prattCoreAux t).eval interpretation x = t.eval x) ∧
      ((prattCoreAux t).leafSize : ℝ) ≤ (t.leafSize : ℝ) ^ Real.logb 3 10 from
    h t.leafSize t rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t hm
    cases t with
    | leaf i neg =>
      rw [prattCoreAux]
      constructor
      · intro x; cases neg <;> simp [B2Core.eval]
      · cases neg <;> simp [B2Core.leafSize]
    | node op l r =>
      set cur : B2Core n := .node op l r
      set L := cur.leafSize
      have hL2 : 2 ≤ L := by
        have hl := l.one_le_leafSize; have hr := r.one_le_leafSize
        simp only [L, cur, B2Core.leafSize]; omega
      have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
      have hα0 : 0 ≤ Real.logb 3 10 := by linarith [logb_three_ten_gt_two]
      have hsp := findCentroid_spec hL2 [] cur (by omega)
      set sp := findCentroid L [] cur
      set a := sp.left.leafSize
      set b := sp.right.leafSize
      set c := framesLeafSize sp.frames
      have ha1 : 1 ≤ a := sp.left.one_le_leafSize
      have hb1 : 1 ≤ b := sp.right.one_le_leafSize
      have hsum : c + a + b = L := by simpa [c, a, b, sp, framesLeafSize] using hsp.1
      have h2a : 2 * a ≤ L := hsp.2.1
      have h2b : 2 * b ≤ L := hsp.2.2.1
      have h2ab : L < 2 * (a + b) := hsp.2.2.2.1
      have hpev : ∀ x, resEval (plugFrames sp.frames (.inr (.node sp.op sp.left sp.right))) x =
          cur.eval x := fun x => hsp.2.2.2.2 x
      have ihSub : ∀ s : B2Core n, s.leafSize < L →
          (∀ x, (prattCoreAux s).eval interpretation x = s.eval x) ∧
          ((prattCoreAux s).leafSize : ℝ) ≤ (s.leafSize : ℝ) ^ Real.logb 3 10 :=
        fun s hs => ih s.leafSize (hm ▸ hs) s rfl
      have hplug : ∀ (frames : List (B2Frame n)) (k : Bool) (hlt : framesLeafSize frames < L),
          let G := match hres : plugFrames frames (.inl k) with
            | .inl val => Formula.const val
            | .inr sub => prattCoreAux sub
          (∀ x, G.eval interpretation x = resEval (plugFrames frames (.inl k)) x) ∧
          (G.leafSize : ℝ) ≤ (framesLeafSize frames : ℝ) ^ Real.logb 3 10 := by
        intro frames k hlt
        dsimp only
        generalize hres : plugFrames frames (.inl k) = res
        cases res with
        | inl val =>
          exact ⟨fun _ => rfl, by simp only [leafSize_const, Nat.cast_zero]; positivity⟩
        | inr sub =>
          have hle : sub.leafSize ≤ framesLeafSize frames := by
            have := resLeafSize_plugFrames_inl_le frames k
            rw [hres, resLeafSize] at this; exact this
          obtain ⟨hev, hsz⟩ := ihSub sub (by omega)
          refine ⟨hev, hsz.trans (Real.rpow_le_rpow (Nat.cast_nonneg _)
            (Nat.cast_le.mpr hle) hα0)⟩
      rw [prattCoreAux]
      dsimp only
      by_cases hsh : 5 * L ≤ 13 * max a (max b c)
      · rw [ite_eq_left hsh]
        have hshannon : ∀ (sub : B2Core n) (frames : List (B2Frame n))
            (hsub_lt : sub.leafSize < L) (hfr_lt : framesLeafSize frames < L)
            (hfr_eq : framesLeafSize frames = L - sub.leafSize)
            (hs1 : 5 * L ≤ 13 * sub.leafSize) (hs2 : 2 * sub.leafSize ≤ L)
            (heq : ∀ x, resEval (plugFrames frames (.inr sub)) x = cur.eval x),
            (∀ x, (dmMux (prattCoreAux sub)
                (match hres : plugFrames frames (.inl true) with
                  | .inl val => Formula.const val | .inr s => prattCoreAux s)
                (match hres : plugFrames frames (.inl false) with
                  | .inl val => Formula.const val | .inr s => prattCoreAux s)).eval
                interpretation x = cur.eval x) ∧
            ((dmMux (prattCoreAux sub)
                (match hres : plugFrames frames (.inl true) with
                  | .inl val => Formula.const val | .inr s => prattCoreAux s)
                (match hres : plugFrames frames (.inl false) with
                  | .inl val => Formula.const val | .inr s => prattCoreAux s)).leafSize : ℝ) ≤
              (L : ℝ) ^ Real.logb 3 10 := by
          intro sub frames hsub_lt hfr_lt hfr_eq hs1 hs2 heq
          obtain ⟨hu, hlu⟩ := ihSub sub hsub_lt
          obtain ⟨h1, hl1⟩ := hplug frames true hfr_lt
          obtain ⟨h0, hl0⟩ := hplug frames false hfr_lt
          rw [hfr_eq] at hl1 hl0
          refine ⟨fun x => ?_, dmMux_leafSize_rpow_le hLpos hs1 hs2 hlu hl1 hl0⟩
          rw [eval_dmMux, hu, h1, h0]
          have hite := resEval_plugFrames_eq_ite frames (.inr sub) x
          simp only [resEval] at hite
          exact hite.symm.trans (heq x)
        by_cases hA : b ≤ a ∧ c ≤ a
        · rw [dite_eq_left hA]
          exact hshannon sp.left (⟨false, sp.op, sp.right⟩ :: sp.frames) (by omega)
            (by simp only [framesLeafSize]; omega) (by simp only [framesLeafSize]; omega)
            (by omega) h2a fun x =>
              (resEval_plugFrames_congr sp.frames
                (by simp only [Bool.false_eq_true, ↓reduceIte, resEval_mkB2Node]; rfl)).trans
                (hpev x)
        · rw [dite_eq_right hA]
          by_cases hB : a ≤ b ∧ c ≤ b
          · rw [dite_eq_left hB]
            exact hshannon sp.right (⟨true, sp.op, sp.left⟩ :: sp.frames) (by omega)
              (by simp only [framesLeafSize]; omega) (by simp only [framesLeafSize]; omega)
              (by omega) h2b fun x =>
                (resEval_plugFrames_congr sp.frames
                  (by simp only [↓reduceIte, resEval_mkB2Node]; rfl)).trans (hpev x)
          · rw [dite_eq_right hB]
            have hfc : framesLeafSize sp.frames < L := by omega
            have hnode : (B2Core.node sp.op sp.left sp.right).leafSize < L := by
              simp only [B2Core.leafSize]; omega
            obtain ⟨hg, hlg⟩ := ihSub (.node sp.op sp.left sp.right) hnode
            obtain ⟨h1, hl1⟩ := hplug sp.frames true hfc
            obtain ⟨h0, hl0⟩ := hplug sp.frames false hfc
            refine ⟨fun x => ?_, ?_⟩
            · rw [eval_dmMux, hg, h1, h0, ← hpev x]
              exact (resEval_plugFrames_eq_ite sp.frames
                (.inr (.node sp.op sp.left sp.right)) x).symm
            · have hng : (B2Core.node sp.op sp.left sp.right).leafSize = L - c := by
                simp only [B2Core.leafSize]; omega
              rw [hng] at hlg
              have hcL : c ≤ L := by omega
              have hsub : ((L - c : ℕ) : ℝ) = (L : ℝ) - (c : ℝ) := Nat.cast_sub hcL
              rw [hsub] at hlg
              rw [leafSize_dmMux]; push_cast
              have h5 : 5 * (L : ℝ) ≤ 13 * (c : ℝ) := by
                exact_mod_cast (show 5 * L ≤ 13 * c by omega)
              have h2 : 2 * (c : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 2 * c ≤ L by omega)
              linarith [pratt_shannon_bound hLpos h5 h2]
      · rw [ite_eq_right hsh]
        have hfc : framesLeafSize sp.frames < L := by omega
        obtain ⟨hu, hlu⟩ := ihSub sp.left (by omega)
        obtain ⟨hv, hlv⟩ := ihSub sp.right (by omega)
        obtain ⟨h1, hl1⟩ := hplug sp.frames true hfc
        obtain ⟨h0, hl0⟩ := hplug sp.frames false hfc
        set w1 := match hres : plugFrames sp.frames (.inl true) with
          | .inl val => Formula.const val
          | .inr sub => prattCoreAux sub
        set w0 := match hres : plugFrames sp.frames (.inl false) with
          | .inl val => Formula.const val
          | .inr sub => prattCoreAux sub
        have hite_node : ∀ x,
            (if sp.op ![sp.left.eval x, sp.right.eval x] then
              resEval (plugFrames sp.frames (.inl true)) x
            else resEval (plugFrames sp.frames (.inl false)) x) = cur.eval x := fun x =>
          (resEval_plugFrames_eq_ite sp.frames
            (.inr (.node sp.op sp.left sp.right)) x).symm.trans (hpev x)
        by_cases hA : b ≤ a ∧ c ≤ a
        · rw [ite_eq_left hA]
          exact ⟨fun x => (eval_dmMux_split_left (hu x) (hv x) (h1 x) (h0 x)).trans (hite_node x),
            dmMux_split_gadget_rpow_le hLpos (by omega) hA.1 hA.2 (by omega) hlu hlv hl1 hl0⟩
        · rw [ite_eq_right hA]
          by_cases hB : a ≤ b ∧ c ≤ b
          · rw [ite_eq_left hB]
            exact ⟨fun x => (eval_dmMux_split_right (hu x) (hv x) (h1 x) (h0 x)).trans
                (hite_node x),
              dmMux_split_gadget_rpow_le hLpos (by omega) hB.1 hB.2 (by omega) hlv hlu hl1 hl0⟩
          · rw [ite_eq_right hB]
            exact ⟨fun x => (eval_dmMux_outer (hu x) (hv x) (h1 x) (h0 x)).trans (hite_node x),
              dmMux_outer_gadget_rpow_le hLpos (by omega) (by omega) (by omega) (by omega)
                hlu hlv hl1 hl0⟩

/-- Computable Pratt centroid-and-gadget compiler translating any full binary basis `B₂` formula
into an equivalent De Morgan formula of leaf size at most `F.leafSize ^ (Real.logb 3 10)`. -/
def prattB2ToDeMorgan (F : Formula (fullSignature 2 Bool) n) : Formula signature n :=
  match toB2Core F with
  | .inl c => Formula.const c
  | .inr t => prattCoreAux t

/-- `prattB2ToDeMorgan F` computes the exact same Boolean function as `F`. -/
theorem eval_prattB2ToDeMorgan (F : Formula (fullSignature 2 Bool) n) (x : BitString n) :
    (prattB2ToDeMorgan F).eval interpretation x = F.eval fullInterpretation x := by
  rw [prattB2ToDeMorgan, ← eval_toB2Core F x]
  cases toB2Core F with
  | inl c => rfl
  | inr t => exact (prattCoreAux_spec t).1 x

/-- A leaf-free `B₂` formula compiles to a leaf-free De Morgan constant formula. -/
theorem leafSize_prattB2ToDeMorgan_eq_zero {F : Formula (fullSignature 2 Bool) n}
    (hF : F.leafSize = 0) : (prattB2ToDeMorgan F).leafSize = 0 := by
  have hle := resLeafSize_toB2Core_le F
  rw [hF] at hle
  rw [prattB2ToDeMorgan]
  cases h : toB2Core F with
  | inl c => simp
  | inr t =>
    rw [h, resLeafSize] at hle
    have := t.one_le_leafSize
    omega

/-- **Pratt's exact constant-`1` leaf-size bound**: compiling `F` via `prattB2ToDeMorgan` produces
a De Morgan formula of leaf size at most `(F.leafSize : ℝ) ^ Real.logb 3 10`. -/
theorem leafSize_prattB2ToDeMorgan_le_rpow (F : Formula (fullSignature 2 Bool) n) :
    ((prattB2ToDeMorgan F).leafSize : ℝ) ≤ (F.leafSize : ℝ) ^ Real.logb 3 10 := by
  have hle := resLeafSize_toB2Core_le F
  have hα0 : 0 ≤ Real.logb 3 10 := by linarith [logb_three_ten_gt_two]
  rw [prattB2ToDeMorgan]
  cases h : toB2Core F with
  | inl c => simp only [leafSize_const, Nat.cast_zero]; positivity
  | inr t =>
    rw [h, resLeafSize] at hle
    exact (prattCoreAux_spec t).2.trans
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) hα0)

/-- Pure-integer `3 ^ k ↦ 10 ^ k` corollary of `leafSize_prattB2ToDeMorgan_le_rpow`. -/
theorem leafSize_prattB2ToDeMorgan_le_pow_ten {k : ℕ} {F : Formula (fullSignature 2 Bool) n}
    (hF : F.leafSize ≤ 3 ^ k) : (prattB2ToDeMorgan F).leafSize ≤ 10 ^ k := by
  have hα0 : 0 ≤ Real.logb 3 10 := by linarith [logb_three_ten_gt_two]
  have hreal : ((prattB2ToDeMorgan F).leafSize : ℝ) ≤ (10 ^ k : ℕ) := by
    calc ((prattB2ToDeMorgan F).leafSize : ℝ)
        ≤ (F.leafSize : ℝ) ^ Real.logb 3 10 := leafSize_prattB2ToDeMorgan_le_rpow F
      _ ≤ ((3 ^ k : ℕ) : ℝ) ^ Real.logb 3 10 :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hF) hα0
      _ = ((3 : ℝ) ^ Real.logb 3 10) ^ k := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (3 : ℝ) k,
            ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_natCast]
      _ = (10 ^ k : ℕ) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Nat.cast_pow,
            Nat.cast_ofNat]
  exact_mod_cast hreal

/-- **Pratt's basis-simulation theorem**: every Boolean function satisfies
`(formulaSize f : ℝ) ≤ (b2FormulaSize f : ℝ) ^ Real.logb 3 10`. -/
theorem formulaSize_le_b2FormulaSize_rpow_logb_three_ten (f : BooleanFunction n) :
    (formulaSize f : ℝ) ≤ (b2FormulaSize f : ℝ) ^ Real.logb 3 10 := by
  obtain ⟨F, hF, hL⟩ := exists_computes_b2_leafSize_eq f
  have hdm : formulaSize f ≤ (prattB2ToDeMorgan F).leafSize :=
    formulaSize_le fun x => (eval_prattB2ToDeMorgan F x).trans (hF x)
  calc (formulaSize f : ℝ)
      ≤ ((prattB2ToDeMorgan F).leafSize : ℝ) := Nat.cast_le.mpr hdm
    _ ≤ (F.leafSize : ℝ) ^ Real.logb 3 10 := leafSize_prattB2ToDeMorgan_le_rpow F
    _ = (b2FormulaSize f : ℝ) ^ Real.logb 3 10 := by rw [hL]

/-- **Sharpness at `L = 3`**: `parity 3` attains Pratt's constant-`1` bound with exact equality
(`10 = 3 ^ Real.logb 3 10`). -/
theorem formulaSize_parity_three_eq_b2FormulaSize_rpow :
    (formulaSize (parity 3) : ℝ) = (b2FormulaSize (parity 3) : ℝ) ^ Real.logb 3 10 := by
  rw [Cslib.Communication.formulaSize_parity_three, b2FormulaSize_parity, Nat.cast_ofNat,
    Nat.cast_ofNat, Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]

/-! ### Section 2: Binary (`B₂`) Chockler–Zwick unate dichotomy and exact `Γ_{B₂} = 1` shrinkage -/

private theorem isUnate_fin2_iff (f : (Fin 2 → Bool) → Bool) :
    IsUnate f ↔
      ((f ![false, false] ≤ f ![true, false] ∧ f ![false, true] ≤ f ![true, true]) ∨
       (f ![true, false] ≤ f ![false, false] ∧ f ![true, true] ≤ f ![false, true])) ∧
      ((f ![false, false] ≤ f ![false, true] ∧ f ![true, false] ≤ f ![true, true]) ∨
       (f ![false, true] ≤ f ![false, false] ∧ f ![true, true] ≤ f ![true, false])) := by
  have hupd0 : ∀ (v : Fin 2 → Bool) (b : Bool), Function.update v 0 b = ![b, v 1] := fun v b => by
    funext i; fin_cases i <;> rfl
  have hupd1 : ∀ (v : Fin 2 → Bool) (b : Bool), Function.update v 1 b = ![v 0, b] := fun v b => by
    funext i; fin_cases i <;> rfl
  have hcoord : ∀ (j : Fin 2) (P : Bool → Prop),
      (∀ x : Fin 2 → Bool, P (x j)) ↔ P false ∧ P true := fun j P =>
    ⟨fun h => ⟨h fun _ => false, h fun _ => true⟩, fun ⟨hf, ht⟩ x => by cases x j <;> assumption⟩
  simp only [IsUnate, IsUnateIn, Fin.forall_fin_two, hupd0, hupd1]
  exact and_congr
    (or_congr (hcoord 1 fun b => f ![false, b] ≤ f ![true, b])
      (hcoord 1 fun b => f ![true, b] ≤ f ![false, b]))
    (or_congr (hcoord 0 fun b => f ![b, false] ≤ f ![b, true])
      (hcoord 0 fun b => f ![b, true] ≤ f ![b, false]))

private def binOpEquivTuple : ((Fin 2 → Bool) → Bool) ≃ Bool × Bool × Bool × Bool where
  toFun f := (f ![false, false], f ![false, true], f ![true, false], f ![true, true])
  invFun t v :=
    match v 0, v 1 with
    | false, false => t.1
    | false, true => t.2.1
    | true, false => t.2.2.1
    | true, true => t.2.2.2
  left_inv f := by
    funext v
    have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [hv]; cases v 0 <;> cases v 1 <;> rfl
  right_inv t := by rcases t with ⟨a, b, c, d⟩; rfl

/-- Exact 14-vs-2 classification of `B₂`: a binary operation is unate (`BitString.IsUnate`) iff it
is neither `XOR` nor `XNOR`. -/
theorem isUnate_fin2_iff_not_xor_xnor (f : (Fin 2 → Bool) → Bool) :
    IsUnate f ↔ (f ≠ fun v => v 0 ^^ v 1) ∧ (f ≠ fun v => !(v 0 ^^ v 1)) := by
  rw [← binOpEquivTuple.injective.ne_iff, ← binOpEquivTuple.injective.ne_iff, isUnate_fin2_iff]
  change _ ↔
    (f ![false, false], f ![false, true], f ![true, false], f ![true, true]) ≠
      (false, true, true, false) ∧
    (f ![false, false], f ![false, true], f ![true, false], f ![true, true]) ≠
      (true, false, false, true)
  cases f ![false, false] <;> cases f ![false, true] <;>
    cases f ![true, false] <;> cases f ![true, true] <;> decide

/-- Exactly `14` of the `16` binary Boolean operations in `B₂` are unate (`BitString.IsUnate`). -/
theorem card_isUnate_fin2 [DecidablePred (IsUnate (ι := Fin 2))] :
    (Finset.univ.filter fun f : (Fin 2 → Bool) → Bool => IsUnate f).card = 14 := by
  have hbij :
      (Finset.univ.filter fun f : (Fin 2 → Bool) → Bool => IsUnate f).card =
      (Finset.univ.filter fun t : Bool × Bool × Bool × Bool =>
        t ≠ (false, true, true, false) ∧ t ≠ (true, false, false, true)).card := by
    refine Finset.card_bij (fun f _ => binOpEquivTuple f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      have hiff := (isUnate_fin2_iff_not_xor_xnor f).mp hf
      rw [← binOpEquivTuple.injective.ne_iff, ← binOpEquivTuple.injective.ne_iff] at hiff
      exact hiff
    · intro _ _ _ _ h; exact binOpEquivTuple.injective h
    · intro t ht
      refine ⟨binOpEquivTuple.symm t, ?_, binOpEquivTuple.apply_symm_apply t⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rw [isUnate_fin2_iff_not_xor_xnor, ← binOpEquivTuple.injective.ne_iff,
        ← binOpEquivTuple.injective.ne_iff, binOpEquivTuple.apply_symm_apply]
      exact ht
  rw [hbij]
  decide

/-- Predicate asserting that every binary gate in a `B₂` formula uses a unate operation. -/
@[expose] def AllUnateB2 : Formula (fullSignature 2 Bool) n → Prop
  | .input _ => True
  | .gate (.con _) _ => True
  | .gate (.fn op) args =>
    IsUnate op ∧ AllUnateB2 (args ⟨0, Nat.zero_lt_two⟩) ∧
      AllUnateB2 (args ⟨1, Nat.one_lt_two⟩)

private def unateGateToDeMorgan (op : (Fin 2 → Bool) → Bool)
    (A B : Formula signature n) : Formula signature n :=
  match op ![false, false], op ![false, true], op ![true, false], op ![true, true] with
  | false, false, false, false => Formula.const false
  | true, true, true, true => Formula.const true
  | false, false, true, true => A
  | true, true, false, false => A.not
  | false, true, false, true => B
  | true, false, true, false => B.not
  | false, false, false, true => A.and B
  | false, false, true, false => A.and B.not
  | false, true, false, false => A.not.and B
  | true, false, false, false => A.not.and B.not
  | false, true, true, true => A.or B
  | true, false, true, true => A.or B.not
  | true, true, false, true => A.not.or B
  | true, true, true, false => A.not.or B.not
  | _, _, _, _ => Formula.const false

private theorem eval_unateGateToDeMorgan {op : (Fin 2 → Bool) → Bool} (hop : IsUnate op)
    (A B : Formula signature n) (x : BitString n) :
    (unateGateToDeMorgan op A B).eval interpretation x =
      op ![A.eval interpretation x, B.eval interpretation x] := by
  rw [isUnate_fin2_iff] at hop
  unfold unateGateToDeMorgan
  cases h00 : op ![false, false] <;> cases h01 : op ![false, true] <;>
    cases h10 : op ![true, false] <;> cases h11 : op ![true, true] <;>
    cases hA : A.eval interpretation x <;> cases hB : B.eval interpretation x <;>
    (simp only [h00, h01, h10, h11] at hop;
     simp only [eval_and, eval_or, eval_not, eval_const, hA, hB, h00, h01, h10, h11]) <;>
    first | rfl | exact absurd hop (by decide)

private theorem leafSize_unateGateToDeMorgan_le (op : (Fin 2 → Bool) → Bool)
    (A B : Formula signature n) :
    (unateGateToDeMorgan op A B).leafSize ≤ A.leafSize + B.leafSize := by
  unfold unateGateToDeMorgan
  cases op ![false, false] <;> cases op ![false, true] <;>
    cases op ![true, false] <;> cases op ![true, true] <;>
    simp only [leafSize_const, leafSize_not, leafSize_and, leafSize_or] <;> omega

/-- Computable zero-leaf-blowup compiler translating unate `B₂` formulas into De Morgan formulas. -/
def unateB2ToDeMorgan : Formula (fullSignature 2 Bool) n → Formula signature n
  | .input i => .input i
  | .gate (.con c) _ => Formula.const c
  | .gate (.fn op) args =>
    unateGateToDeMorgan op (unateB2ToDeMorgan (args ⟨0, Nat.zero_lt_two⟩))
      (unateB2ToDeMorgan (args ⟨1, Nat.one_lt_two⟩))

/-- `unateB2ToDeMorgan` preserves evaluation on every all-unate `B₂` formula. -/
theorem eval_unateB2ToDeMorgan {F : Formula (fullSignature 2 Bool) n} (hF : AllUnateB2 F)
    (x : BitString n) :
    (unateB2ToDeMorgan F).eval interpretation x = F.eval fullInterpretation x := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    cases op with
    | con _ => rfl
    | fn op =>
      obtain ⟨hop, h0, h1⟩ := hF
      rw [unateB2ToDeMorgan, eval_unateGateToDeMorgan hop, ih _ h0, ih _ h1]
      change op ![(args ⟨0, Nat.zero_lt_two⟩).eval fullInterpretation x,
          (args ⟨1, Nat.one_lt_two⟩).eval fullInterpretation x] =
        op fun j => (args j).eval fullInterpretation x
      congr 1; funext j; fin_cases j <;> rfl

/-- `unateB2ToDeMorgan` never increases leaf size. -/
theorem leafSize_unateB2ToDeMorgan_le (F : Formula (fullSignature 2 Bool) n) :
    (unateB2ToDeMorgan F).leafSize ≤ F.leafSize := by
  induction F with
  | input _ => exact le_rfl
  | gate op args ih =>
    cases op with
    | con _ => simp [unateB2ToDeMorgan]
    | fn op =>
      rw [unateB2ToDeMorgan, leafSize_b2Fn_gate]
      exact (leafSize_unateGateToDeMorgan_le op _ _).trans (Nat.add_le_add (ih _) (ih _))

/-- Every Boolean function computed by an all-unate `B₂` formula `F` has De Morgan formula size at
most `F.leafSize`. -/
theorem formulaSize_le_leafSize_of_allUnateB2 {f : BooleanFunction n}
    {F : Formula (fullSignature 2 Bool) n} (hcomp : F.Computes fullInterpretation f)
    (hunate : AllUnateB2 F) : formulaSize f ≤ F.leafSize :=
  (formulaSize_le fun x => (eval_unateB2ToDeMorgan hunate x).trans (hcomp x)).trans
    (leafSize_unateB2ToDeMorgan_le F)

/-- Restrict a `B₂` formula by replacing each fixed coordinate of `ρ` with a constant gate. -/
@[expose] def b2Restrict (ρ : PartialAssignment (Fin n)) :
    Formula (fullSignature 2 Bool) n → Formula (fullSignature 2 Bool) n
  | .input i =>
    match ρ i with
    | none => .input i
    | some b => Formula.gate (σ := fullSignature 2 Bool) (FullOp.con b) fun j => Fin.elim0 j
  | .gate op args => .gate op fun j => b2Restrict ρ (args j)

/-- `b2Restrict ρ F` evaluates to `F` composed with `ρ.fill`. -/
theorem eval_b2Restrict (ρ : PartialAssignment (Fin n)) (F : Formula (fullSignature 2 Bool) n)
    (x : BitString n) :
    (b2Restrict ρ F).eval fullInterpretation x = F.eval fullInterpretation (ρ.fill x) := by
  induction F with
  | input i =>
    dsimp only [b2Restrict]
    cases h : ρ i with
    | none => simp only [Formula.eval_input, PartialAssignment.fill, h, Option.getD_none]
    | some b => simp only [Formula.eval_input, PartialAssignment.fill, h, Option.getD_some]; rfl
  | gate op args ih =>
    simp only [b2Restrict, Formula.eval_gate]
    congr 1; funext j; exact ih j

/-- `b2Restrict ρ F` keeps exactly the leaves of `F` reading free coordinates of `ρ`. -/
theorem leafSize_b2Restrict (ρ : PartialAssignment (Fin n)) (F : Formula (fullSignature 2 Bool) n) :
    (b2Restrict ρ F).leafSize = F.leafSizeIn ρ.free := by
  induction F with
  | input i =>
    dsimp only [b2Restrict]
    cases h : ρ i with
    | none =>
      have hmem : i ∈ ρ.free := by simp [PartialAssignment.free, h]
      simp [Formula.leafSizeIn, hmem]
    | some b =>
      have hnot : i ∉ ρ.free := by simp [PartialAssignment.free, h]
      simp only [Formula.leafSizeIn, hnot, ↓reduceIte]
      exact (Formula.leafSize_gate (σ := fullSignature 2 Bool) (FullOp.con b) _).trans
        (Finset.sum_eq_zero fun j _ => Fin.elim0 j)
  | gate op args ih =>
    simp only [b2Restrict, Formula.leafSize_gate, Formula.leafSizeIn_gate]
    exact Finset.sum_congr rfl fun j _ => ih j

private def b2ParityList : List (Fin n) → Bool → Formula (fullSignature 2 Bool) n
  | [], c => Formula.gate (σ := fullSignature 2 Bool) (FullOp.con c) fun j => Fin.elim0 j
  | i :: rest, c =>
    Formula.gate (σ := fullSignature 2 Bool) (FullOp.fn fun v => v 0 ^^ v 1)
      ![.input i, b2ParityList rest c]

private theorem eval_b2ParityList (l : List (Fin n)) (c : Bool) (x : BitString n) :
    (b2ParityList l c).eval fullInterpretation x =
      l.foldr (fun i acc => x i ^^ acc) c := by
  induction l with
  | nil => rfl
  | cons i rest ih =>
    simp only [b2ParityList, List.foldr_cons]
    change (x i ^^ (b2ParityList rest c).eval fullInterpretation x) = _
    rw [ih]

private theorem leafSize_b2ParityList (l : List (Fin n)) (c : Bool) :
    (b2ParityList l c).leafSize = l.length := by
  induction l with
  | nil =>
    exact (Formula.leafSize_gate (σ := fullSignature 2 Bool) (FullOp.con c) _).trans
      (Finset.sum_eq_zero fun j _ => Fin.elim0 j)
  | cons i rest ih =>
    have hgate : (b2ParityList (i :: rest) c).leafSize =
        ∑ j : Fin 2, (![.input i, b2ParityList rest c] j).leafSize :=
      Formula.leafSize_gate (σ := fullSignature 2 Bool)
        (FullOp.fn fun v : Fin 2 → Bool => v 0 ^^ v 1) ![.input i, b2ParityList rest c]
    rw [hgate, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Formula.leafSize_input, ih,
      List.length_cons]
    omega

/-- Exact `B₂` formula size of `parity n` under any partial assignment `ρ`: equals `#ρ.free`. -/
theorem b2FormulaSize_parity_comp_fill (ρ : PartialAssignment (Fin n)) :
    b2FormulaSize (parity n ∘ ρ.fill) = #ρ.free := by
  refine le_antisymm ?_ ?_
  · let c0 : Bool := parity n (ρ.fill fun _ => false)
    have hcomp :
        (b2ParityList ρ.free.toList c0).Computes fullInterpretation (parity n ∘ ρ.fill) := by
      intro x
      rw [eval_b2ParityList]
      have hfold : ∀ (l : List (Fin n)), l.Nodup →
          l.foldr (fun i acc => x i ^^ acc) c0 = (∑ i ∈ l.toFinset, x i) + c0 := by
        intro l hl
        induction l with
        | nil => simp [Bool.zero_eq_false]
        | cons a as ih =>
          rw [List.nodup_cons] at hl
          rw [List.foldr_cons, ih hl.2, List.toFinset_cons,
            Finset.sum_insert (by simpa using hl.1)]
          change x a + ((∑ i ∈ as.toFinset, x i) + c0) = (x a + ∑ i ∈ as.toFinset, x i) + c0
          rw [add_assoc]
      rw [hfold ρ.free.toList (Finset.nodup_toList ρ.free), Finset.toList_toFinset]
      change (∑ i ∈ ρ.free, x i) + parity n (ρ.fill fun _ => false) = parity n (ρ.fill x)
      simp only [parity, parityOn_eq_sum]
      have hdiff : ∀ i : Fin n, ρ.fill x i = (if i ∈ ρ.free then x i else false) +
          ρ.fill (fun _ => false) i := by
        intro i
        cases h : ρ i with
        | none =>
          have hmem : i ∈ ρ.free := by simp [PartialAssignment.free, h]
          simp [PartialAssignment.fill, h, hmem, Bool.add_eq_xor]
        | some b =>
          have hnot : i ∉ ρ.free := by simp [PartialAssignment.free, h]
          simp [PartialAssignment.fill, h, hnot, Bool.add_eq_xor]
      calc (∑ i ∈ ρ.free, x i) + ∑ i : Fin n, ρ.fill (fun _ => false) i
          = (∑ i : Fin n, if i ∈ ρ.free then x i else false) +
              ∑ i : Fin n, ρ.fill (fun _ => false) i := by
              congr 1
              rw [← Finset.univ_inter ρ.free, ← Finset.sum_ite_mem Finset.univ ρ.free x]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : i ∈ ρ.free <;> simp [hi, Bool.zero_eq_false]
        _ = ∑ i : Fin n, ((if i ∈ ρ.free then x i else false) + ρ.fill (fun _ => false) i) := by
              rw [← Finset.sum_add_distrib]
        _ = ∑ i : Fin n, ρ.fill x i := Finset.sum_congr rfl fun i _ => (hdiff i).symm
    exact (b2FormulaSize_le hcomp).trans_eq
      ((leafSize_b2ParityList _ _).trans (Finset.length_toList ρ.free))
  · refine le_b2FormulaSize_iff.mpr fun F hF => ?_
    have hpos : ∀ i ∈ ρ.free, 1 ≤ F.leafSizeIn {i} := by
      intro i hi
      have hnone : ρ i = none := by simpa [PartialAssignment.free] using hi
      by_contra hlt
      have h0 : F.leafSizeIn {i} = 0 := by omega
      let x0 : BitString n := fun _ => false
      let x1 : BitString n := Function.update x0 i true
      have heq : F.eval fullInterpretation x0 = F.eval fullInterpretation x1 :=
        Formula.dependsOn_eval_of_leafSizeIn_eq_zero h0 fullInterpretation fun j hj => by
          have hji : j ≠ i := by simpa using hj
          simp [x1, Function.update_of_ne hji]
      rw [hF x0, hF x1] at heq
      have hfill : ρ.fill x1 = Function.update (ρ.fill x0) i (!(ρ.fill x0 i)) := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [PartialAssignment.fill, hnone, x0, x1]
        · simp [PartialAssignment.fill, x1, Function.update_of_ne hji]
      have hflip : parity n (ρ.fill x1) = !(parity n (ρ.fill x0)) := by
        rw [hfill, parity_update_not]
      change parity n (ρ.fill x0) = parity n (ρ.fill x1) at heq
      rw [hflip] at heq
      cases parity n (ρ.fill x0) <;> simp at heq
    have hdisj : Set.PairwiseDisjoint (↑ρ.free : Set (Fin n))
        (fun i : Fin n => ({i} : Finset (Fin n))) :=
      fun _ _ _ _ hij => Finset.disjoint_singleton.mpr hij
    calc #ρ.free = ∑ _ ∈ ρ.free, 1 := by simp
      _ ≤ ∑ i ∈ ρ.free, F.leafSizeIn {i} := Finset.sum_le_sum hpos
      _ ≤ F.leafSize := Formula.sum_leafSizeIn_le_leafSize hdisj F

private theorem sum_rpWeight_mul_indicator (p : ℝ) (i : Fin n) :
    (∑ ρ : PartialAssignment (Fin n),
      rpWeight p ρ * (if i ∈ ρ.free then (1 : ℝ) else 0)) = p := by
  have hterm : ∀ ρ : PartialAssignment (Fin n),
      rpWeight p ρ * (if i ∈ ρ.free then (1 : ℝ) else 0) =
        ∏ j : Fin n, (if j = i then (if ρ j = none then rpCoordWeight p (ρ j) else 0)
          else rpCoordWeight p (ρ j)) := by
    intro ρ
    unfold rpWeight
    rw [← Finset.mul_prod_erase univ (fun j => rpCoordWeight p (ρ j)) (mem_univ i),
      ← Finset.mul_prod_erase univ _ (mem_univ i)]
    have hrest :
        ∏ j ∈ univ.erase i, (if j = i then (if ρ j = none then rpCoordWeight p (ρ j) else 0)
          else rpCoordWeight p (ρ j)) =
          ∏ j ∈ univ.erase i, rpCoordWeight p (ρ j) :=
      Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [hrest, ite_eq_left rfl]
    by_cases hi : ρ i = none
    · have hmem : i ∈ ρ.free := by simp [PartialAssignment.free, hi]
      simp [hi, hmem]
    · have hnot : i ∉ ρ.free := by simp [PartialAssignment.free, hi]
      simp [hi, hnot]
  simp_rw [hterm]
  have hprod : (∑ ρ : Fin n → Option Bool, ∏ j : Fin n,
      (if j = i then (if ρ j = none then rpCoordWeight p (ρ j) else 0)
        else rpCoordWeight p (ρ j))) =
      ∏ j : Fin n, ∑ o : Option Bool,
        (if j = i then (if o = none then rpCoordWeight p o else 0)
          else rpCoordWeight p o) :=
    (Fintype.prod_sum fun (j : Fin n) (o : Option Bool) =>
      if j = i then (if o = none then rpCoordWeight p o else 0) else rpCoordWeight p o).symm
  change (∑ ρ : Fin n → Option Bool, ∏ j : Fin n,
    (if j = i then (if ρ j = none then rpCoordWeight p (ρ j) else 0)
      else rpCoordWeight p (ρ j))) = p
  rw [hprod]
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
  have h1 : (∑ o : Option Bool, if i = i then (if o = none then rpCoordWeight p o else 0)
      else rpCoordWeight p o) = p := by
    rw [Fintype.sum_option, Fintype.sum_bool]
    simp [rpCoordWeight]
  have h2 : ∏ j ∈ univ.erase i,
      (∑ o : Option Bool, if j = i then (if o = none then rpCoordWeight p o else 0)
        else rpCoordWeight p o) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
    exact sum_rpCoordWeight p
  rw [h1, h2, mul_one]

private theorem sum_rpWeight_mul_leafSizeIn (p : ℝ) (F : Formula (fullSignature 2 Bool) n) :
    (∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * (F.leafSizeIn ρ.free : ℝ)) =
      p * (F.leafSize : ℝ) := by
  induction F with
  | input i =>
    simpa [Formula.leafSizeIn] using sum_rpWeight_mul_indicator p i
  | gate op args ih =>
    simp only [Formula.leafSizeIn_gate, Formula.leafSize_gate, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => ih j

/-- Universal `R_p` expected `B₂` leaf-size upper bound (`Γ_{B₂} ≥ 1`). -/
theorem rpExpect_b2FormulaSize_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : BooleanFunction n) :
    (∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * (b2FormulaSize (f ∘ ρ.fill) : ℝ)) ≤
      p * (b2FormulaSize f : ℝ) := by
  obtain ⟨F, hF, hL⟩ := exists_computes_b2_leafSize_eq f
  calc (∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * (b2FormulaSize (f ∘ ρ.fill) : ℝ))
      ≤ ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * (F.leafSizeIn ρ.free : ℝ) := by
        refine Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left ?_ (rpWeight_nonneg hp0 hp1 ρ)
        have hcomp : (b2Restrict ρ F).Computes fullInterpretation (f ∘ ρ.fill) :=
          fun x => (eval_b2Restrict ρ F x).trans (hF (ρ.fill x))
        exact Nat.cast_le.mpr ((b2FormulaSize_le hcomp).trans_eq (leafSize_b2Restrict ρ F))
    _ = p * (F.leafSize : ℝ) := sum_rpWeight_mul_leafSizeIn p F
    _ = p * (b2FormulaSize f : ℝ) := by rw [hL]

/-- Exact `R_p` expected `B₂` leaf-size identity on `parity n`, pinning `Γ_{B₂} = 1`. -/
theorem rpExpect_b2FormulaSize_parity_eq {p : ℝ} :
    (∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * (b2FormulaSize (parity n ∘ ρ.fill) : ℝ)) =
      p * (b2FormulaSize (parity n) : ℝ) := by
  simp_rw [b2FormulaSize_parity_comp_fill, b2FormulaSize_parity]
  have hcard : ∀ ρ : PartialAssignment (Fin n),
      (#ρ.free : ℝ) = ∑ i : Fin n, (if i ∈ ρ.free then (1 : ℝ) else 0) := by
    intro ρ
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ i : Fin n, ∑ ρ : PartialAssignment (Fin n),
        rpWeight p ρ * (if i ∈ ρ.free then (1 : ℝ) else 0)
      = ∑ _ : Fin n, p := Finset.sum_congr rfl fun i _ => sum_rpWeight_mul_indicator p i
    _ = p * (n : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_comm]

/-! ### Section 3: Greedy `L < 2n` affine-twig monochromatic subspace and disperser bounds -/

private theorem resLeafSize_step_le {m : ℕ} (step : B2Core n → Bool ⊕ B2Core m)
    (hnode : ∀ op l r, step (.node op l r) = mkB2Node op (step l) (step r))
    (hleaf : ∀ k c, resLeafSize (step (.leaf k c)) ≤ 1) :
    ∀ t : B2Core n, resLeafSize (step t) ≤ t.leafSize
  | .leaf k c => hleaf k c
  | .node op l r => by
    rw [hnode]
    exact (resLeafSize_mkB2Node_le op _ _).trans
      (Nat.add_le_add (resLeafSize_step_le step hnode hleaf l)
        (resLeafSize_step_le step hnode hleaf r))

private theorem exists_twig_of_clean {t : B2Core n} (hc : IsCleanCore t) (hL : 2 ≤ t.leafSize) :
    ∃ (op : (Fin 2 → Bool) → Bool) (i j : Fin n) (a b : Bool),
      depOnly0 op = false ∧ depOnly1 op = false ∧ i ≠ j ∧
      ∀ (m : ℕ) (step : B2Core n → Bool ⊕ B2Core m),
        (∀ op' l r, step (.node op' l r) = mkB2Node op' (step l) (step r)) →
        (∀ k c, resLeafSize (step (.leaf k c)) ≤ 1) →
        resLeafSize (step (.node op (.leaf i a) (.leaf j b))) = 0 →
        resLeafSize (step t) + 2 ≤ t.leafSize := by
  induction t with
  | leaf _ _ => simp only [B2Core.leafSize] at hL; omega
  | node op l r ihl ihr =>
    obtain ⟨h0, h1, hneq, hcl, hcr⟩ := hc
    cases l with
    | leaf i a =>
      cases r with
      | leaf j b =>
        refine ⟨op, i, j, a, b, h0, h1, fun hij => hneq i a b rfl (hij ▸ rfl),
          fun m step _ _ hzero => ?_⟩
        simp only [hzero, B2Core.leafSize]; omega
      | node opr rl rr =>
        have hr2 : 2 ≤ (B2Core.node opr rl rr).leafSize := by
          have := rl.one_le_leafSize; have := rr.one_le_leafSize
          simp only [B2Core.leafSize]; omega
        obtain ⟨op', i', j', a', b', h0', h1', hne', hdrop⟩ := ihr hcr hr2
        refine ⟨op', i', j', a', b', h0', h1', hne', fun m step hnode hleaf hzero => ?_⟩
        rw [hnode]
        have hmk := resLeafSize_mkB2Node_le op (step (.leaf i a)) (step (.node opr rl rr))
        have hl1 := hleaf i a
        have hrdrop := hdrop m step hnode hleaf hzero
        simp only [B2Core.leafSize] at hrdrop ⊢
        omega
    | node opl ll lr =>
      have hl2 : 2 ≤ (B2Core.node opl ll lr).leafSize := by
        have := ll.one_le_leafSize; have := lr.one_le_leafSize
        simp only [B2Core.leafSize]; omega
      obtain ⟨op', i', j', a', b', h0', h1', hne', hdrop⟩ := ihl hcl hl2
      refine ⟨op', i', j', a', b', h0', h1', hne', fun m step hnode hleaf hzero => ?_⟩
      rw [hnode]
      have hmk := resLeafSize_mkB2Node_le op (step (.node opl ll lr)) (step r)
      have hrle := resLeafSize_step_le step hnode hleaf r
      have hldrop := hdrop m step hnode hleaf hzero
      simp only [B2Core.leafSize] at hldrop ⊢
      omega

private theorem exists_fixing_val_of_unate {op : (Fin 2 → Bool) → Bool}
    (hu : IsUnate op) (h1 : depOnly1 op = false) :
    ∃ v0 : Bool, op ![v0, false] = op ![v0, true] := by
  rw [isUnate_fin2_iff] at hu
  cases hff : op ![false, false] <;> cases hft : op ![false, true] <;>
    cases htf : op ![true, false] <;> cases htt : op ![true, true] <;>
    (simp only [depOnly1, hff, hft, htf, htt] at hu h1;
     first
       | exact ⟨false, hff.trans hft.symm⟩
       | exact ⟨true, htf.trans htt.symm⟩
       | exact absurd hu (by decide)
       | exact absurd h1 (by decide))

private theorem xor_diag_eq_of_not_unate {op : (Fin 2 → Bool) → Bool}
    (hnu : ¬ IsUnate op) (a b : Bool) :
    op ![false ^^ a, false ^^ b] = op ![true ^^ a, true ^^ b] := by
  rw [isUnate_fin2_iff] at hnu
  cases hff : op ![false, false] <;> cases hft : op ![false, true] <;>
    cases htf : op ![true, false] <;> cases htt : op ![true, true] <;>
    cases a <;> cases b <;> simp_all

private def insertConst {m : ℕ} (i : Fin (m + 1)) (c : Bool) (u : BitString m) :
    BitString (m + 1) :=
  Fin.insertNth i c u

private def insertCopy {m : ℕ} (i : Fin (m + 1)) (j' : Fin m) (u : BitString m) :
    BitString (m + 1) :=
  Fin.insertNth i (u j') u

private theorem isAffine_insertConst {m : ℕ} (i : Fin (m + 1)) (c : Bool) :
    IsAffine (insertConst i c) := by
  intro x y z
  funext k
  refine Fin.succAboveCases i ?_ ?_ k
  · simp only [insertConst, Pi.add_apply, Fin.insertNth_apply_same]
    cases c <;> rfl
  · intro j
    simp only [insertConst, Pi.add_apply, Fin.insertNth_apply_succAbove]

private theorem injective_insertConst {m : ℕ} (i : Fin (m + 1)) (c : Bool) :
    Function.Injective (insertConst i c) := fun u v h => funext fun j => by
  have hj := congrFun h (i.succAbove j)
  simpa only [insertConst, Fin.insertNth_apply_succAbove] using hj

private theorem isAffine_insertCopy {m : ℕ} (i : Fin (m + 1)) (j' : Fin m) :
    IsAffine (insertCopy i j') := by
  intro x y z
  funext k
  refine Fin.succAboveCases i ?_ ?_ k
  · simp only [insertCopy, Pi.add_apply, Fin.insertNth_apply_same]
  · intro j
    simp only [insertCopy, Pi.add_apply, Fin.insertNth_apply_succAbove]

private theorem injective_insertCopy {m : ℕ} (i : Fin (m + 1)) (j' : Fin m) :
    Function.Injective (insertCopy i j') := fun u v h => funext fun j => by
  have hj := congrFun h (i.succAbove j)
  simpa only [insertCopy, Fin.insertNth_apply_succAbove] using hj

private def substConstCore {m : ℕ} (i : Fin (m + 1)) (c : Bool) :
    B2Core (m + 1) → Bool ⊕ B2Core m
  | .leaf k neg =>
    Fin.succAboveCases i (Sum.inl (c ^^ neg)) (fun k' => Sum.inr (B2Core.leaf k' neg)) k
  | .node op l r => mkB2Node op (substConstCore i c l) (substConstCore i c r)

private def substCopyCore {m : ℕ} (i : Fin (m + 1)) (j' : Fin m) :
    B2Core (m + 1) → Bool ⊕ B2Core m
  | .leaf k neg =>
    Fin.succAboveCases i (Sum.inr (B2Core.leaf j' neg)) (fun k' => Sum.inr (B2Core.leaf k' neg)) k
  | .node op l r => mkB2Node op (substCopyCore i j' l) (substCopyCore i j' r)

private theorem isCleanRes_substConstCore {m : ℕ} (i : Fin (m + 1)) (c : Bool) :
    ∀ t : B2Core (m + 1), IsCleanRes (substConstCore i c t)
  | .leaf k neg => by
    dsimp only [substConstCore]
    refine Fin.succAboveCases i ?_ ?_ k <;> simp [IsCleanRes, IsCleanCore]
  | .node op l r =>
    isCleanRes_mkB2Node op (isCleanRes_substConstCore i c l) (isCleanRes_substConstCore i c r)

private theorem isCleanRes_substCopyCore {m : ℕ} (i : Fin (m + 1)) (j' : Fin m) :
    ∀ t : B2Core (m + 1), IsCleanRes (substCopyCore i j' t)
  | .leaf k neg => by
    dsimp only [substCopyCore]
    refine Fin.succAboveCases i ?_ ?_ k <;> simp [IsCleanRes, IsCleanCore]
  | .node op l r =>
    isCleanRes_mkB2Node op (isCleanRes_substCopyCore i j' l) (isCleanRes_substCopyCore i j' r)

private theorem resEval_substConstCore {m : ℕ} (i : Fin (m + 1)) (c : Bool)
    (t : B2Core (m + 1)) (u : BitString m) :
    resEval (substConstCore i c t) u = t.eval (insertConst i c u) := by
  induction t with
  | leaf k neg =>
    dsimp only [substConstCore]
    refine Fin.succAboveCases i ?_ ?_ k
    · simp [insertConst, resEval, B2Core.eval]
    · intro k'; simp [insertConst, resEval, B2Core.eval]
  | node op l r ihl ihr =>
    rw [substConstCore, resEval_mkB2Node, ihl, ihr]; rfl

private theorem resEval_substCopyCore {m : ℕ} (i : Fin (m + 1)) (j' : Fin m)
    (t : B2Core (m + 1)) (u : BitString m) :
    resEval (substCopyCore i j' t) u = t.eval (insertCopy i j' u) := by
  induction t with
  | leaf k neg =>
    dsimp only [substCopyCore]
    refine Fin.succAboveCases i ?_ ?_ k
    · simp [insertCopy, resEval, B2Core.eval]
    · intro k'; simp [insertCopy, resEval, B2Core.eval]
  | node op l r ihl ihr =>
    rw [substCopyCore, resEval_mkB2Node, ihl, ihr]; rfl

private theorem exists_monochromatic_injective_affine_res :
    ∀ (L n d : ℕ) (res : Bool ⊕ B2Core n),
      IsCleanRes res → resLeafSize res ≤ L → d + (L + 1) / 2 ≤ n →
      ∃ g : BitString d → BitString n, IsAffine g ∧ Function.Injective g ∧
        ∃ c : Bool, ∀ u : BitString d, resEval res (g u) = c := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro n d res hclean hL hdn
    cases d with
    | zero =>
      refine ⟨fun _ => 0,
        isAffine_const (fun b : BitString n => funext fun k => BooleanRing.add_self (b k))
          (0 : BitString n),
        fun u v _ => Subsingleton.elim u v, resEval res 0, fun u => by rw [Subsingleton.elim u 0]⟩
    | succ d' =>
      cases res with
      | inl c =>
        exact ⟨zeroExtend, isAffine_zeroExtend, zeroExtend_injective (by omega), c, fun _ => rfl⟩
      | inr t =>
        cases n with
        | zero =>
          have ht1 := t.one_le_leafSize
          simp only [resLeafSize] at hL
          omega
        | succ m =>
          cases t with
          | leaf i neg =>
            have hdle : d' + 1 ≤ m := by simp only [resLeafSize, B2Core.leafSize] at hL; omega
            refine ⟨insertConst i false ∘ zeroExtend,
              (isAffine_insertConst i false).comp isAffine_zeroExtend,
              (injective_insertConst i false).comp (zeroExtend_injective hdle), neg, fun u => ?_⟩
            simp [insertConst, resEval, B2Core.eval]
          | node op l r =>
            have ht2 : 2 ≤ (B2Core.node op l r).leafSize := by
              have := l.one_le_leafSize; have := r.one_le_leafSize
              simp only [B2Core.leafSize]; omega
            obtain ⟨op', i, j, a, b, h0, h1, hij, hdrop⟩ := exists_twig_of_clean hclean ht2
            by_cases hu : IsUnate op'
            · obtain ⟨v0, hv0⟩ := exists_fixing_val_of_unate hu h1
              let c0 : Bool := v0 ^^ a
              have hleaf1 : ∀ k e, resLeafSize (substConstCore i c0 (.leaf k e)) ≤ 1 :=
                fun k e => by
                  dsimp only [substConstCore]
                  refine Fin.succAboveCases i ?_ ?_ k <;> simp [resLeafSize, B2Core.leafSize]
              have htwig0 :
                  resLeafSize (substConstCore i c0 (.node op' (.leaf i a) (.leaf j b))) = 0 := by
                obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
                have hi : substConstCore i c0 (.leaf i a) = .inl v0 := by
                  simp only [substConstCore, Fin.succAboveCases, c0]
                  cases v0 <;> cases a <;> simp
                have hj : substConstCore i c0 (.leaf (i.succAbove j') b) = .inr (.leaf j' b) := by
                  simp [substConstCore]
                rw [substConstCore, hi, hj, mkB2Node, postcompCore, ite_eq_left hv0]
                rfl
              have hle2 := hdrop m (substConstCore i c0) (fun _ _ _ => rfl) hleaf1 htwig0
              simp only [resLeafSize] at hL
              obtain ⟨g', hg', hinj', val, hval⟩ := ih (L - 2) (by omega) m (d' + 1)
                (substConstCore i c0 (.node op l r)) (isCleanRes_substConstCore i c0 _)
                (by omega) (by omega)
              refine ⟨insertConst i c0 ∘ g', (isAffine_insertConst i c0).comp hg',
                (injective_insertConst i c0).comp hinj', val, fun u => ?_⟩
              simpa only [Function.comp_apply, resEval, ← resEval_substConstCore] using hval u
            · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
              have hleaf1 : ∀ k e, resLeafSize (substCopyCore i j' (.leaf k e)) ≤ 1 := fun k e => by
                dsimp only [substCopyCore]
                refine Fin.succAboveCases i ?_ ?_ k <;> simp [resLeafSize, B2Core.leafSize]
              have htwig0 : resLeafSize
                  (substCopyCore i j' (.node op' (.leaf i a) (.leaf (i.succAbove j') b))) = 0 := by
                have hi : substCopyCore i j' (.leaf i a) = .inr (.leaf j' a) := by
                  simp [substCopyCore]
                have hj : substCopyCore i j' (.leaf (i.succAbove j') b) = .inr (.leaf j' b) := by
                  simp [substCopyCore]
                have hdiag := xor_diag_eq_of_not_unate hu a b
                rw [substCopyCore, hi, hj, mkB2Node]
                simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, postcompCore, ite_eq_left hdiag]
                rfl
              have hle2 := hdrop m (substCopyCore i j') (fun _ _ _ => rfl) hleaf1 htwig0
              simp only [resLeafSize] at hL
              obtain ⟨g', hg', hinj', val, hval⟩ := ih (L - 2) (by omega) m (d' + 1)
                (substCopyCore i j' (.node op l r)) (isCleanRes_substCopyCore i j' _)
                (by omega) (by omega)
              refine ⟨insertCopy i j' ∘ g', (isAffine_insertCopy i j').comp hg',
                (injective_insertCopy i j').comp hinj', val, fun u => ?_⟩
              simpa only [Function.comp_apply, resEval, ← resEval_substCopyCore] using hval u

/-- **Greedy `L < 2n` affine-twig bound (injective-map form)** (base regime of Seto–Tamaki 2013):
any `B₂` formula `F` on `n` bits is constant on the image of an injective `𝔽₂`-affine map from
`BitString d` whenever `d + (F.leafSize + 1) / 2 ≤ n`. -/
theorem exists_monochromatic_injective_affine_of_b2Formula {d : ℕ}
    (F : Formula (fullSignature 2 Bool) n) (hd : d + (F.leafSize + 1) / 2 ≤ n) :
    ∃ g : BitString d → BitString n, IsAffine g ∧ Function.Injective g ∧
      ∃ c : Bool, ∀ u : BitString d, F.eval fullInterpretation (g u) = c := by
  obtain ⟨g, hg, hinj, c, hc⟩ := exists_monochromatic_injective_affine_res F.leafSize n d
    (toB2Core F) (isCleanRes_toB2Core F) (resLeafSize_toB2Core_le F) hd
  exact ⟨g, hg, hinj, c, fun u => (eval_toB2Core F (g u)).symm.trans (hc u)⟩

/-- **Greedy `L < 2n` affine-twig bound (`AffineSubspace` form)** (base regime of Seto–Tamaki
2013): every `B₂` formula `F` on `n` bits is constant on a nonempty `𝔽₂`-affine subspace `A`
satisfying `n ≤ Module.finrank Bool A.direction + (F.leafSize + 1) / 2`. -/
theorem exists_monochromatic_affineSubspace_of_b2Formula (F : Formula (fullSignature 2 Bool) n) :
    ∃ A : AffineSubspace Bool (BitString n), (A : Set (BitString n)).Nonempty ∧
      (∃ c : Bool, ∀ x ∈ A, F.eval fullInterpretation x = c) ∧
      n ≤ Module.finrank Bool A.direction + (F.leafSize + 1) / 2 := by
  by_cases hle : (F.leafSize + 1) / 2 ≤ n
  · set d := n - (F.leafSize + 1) / 2
    obtain ⟨g, hg, hinj, c, hc⟩ :=
      exists_monochromatic_injective_affine_of_b2Formula F (d := d) (by omega)
    refine ⟨(⊤ : AffineSubspace Bool (BitString d)).map hg.toAffineMap,
      ⟨g 0, AffineSubspace.mem_map.2 ⟨0, trivial, rfl⟩⟩,
      ⟨c, fun x hx => ?_⟩, ?_⟩
    · obtain ⟨u, -, rfl⟩ := AffineSubspace.mem_map.1 hx
      exact hc u
    · rw [(hg.finrank_direction_map_top hinj).trans (Module.finrank_fin_fun Bool)]
      omega
  · let g : BitString 0 → BitString n := fun _ => 0
    have hg : IsAffine g :=
      isAffine_const (fun b : BitString n => funext fun k => BooleanRing.add_self (b k))
        (0 : BitString n)
    have hinj : Function.Injective g := fun u v _ => Subsingleton.elim u v
    refine ⟨(⊤ : AffineSubspace Bool (BitString 0)).map hg.toAffineMap,
      ⟨g 0, AffineSubspace.mem_map.2 ⟨0, trivial, rfl⟩⟩,
      ⟨F.eval fullInterpretation 0, fun x hx => ?_⟩, by omega⟩
    obtain ⟨u, -, rfl⟩ := AffineSubspace.mem_map.1 hx
    rfl

/-- Every `(n, d)`-affine disperser (`d ≤ n`) requires `B₂` formula leaf size at least
`2 * (n - d) + 1`. -/
theorem two_mul_sub_add_one_le_b2FormulaSize_of_isAffineDisperser {d : ℕ} (hd : d ≤ n)
    {f : BooleanFunction n} (hf : IsAffineDisperser f d) :
    2 * (n - d) + 1 ≤ b2FormulaSize f := by
  refine le_b2FormulaSize_iff.mpr fun F hF => ?_
  by_contra hlt
  have hdn : d + (F.leafSize + 1) / 2 ≤ n := by omega
  obtain ⟨g, hg, hinj, c, hc⟩ := exists_monochromatic_injective_affine_of_b2Formula F hdn
  obtain ⟨x, y, hxy⟩ := hf g hg hinj
  exact hxy ((hF (g x)).symm.trans ((hc x).trans ((hc y).symm.trans (hF (g y)))))

private def b2SplitDot (m : ℕ) : ∀ k ≤ m, Formula (fullSignature 2 Bool) (2 * m)
  | 0, _ => Formula.gate (σ := fullSignature 2 Bool) (FullOp.con false) fun j => Fin.elim0 j
  | k + 1, hk =>
    let pair := Formula.gate (σ := fullSignature 2 Bool) (FullOp.fn fun v => v 0 && v 1)
      ![.input ⟨k, by omega⟩, .input ⟨m + k, by omega⟩]
    Formula.gate (σ := fullSignature 2 Bool) (FullOp.fn fun v => v 0 ^^ v 1)
      ![pair, b2SplitDot m k (Nat.le_of_succ_le hk)]

private theorem eval_b2SplitDot (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m) (x : BitString (2 * m)),
      (b2SplitDot m k hk).eval fullInterpretation x =
        ∑ i : Fin k, x ⟨i.val, by omega⟩ * x ⟨m + i.val, by omega⟩
  | 0, _, _ => rfl
  | k + 1, hk, x => by
    have ih := eval_b2SplitDot m k (Nat.le_of_succ_le hk) x
    change ((x ⟨k, by omega⟩ && x ⟨m + k, by omega⟩) ^^
        (b2SplitDot m k (Nat.le_of_succ_le hk)).eval fullInterpretation x) = _
    rw [ih]
    conv_rhs => rw [Fin.sum_univ_castSucc, add_comm]
    rfl

private theorem leafSize_b2SplitDot (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m), (b2SplitDot m k hk).leafSize = 2 * k
  | 0, _ => (Formula.leafSize_gate (σ := fullSignature 2 Bool) (FullOp.con false) _).trans
      (Finset.sum_eq_zero fun j _ => Fin.elim0 j)
  | k + 1, hk => by
    have ih := leafSize_b2SplitDot m k (Nat.le_of_succ_le hk)
    let idx1 : Fin (2 * m) := ⟨k, by omega⟩
    let idx2 : Fin (2 * m) := ⟨m + k, by omega⟩
    let pair : Formula (fullSignature 2 Bool) (2 * m) :=
      Formula.gate (σ := fullSignature 2 Bool) (FullOp.fn fun v => v 0 && v 1)
        ![Formula.input idx1, Formula.input idx2]
    have hpair : pair.leafSize = 2 := by
      have hg : pair.leafSize = ∑ j : Fin 2,
          (![Formula.input (σ := fullSignature 2 Bool) idx1, Formula.input idx2] j).leafSize :=
        Formula.leafSize_gate (σ := fullSignature 2 Bool)
          (FullOp.fn fun v : Fin 2 → Bool => v 0 && v 1) _
      rw [hg, Fin.sum_univ_two]; rfl
    have htop : (b2SplitDot m (k + 1) hk).leafSize =
        ∑ j : Fin 2, (![pair, b2SplitDot m k (Nat.le_of_succ_le hk)] j).leafSize :=
      Formula.leafSize_gate (σ := fullSignature 2 Bool)
        (FullOp.fn fun v : Fin 2 → Bool => v 0 ^^ v 1) _
    rw [htop, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hpair]
    omega

/-- The inner-product bent function `splitDotProduct (2 * m)` has a `2 * m`-leaf `B₂` formula. -/
theorem b2FormulaSize_splitDotProduct_even_le (m : ℕ) :
    b2FormulaSize (AffineDisperser.Li.splitDotProduct (2 * m)) ≤ 2 * m := by
  have hcomp : (b2SplitDot m m le_rfl).Computes fullInterpretation
      (AffineDisperser.Li.splitDotProduct (2 * m)) := by
    intro x
    rw [eval_b2SplitDot]
    unfold AffineDisperser.Li.splitDotProduct
    have hmod : ¬ (2 * m) % 2 = 1 := by omega
    rw [dite_eq_right hmod, ← Bool.zero_eq_false, add_zero]
    have hdiv : 2 * m / 2 = m := by omega
    refine Finset.sum_equiv (finCongr hdiv.symm) (fun _ => by simp) fun i _ => ?_
    congr 2; ext; simp only [finCongr_apply, Fin.val_cast]; omega
  exact (b2FormulaSize_le hcomp).trans_eq (leafSize_b2SplitDot m m le_rfl)

/-- `splitDotProduct (2 * m)` is an affine disperser for dimension `m + 1`, showing tightness of
the greedy affine-twig codimension `(L + 1) / 2` bound at `L = 2 * m`. -/
theorem isAffineDisperser_splitDotProduct_even (m : ℕ) :
    IsAffineDisperser (AffineDisperser.Li.splitDotProduct (2 * m)) (m + 1) := by
  intro g hg hinj
  by_contra hconst
  push Not at hconst
  let c : Bool := AffineDisperser.Li.splitDotProduct (2 * m) (g 0)
  have hval : ∀ u : BitString (m + 1), AffineDisperser.Li.splitDotProduct (2 * m) (g u) = c :=
    fun u => hconst u 0
  let A : PMF (BitString (2 * m)) := (Probability.PMF.uniformOfFintype (BitString (m + 1))).map g
  let B : PMF (BitString (2 * m)) :=
    (Probability.PMF.uniformOfFintype (BitString (m + 1))).map hg.linearMap
  have hlog : Real.logb 2 (Fintype.card (BitString (m + 1))) = ((m + 1 : ℕ) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hminA : ((m + 1 : ℕ) : ℝ) ≤ Probability.PMF.minEntropy A :=
    Probability.PMF.le_minEntropy_map_of_injOn _ hinj.injOn
      (Probability.PMF.minEntropy_uniformOfFintype.trans hlog).ge
  have hminB : ((m + 1 : ℕ) : ℝ) ≤ Probability.PMF.minEntropy B :=
    Probability.PMF.le_minEntropy_map_of_injOn _ (hg.linearMap_injective hinj).injOn
      (Probability.PMF.minEntropy_uniformOfFintype.trans hlog).ge
  have hsum_const : ∀ u v : BitString (m + 1),
      AffineDisperser.Li.splitDotProduct (2 * m) (g u + hg.linearMap v) = c := by
    intro u v
    have hadd : g u + hg.linearMap v = g (u + v) := by
      have h := hg u v 0
      rw [add_zero] at h
      rw [hg.linearMap_apply, ← add_assoc, h]
    rw [hadd, hval]
  have hlaw : ((A.bind fun a => B.map fun b => a + b).map
      fun x : BitString (2 * m) => fun _ : Fin 1 =>
        AffineDisperser.Li.splitDotProduct (2 * m) x) = PMF.pure (fun _ : Fin 1 => c) := by
    simp only [A, B, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, hsum_const]
    have hinner : (Probability.PMF.uniformOfFintype (BitString (m + 1))).map
        (Function.const (BitString (m + 1)) (fun _ : Fin 1 => c)) =
        PMF.pure (fun _ : Fin 1 => c) := PMF.map_const ..
    change ((Probability.PMF.uniformOfFintype (BitString (m + 1))).bind fun _ =>
      (Probability.PMF.uniformOfFintype (BitString (m + 1))).map
        (Function.const (BitString (m + 1)) (fun _ : Fin 1 => c))) = _
    rw [hinner, PMF.bind_const]
  have hdist := AffineDisperser.Li.isSumsetExtractor_splitDotProduct (2 * m) (m + 1) (m + 1)
    A B hminA hminB
  rw [hlaw] at hdist
  let e : BitString 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  have h1 := Probability.PMF.dist_map_le (PMF.pure (fun _ : Fin 1 => c))
    (Probability.PMF.uniformOfFintype (BitString 1)) e
  have hpure_map : (PMF.pure (fun _ : Fin 1 => c)).map e = PMF.pure c := by
    simp [PMF.map, e]
  rw [hpure_map, Probability.PMF.uniformOfFintype_map_equiv e,
    Probability.PMF.dist_uniformOfFintype_bool] at h1
  have hmod : (2 * m) % 2 = 0 := by omega
  have hexp : (((2 * m + (2 * m) % 2 : ℕ) - ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) / 2) =
      (-1 : ℝ) := by
    rw [hmod]; push_cast; ring
  rw [hexp] at hdist
  have hquarter : (2 : ℝ) ^ (-1 : ℝ) / 2 = 1 / 4 := by norm_num
  rw [hquarter] at hdist
  rcases Bool.eq_false_or_eq_true c with hc | hc
  · rw [hc] at h1 hdist
    simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one] at h1
    norm_num at h1; linarith
  · rw [hc] at h1 hdist
    simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero] at h1
    norm_num at h1; linarith

end Cslib.Circuits.Boolean
