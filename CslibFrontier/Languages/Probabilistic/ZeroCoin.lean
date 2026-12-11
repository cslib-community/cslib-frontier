/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString
import CslibFrontier.Probability.PMF.Bool

/-!
# A coin of probability `1 / 2 ^ L` and the tightness of its union bound

`ProbComp.sampleZeroCoin L` draws `L` fair bits and reports whether all of them are zero, so it is
`true` with probability exactly `1 / 2 ^ L`, with no rejection or rounding. It is the rare event
used by sharpness witnesses: a protocol that misbehaves on this coin is within `1 / 2 ^ L` of one
that never does, and `k` independent copies misbehave with probability `1 - (1 - 1 / 2 ^ L) ^ k`.

The union bound gives `k / 2 ^ L` for that probability.
`NNReal.exists_mul_one_div_two_pow_lt_one_sub_pow` shows that the factor `k` cannot be improved:
for every `c < k` there is an `L` with `c / 2 ^ L < 1 - (1 - 1 / 2 ^ L) ^ k`.

## Main definitions

* `Cslib.ProbComp.sampleZeroCoin`: the coin that is `true` when `L` fair bits are all zero.

## Main results

* `Cslib.ProbComp.isQueryBounded_sampleZeroCoin`: `sampleZeroCoin L` uses `L` private random bits.
* `Cslib.ProbComp.eval_sampleZeroCoin_true`, `Cslib.ProbComp.eval_sampleZeroCoin_false`: the coin
  is `true` with probability `1 / 2 ^ L` and `false` with probability `1 - 1 / 2 ^ L`.
* `Cslib.ProbComp.closeTo_eval_sampleZeroCoin_pure_false`: the coin is within statistical distance
  `1 / 2 ^ L` of the constant `false`.
* `NNReal.exists_mul_one_div_two_pow_lt_one_sub_pow`: the union bound over `k` such coins is tight
  to first order.
-/

public section

open scoped ENNReal NNReal

namespace Cslib.ProbComp

open Probability

/-- The coin that is `true` exactly when `L` fair bits are all zero, so with probability
`1 / 2 ^ L`. It uses `L` private random bits. -/
noncomputable def sampleZeroCoin (L : ℕ) : ProbComp Bool :=
  (· == 0) <$> sampleBinaryNat L

/-- `sampleZeroCoin L` draws `L` fair bits (`OracleComp.IsQueryBounded (sampleZeroCoin L) L`). -/
theorem isQueryBounded_sampleZeroCoin (L : ℕ) :
    OracleComp.IsQueryBounded (sampleZeroCoin L) L := by
  simpa only [sampleZeroCoin, sampleBinaryNat, OracleComp.isCostBounded_map_iff, Nat.mul_one] using
    BitString.isCostBounded_sampleList (fun _ => 1) L

/-- The coin is `true` with probability exactly `1 / 2 ^ L`. -/
theorem eval_sampleZeroCoin_true (L : ℕ) :
    (sampleZeroCoin L).eval true = (1 : ℝ≥0∞) / 2 ^ L := by
  have hmap : (sampleZeroCoin L).eval =
      (PMF.uniformOfFintype (Fin (2 ^ L))).map (fun i : Fin (2 ^ L) => i.val == 0) := by
    simp only [sampleZeroCoin, ProbComp.eval_map, ProbComp.eval_sampleBinaryNat, PMF.map_comp]
    rfl
  rw [hmap, PMF.map_apply]
  refine (tsum_eq_single (0 : Fin (2 ^ L)) ?_).trans ?_
  · intro i hi
    have hval : (i.val == 0) = false := beq_false_of_ne (Fin.val_ne_of_ne hi)
    simp [hval]
  · simp [PMF.uniformOfFintype_apply, one_div]

/-- The coin is `false` with probability exactly `1 - 1 / 2 ^ L`. -/
theorem eval_sampleZeroCoin_false (L : ℕ) :
    (sampleZeroCoin L).eval false = (((1 - (1 : ℝ≥0) / 2 ^ L : ℝ≥0) : ℝ≥0∞)) := by
  have hsum := Probability.PMF.apply_true_add_apply_false (sampleZeroCoin L).eval
  rw [eval_sampleZeroCoin_true, add_comm] at hsum
  have hsub := ENNReal.eq_sub_of_add_eq (by simp) hsum
  simpa only [← ENNReal.coe_one, ← ENNReal.coe_div (pow_ne_zero L two_ne_zero),
    ← ENNReal.coe_ofNat, ← ENNReal.coe_pow, ← ENNReal.coe_sub] using hsub

/-- The coin is within statistical distance `1 / 2 ^ L` of the constant `false`. -/
theorem closeTo_eval_sampleZeroCoin_pure_false (L : ℕ) :
    CloseTo (sampleZeroCoin L).eval (PMF.pure false) ((1 : ℝ≥0∞) / 2 ^ L) := by
  rw [closeTo_pure_iff]
  have hcompl : ({false}ᶜ : Set Bool) = {true} := by
    ext b
    cases b <;> simp
  rw [hcompl, PMF.toOuterMeasure_apply_singleton, eval_sampleZeroCoin_true]

end Cslib.ProbComp

namespace NNReal

/-- **The union bound over `k` coins of probability `1 / 2 ^ L` is tight to first order.** For
every factor `c < k` there is an `L` such that `c / 2 ^ L` is strictly below
`1 - (1 - 1 / 2 ^ L) ^ k`, the probability that at least one of `k` independent coins is `true`.
The hypothesis `c < k` forces `1 ≤ k`. -/
theorem exists_mul_one_div_two_pow_lt_one_sub_pow {k : ℕ} {c : ℝ≥0} (hc : c < k) :
    ∃ L : ℕ, c * ((1 : ℝ≥0) / 2 ^ L) < 1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k := by
  have hgap : (0 : ℝ) < (k : ℝ) - c := sub_pos.mpr (by exact_mod_cast hc)
  have htend :
      Filter.Tendsto (fun L : ℕ => (k : ℝ) ^ 2 / 2 / (2 : ℝ) ^ L) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨L, hL⟩ := (htend.eventually_lt_const hgap).exists
  have hdiv_le : (1 : ℝ≥0) / 2 ^ L ≤ 1 :=
    div_le_self zero_le_one (by exact_mod_cast Nat.one_le_two_pow)
  have hpow_le : ((1 : ℝ≥0) - (1 : ℝ≥0) / 2 ^ L) ^ k ≤ 1 :=
    pow_le_one₀ zero_le tsub_le_self
  have hp1 : 1 / (2 : ℝ) ^ L ≤ 1 := by exact_mod_cast hdiv_le
  have hpoly : (1 - 1 / (2 : ℝ) ^ L) ^ k ≤
      1 - k * (1 / (2 : ℝ) ^ L) + (k * (1 / (2 : ℝ) ^ L)) ^ 2 / 2 :=
    (Real.one_sub_pow_le_exp hp1 le_rfl).trans
      (Real.exp_neg_le_one_sub_add_sq_div_two (by positivity))
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ L := by positivity
  have hmul : (k : ℝ) ^ 2 / 2 * (1 / (2 : ℝ) ^ L) < (k : ℝ) - c := by
    rw [mul_one_div]
    exact hL
  have hstrict : (c : ℝ) * (1 / (2 : ℝ) ^ L) < 1 - (1 - 1 / (2 : ℝ) ^ L) ^ k := by
    nlinarith [mul_lt_mul_of_pos_right hmul hpos]
  refine ⟨L, NNReal.coe_lt_coe.mp ?_⟩
  simpa only [NNReal.coe_sub hpow_le, NNReal.coe_pow, NNReal.coe_sub hdiv_le,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_ofNat] using hstrict

end NNReal
