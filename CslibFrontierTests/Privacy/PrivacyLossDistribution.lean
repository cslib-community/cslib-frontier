/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (tests for privacy loss distributions, dominating pairs, and discretization)

import CslibFrontier.Privacy.DifferentialPrivacy.PrivacyLossDistribution
import CslibFrontier.Privacy.DifferentialPrivacy.RandomizedResponse
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Privacy loss distributions, dominating pairs, and discretization: witnesses

Non-vacuous concrete witnesses exercising `PrivacyLossDistribution.lean`:

* **Exact binary randomized response PLD (`p = 3 / 4`):** computes `privacyLossDist` and exact
  `pldDelta` at `ε = 0` (`1 / 2`), `ε = ln 2` (`1 / 4`), and `ε = ln 3` (`0`)
  [KoskelaJalkoPredigerHonkela2021, §3.2, p. 5], together with a strict falsification witness
  (`¬ DifferentiallyPrivate _ (randomizedResponseLaw (3/4)) (ln 2) (ofReal (1/5))`).
* **Adaptive 2-round composition & exact 2-fold PLD convolution:** composes two rounds of binary
  randomized response where round 1 adaptively flips the input bit depending on round 0's output,
  certifies `(ln 3, 3 / 8)`-DP (with `3 / 8 < 1`, strictly sharper than basic composition's
  `(2 ln 3, 0)`-DP), via dominating pairs and exact 2-fold PLD convolution.
* **Optimistic and pessimistic uniform-grid discretization (`Δ = 1`):** witnesses strict
  separation `0 = pldDelta (μ.map (floorGrid 1)) 1 < pldDelta μ 1 < pldDelta (μ.map (ceilGrid 1)) 1`
  and applies `differentiallyPrivate_adaptiveComposition_of_pessimistic` to the 2-round adaptive
  mechanism.
* **Infinite privacy loss (`⊤`) witness:** disjoint point masses `PMF.pure true` and
  `PMF.pure false` produce `privacyLossDist = PMF.pure ⊤`, `pldDelta = 1`, `hockeyStick ⊤ = 1`,
  and `pldConv_top_apply` equal to `1`.
-/

set_option linter.privateModule false

namespace Cslib.Privacy.PrivacyLossDistributionTests

open scoped ENNReal unitInterval
open Cslib.Probability.PMF

private noncomputable def rrThreeFourths : I := ⟨3 / 4, by norm_num, by norm_num⟩

private noncomputable def rrTrue : PMF Bool := randomizedResponseLaw rrThreeFourths true
private noncomputable def rrFalse : PMF Bool := randomizedResponseLaw rrThreeFourths false

private theorem rrTrue_true : rrTrue true = ENNReal.ofReal (3 / 4) := by
  simp [rrTrue, randomizedResponseLaw_apply, rrThreeFourths]

private theorem rrTrue_false : rrTrue false = ENNReal.ofReal (1 / 4) := by
  simp only [rrTrue, randomizedResponseLaw_apply, Bool.false_eq_true, ↓reduceIte, rrThreeFourths]
  norm_num

private theorem rrFalse_true : rrFalse true = ENNReal.ofReal (1 / 4) := by
  simp only [rrFalse, randomizedResponseLaw_apply, Bool.true_eq_false, ↓reduceIte, rrThreeFourths]
  norm_num

private theorem rrFalse_false : rrFalse false = ENNReal.ofReal (3 / 4) := by
  simp [rrFalse, randomizedResponseLaw_apply, rrThreeFourths]

private theorem privacyLoss_rr_true :
    privacyLoss rrTrue rrFalse true = (Real.log 3 : ℝ) := by
  have hp : rrTrue true ≠ 0 := by
    rw [rrTrue_true]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hq : rrFalse true ≠ 0 := by
    rw [rrFalse_true]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  rw [privacyLoss_of_ne_zero hp hq, rrTrue_true, rrFalse_true,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private theorem privacyLoss_rr_false :
    privacyLoss rrTrue rrFalse false = (-Real.log 3 : ℝ) := by
  have hp : rrTrue false ≠ 0 := by
    rw [rrTrue_false]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hq : rrFalse false ≠ 0 := by
    rw [rrFalse_false]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  rw [privacyLoss_of_ne_zero hp hq, rrTrue_false, rrFalse_false,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  have hdiv : ((1 / 4 : ℝ) / (3 / 4)) = (3 : ℝ)⁻¹ := by norm_num
  rw [hdiv, Real.log_inv]

private theorem pldDelta_rr_eq (ε : ℝ) :
    pldDelta (privacyLossDist rrTrue rrFalse) ε =
      ENNReal.ofReal (3 / 4) * ENNReal.ofReal (1 - Real.exp (ε - Real.log 3)) +
        ENNReal.ofReal (1 / 4) * ENNReal.ofReal (1 - Real.exp (ε + Real.log 3)) := by
  rw [privacyLossDist, pldDelta_map, tsum_fintype, Fintype.sum_bool, rrTrue_true, rrTrue_false,
    privacyLoss_rr_true, privacyLoss_rr_false, pldWeight_coe, pldWeight_coe, sub_neg_eq_add]

private theorem pldDelta_pure_zero_le_rr (ε : ℝ) :
    pldDelta (PMF.pure (0 : WithTop ℝ)) ε ≤ pldDelta (privacyLossDist rrTrue rrFalse) ε := by
  rw [← WithTop.coe_zero, pldDelta_pure_coe, pldDelta_rr_eq]
  by_cases hε : 0 ≤ ε
  · have h0 : ENNReal.ofReal (1 - Real.exp (ε - 0)) = 0 := by
      rw [sub_zero, ENNReal.ofReal_eq_zero]
      linarith [Real.one_le_exp hε]
    rw [h0]
    exact zero_le
  · have hε' : ε < 0 := not_le.mp hε
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h34 : 0 ≤ (3 / 4 : ℝ) := by norm_num
    have h14 : 0 ≤ (1 / 4 : ℝ) := by norm_num
    have h1 : 0 ≤ 1 - Real.exp (ε - Real.log 3) := by
      have : Real.exp (ε - Real.log 3) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    rw [← ENNReal.ofReal_mul h34, ← ENNReal.ofReal_mul h14]
    have hpos : (0 : ℝ) < 3 := by norm_num
    by_cases h2 : 0 ≤ 1 - Real.exp (ε + Real.log 3)
    · rw [← ENNReal.ofReal_add (mul_nonneg h34 h1) (mul_nonneg h14 h2)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [sub_zero, Real.exp_sub, Real.exp_add, Real.exp_log hpos]
      linarith
    · have hzero : ENNReal.ofReal (1 / 4 * (1 - Real.exp (ε + Real.log 3))) = 0 :=
        ENNReal.ofReal_eq_zero.mpr (by nlinarith)
      rw [hzero, add_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      have hge : 1 ≤ Real.exp (ε + Real.log 3) := by linarith
      rw [Real.exp_add, Real.exp_log hpos] at hge
      rw [sub_zero, Real.exp_sub, Real.exp_log hpos]
      linarith

private theorem isDominatingPair_rr :
    IsDominatingPair (fun _ _ => True) (randomizedResponseLaw rrThreeFourths) rrTrue rrFalse := by
  intro x y _
  cases x <;> cases y
  · rw [hockeyStickDominates_iff_pldDelta_le]
    intro ε
    rw [privacyLossDist_self]
    exact pldDelta_pure_zero_le_rr ε
  · rw [hockeyStickDominates_iff_pldDelta_le]
    intro ε
    let eNot : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
    have hmap (b : Bool) :
        randomizedResponseLaw rrThreeFourths (!b) =
          (randomizedResponseLaw rrThreeFourths b).map eNot := by
      ext a
      rw [map_equiv_apply, randomizedResponseLaw_apply, randomizedResponseLaw_apply]
      cases b <;> cases a <;> simp [eNot]
    have heq : privacyLossDist rrFalse rrTrue = privacyLossDist rrTrue rrFalse := by
      change privacyLossDist (randomizedResponseLaw rrThreeFourths (!true))
          (randomizedResponseLaw rrThreeFourths (!false)) = _
      rw [hmap true, hmap false, privacyLossDist_map_equiv]
      rfl
    change pldDelta (privacyLossDist rrFalse rrTrue) ε ≤ _
    rw [heq]
  · exact HockeyStickDominates.refl rrTrue rrFalse
  · rw [hockeyStickDominates_iff_pldDelta_le]
    intro ε
    rw [privacyLossDist_self]
    exact pldDelta_pure_zero_le_rr ε

/-- **Exact binary randomized response PLD evaluations (`p = 3 / 4`) and strict falsification**
[KoskelaJalkoPredigerHonkela2021, §3.2, p. 5]: `δ(0) = 1 / 2`, `δ(ln 2) = 1 / 4`, `δ(ln 3) = 0`,
and `randomizedResponseLaw (3 / 4)` is strictly NOT `(ln 2, 1 / 5)`-DP. -/
example :
    pldDelta (privacyLossDist rrTrue rrFalse) 0 = ENNReal.ofReal (1 / 2) ∧
      pldDelta (privacyLossDist rrTrue rrFalse) (Real.log 2) = ENNReal.ofReal (1 / 4) ∧
      pldDelta (privacyLossDist rrTrue rrFalse) (Real.log 3) = 0 ∧
      ¬ DifferentiallyPrivate (fun _ _ => True) (randomizedResponseLaw rrThreeFourths)
          (Real.log 2) (ENNReal.ofReal (1 / 5)) := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h0 : pldDelta (privacyLossDist rrTrue rrFalse) 0 = ENNReal.ofReal (1 / 2) := by
    rw [pldDelta_rr_eq, zero_sub, zero_add, Real.exp_neg, Real.exp_log h3]
    have hneg : ENNReal.ofReal (1 - (3 : ℝ)) = 0 := ENNReal.ofReal_eq_zero.mpr (by norm_num)
    rw [hneg, mul_zero, add_zero, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hlog2 : pldDelta (privacyLossDist rrTrue rrFalse) (Real.log 2) = ENNReal.ofReal (1 / 4) := by
    rw [pldDelta_rr_eq, Real.exp_sub, Real.exp_add, Real.exp_log h2, Real.exp_log h3]
    have hneg : ENNReal.ofReal (1 - (2 : ℝ) * 3) = 0 := ENNReal.ofReal_eq_zero.mpr (by norm_num)
    rw [hneg, mul_zero, add_zero, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hlog3 : pldDelta (privacyLossDist rrTrue rrFalse) (Real.log 3) = 0 := by
    rw [pldDelta_rr_eq, sub_self, Real.exp_zero, Real.exp_add, Real.exp_log h3]
    have hneg : ENNReal.ofReal (1 - (3 : ℝ) * 3) = 0 := ENNReal.ofReal_eq_zero.mpr (by norm_num)
    simp [hneg]
  refine ⟨h0, hlog2, hlog3, fun hdp => ?_⟩
  have hle := differentiallyPrivate_iff_pldDelta_le.mp hdp (x := true) (y := false) trivial
  change pldDelta (privacyLossDist rrTrue rrFalse) (Real.log 2) ≤ ENNReal.ofReal (1 / 5) at hle
  rw [hlog2, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
  linarith

/-- **Exact 2-fold PLD convolution and genuinely adaptive 2-round composition witness**:
round 0 runs randomized response on `x`, round 1 adaptively runs randomized response on `x` if
round 0 returned `true` and on `!x` otherwise. Exact 2-fold PLD convolution certifies
`(ln 3, 3 / 8)`-DP (with `3 / 8 < 1`). -/
example :
    let adaptiveRR : List Bool → Bool → PMF Bool := fun history x =>
      match history with
      | false :: _ => randomizedResponseLaw rrThreeFourths (!x)
      | _ => randomizedResponseLaw rrThreeFourths x
    pldDelta (pldPow (privacyLossDist rrTrue rrFalse) 2) (Real.log 3) = ENNReal.ofReal (3 / 8) ∧
      ENNReal.ofReal (3 / 8) < 1 ∧
      DifferentiallyPrivate (fun _ _ => True) (adaptiveComposition adaptiveRR 2)
        (Real.log 3) (ENNReal.ofReal (3 / 8)) := by
  intro adaptiveRR
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hconv :
      pldDelta (pldPow (privacyLossDist rrTrue rrFalse) 2) (Real.log 3) =
        ENNReal.ofReal (3 / 8) := by
    have hpow2 : pldPow (privacyLossDist rrTrue rrFalse) 2 =
        pldConv (privacyLossDist rrTrue rrFalse) (privacyLossDist rrTrue rrFalse) := by
      rw [pldPow_succ, pldPow_succ, pldPow_zero, pldConv_pure_zero_left]
    rw [hpow2, pldDelta, pldConv, tsum_bind_mul]
    simp_rw [tsum_map_mul, privacyLossDist, tsum_map_mul, tsum_fintype, Fintype.sum_bool,
      privacyLoss_rr_true, privacyLoss_rr_false, ← WithTop.coe_add, pldWeight_coe,
      rrTrue_true, rrTrue_false]
    have hw_tt : ENNReal.ofReal (1 - Real.exp (Real.log 3 - (Real.log 3 + Real.log 3))) =
        ENNReal.ofReal (2 / 3) := by
      rw [show Real.log 3 - (Real.log 3 + Real.log 3) = -Real.log 3 by ring, Real.exp_neg,
        Real.exp_log h3]
      norm_num
    have hw_tf : ENNReal.ofReal (1 - Real.exp (Real.log 3 - (Real.log 3 + -Real.log 3))) = 0 := by
      rw [add_neg_cancel, sub_zero, Real.exp_log h3, ENNReal.ofReal_eq_zero]
      norm_num
    have hw_ft : ENNReal.ofReal (1 - Real.exp (Real.log 3 - (-Real.log 3 + Real.log 3))) = 0 := by
      rw [neg_add_cancel, sub_zero, Real.exp_log h3, ENNReal.ofReal_eq_zero]
      norm_num
    have hw_ff : ENNReal.ofReal (1 - Real.exp (Real.log 3 - (-Real.log 3 + -Real.log 3))) = 0 := by
      rw [show Real.log 3 - (-Real.log 3 + -Real.log 3) = Real.log 3 + Real.log 3 + Real.log 3 by
        ring, Real.exp_add, Real.exp_add, Real.exp_log h3, ENNReal.ofReal_eq_zero]
      norm_num
    rw [hw_tt, hw_tf, hw_ft, hw_ff]
    simp only [mul_zero, add_zero]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hdom : ∀ history : List Bool, history.length < 2 →
      IsDominatingPair (fun _ _ => True) (adaptiveRR history) rrTrue rrFalse := by
    intro history _
    cases history with
    | nil => exact isDominatingPair_rr
    | cons b _ =>
      cases b
      · exact isDominatingPair_rr.comp Bool.not fun _ _ _ => trivial
      · exact isDominatingPair_rr
  refine ⟨hconv, ?_,
    differentiallyPrivate_adaptiveComposition_of_dominating_homog hdom hconv.le⟩
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num)

/-- **Strict optimistic/pessimistic uniform-grid separation (`Δ = 1`) and sound discretized
adaptive accounting**: since `1 < ln 3 < 2`, `floorGrid 1 (ln 3) = 1` and `ceilGrid 1 (ln 3) = 2`,
strictly separating `0 = δ_floor(1) < δ(1) < δ_ceil(1)`, and `ceilGrid 1` certifies the 2-round
adaptive mechanism via `differentiallyPrivate_adaptiveComposition_of_pessimistic`. -/
example :
    let μ := privacyLossDist rrTrue rrFalse
    pldDelta (μ.map (floorGrid 1)) 1 < pldDelta μ 1 ∧
      pldDelta μ 1 < pldDelta (μ.map (ceilGrid 1)) 1 ∧
      DifferentiallyPrivate (fun _ _ => True)
        (adaptiveComposition (fun _ => randomizedResponseLaw rrThreeFourths) 2) 1
        (pldDelta (pldPow (μ.map (ceilGrid 1)) 2) 1) := by
  intro μ
  have h1lt : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hlt2 : Real.log 3 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith
  have hfloor_pos : floorGrid 1 (Real.log 3 : WithTop ℝ) = (1 : ℝ) := by
    simp only [floorGrid, zero_lt_one, ↓reduceIte, div_one, mul_one]
    have hfl : ⌊Real.log 3⌋ = 1 := Int.floor_eq_iff.mpr ⟨by
        norm_num
        exact h1lt.le,
      by
        norm_num
        exact hlt2⟩
    simp [hfl]
  have hceil_pos : ceilGrid 1 (Real.log 3 : WithTop ℝ) = (2 : ℝ) := by
    simp only [ceilGrid, zero_lt_one, ↓reduceIte, div_one, mul_one]
    have hcl : ⌈Real.log 3⌉ = 2 := Int.ceil_eq_iff.mpr ⟨by
        norm_num
        exact h1lt,
      by
        norm_num
        exact hlt2.le⟩
    simp [hcl]
  have hfloor_neg_le : floorGrid 1 ((-Real.log 3 : ℝ) : WithTop ℝ) ≤ (1 : ℝ) :=
    (floorGrid_le 1 _).trans (WithTop.coe_le_coe.mpr (by linarith))
  have hceil_neg_le : ceilGrid 1 ((-Real.log 3 : ℝ) : WithTop ℝ) ≤ (1 : ℝ) :=
    (ceilGrid_le_add zero_le_one _).trans (by
      rw [← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by linarith))
  have hμ_val :
      pldDelta μ 1 = ENNReal.ofReal (3 / 4 * (1 - Real.exp (1 - Real.log 3))) := by
    dsimp only [μ]
    rw [pldDelta_rr_eq]
    have hneg : ENNReal.ofReal (1 - Real.exp (1 + Real.log 3)) = 0 := by
      rw [ENNReal.ofReal_eq_zero]
      linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 1 + Real.log 3)]
    rw [hneg, mul_zero, add_zero, ← ENNReal.ofReal_mul (by norm_num)]
  have hfloor_val : pldDelta (μ.map (floorGrid 1)) 1 = 0 := by
    dsimp only [μ]
    rw [pldDelta_map, privacyLossDist, tsum_map_mul, tsum_fintype, Fintype.sum_bool,
      privacyLoss_rr_true, privacyLoss_rr_false, hfloor_pos,
      pldWeight_coe_of_le (le_refl (1 : ℝ)), mul_zero, zero_add]
    have hw0 : pldWeight 1 (floorGrid 1 ((-Real.log 3 : ℝ) : WithTop ℝ)) = 0 :=
      le_antisymm ((pldWeight_mono 1 hfloor_neg_le).trans_eq (pldWeight_coe_of_le le_rfl)) zero_le
    rw [hw0, mul_zero]
  have hceil_val :
      pldDelta (μ.map (ceilGrid 1)) 1 = ENNReal.ofReal (3 / 4 * (1 - Real.exp (-1))) := by
    dsimp only [μ]
    rw [pldDelta_map, privacyLossDist, tsum_map_mul, tsum_fintype, Fintype.sum_bool,
      privacyLoss_rr_true, privacyLoss_rr_false, hceil_pos, pldWeight_coe, rrTrue_true]
    have hw0 : pldWeight 1 (ceilGrid 1 ((-Real.log 3 : ℝ) : WithTop ℝ)) = 0 :=
      le_antisymm ((pldWeight_mono 1 hceil_neg_le).trans_eq (pldWeight_coe_of_le le_rfl)) zero_le
    rw [hw0, mul_zero, add_zero, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hstrict1 : pldDelta (μ.map (floorGrid 1)) 1 < pldDelta μ 1 := by
    rw [hfloor_val, hμ_val, ENNReal.ofReal_pos]
    have hexp_lt : Real.exp (1 - Real.log 3) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  have hstrict2 : pldDelta μ 1 < pldDelta (μ.map (ceilGrid 1)) 1 := by
    rw [hμ_val, hceil_val]
    have hexp_lt : Real.exp (-1) < Real.exp (1 - Real.log 3) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hpos : 0 < 3 / 4 * (1 - Real.exp (-1)) := by
      have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      nlinarith
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by nlinarith)
  refine ⟨hstrict1, hstrict2,
    differentiallyPrivate_adaptiveComposition_of_pessimistic
      (P := fun _ => rrTrue) (Q := fun _ => rrFalse)
      (fun _ _ => isDominatingPair_rr) (fun _ => ceilGrid 1) (fun _ _ => le_ceilGrid 1) le_rfl⟩

/-- **Disjoint-support infinite privacy loss (`⊤`) witness**: `PMF.pure true` vs `PMF.pure false`
produces `privacyLossDist = PMF.pure ⊤`, `pldDelta = 1` for every `ε : ℝ`, `hockeyStick ⊤ = 1`,
and convolution preserves the unit atom at `⊤`. -/
example (ε : ℝ) :
    privacyLossDist (PMF.pure true) (PMF.pure false) = PMF.pure ⊤ ∧
      pldDelta (privacyLossDist (PMF.pure true) (PMF.pure false)) ε = 1 ∧
      hockeyStick ⊤ (PMF.pure true) (PMF.pure false) = 1 ∧
      pldConv (privacyLossDist (PMF.pure true) (PMF.pure false))
        (privacyLossDist rrTrue rrFalse) ⊤ = 1 := by
  have hpld : privacyLossDist (PMF.pure true) (PMF.pure false) = PMF.pure ⊤ := by
    rw [privacyLossDist, PMF.pure_map]
    congr 1
    exact privacyLoss_of_q_eq_zero (by simp) (by simp)
  refine ⟨hpld, by rw [hpld, pldDelta_pure_top], ?_, ?_⟩
  · rw [← privacyLossDist_top_apply, hpld, PMF.pure_apply_self]
  · rw [pldConv_top_apply, hpld, PMF.pure_apply_self, tsub_self, zero_mul, tsub_zero]

end Cslib.Privacy.PrivacyLossDistributionTests
