/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Hellinger
public import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jensen–Shannon divergence and squared Hellinger distance

Defines the Jensen–Shannon divergence in bits (`jensenShannon`) for arbitrary finite probability
mass functions, establishes its entropy decomposition (`jensenShannon_eq_entropy_sub`), and proves
the quadratic Hellinger comparison `hellingerSq p q / 2 ≤ jensenShannon p q`
(`half_hellingerSq_le_jensenShannon`).

## Main definitions

* `Cslib.Probability.PMF.jensenShannon`: Jensen–Shannon divergence in bits between two finite PMFs.

## Main results

* `Cslib.Probability.PMF.jensenShannon_eq_entropy_sub`: entropy decomposition of `jensenShannon`.
* `Cslib.Probability.PMF.half_hellingerSq_le_jensenShannon`:
  `hellingerSq p q / 2 ≤ jensenShannon p q`.
-/

public section

namespace Cslib.Probability.PMF

open Cslib.Probability Finset
open scoped ENNReal

/-! ## Jensen–Shannon divergence and squared Hellinger distance -/

/-- The Jensen–Shannon divergence (in bits) between two finite distributions `p` and `q`,
defined as the mutual information `I(B : Z)` when `B ~ Unif(Bool)` selects `p` (`false`) or
`q` (`true`). -/
noncomputable def jensenShannon {α : Type*} [Finite α] (p q : PMF α) : ℝ :=
  mutualInfo ((PMF.uniformOfFintype Bool).bind fun b ↦ (cond b q p).map (b, ·))

/-- Pointwise algebraic lower bound: for `p, q ≥ 0`,
`1/2 * (p * log₂ (2p/(p+q)) + q * log₂ (2q/(p+q))) ≥ 1/4 * (√p - √q)^2`
(using `Real.one_sub_inv_le_log_of_pos` and `log 2 ≤ 1`). -/
private theorem js_pointwise_ge_hellinger {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (Real.sqrt p - Real.sqrt q) ^ 2 / 4 ≤
      Real.negMulLog ((p + q) / 2) / Real.log 2 -
        (Real.negMulLog p + Real.negMulLog q) / (2 * Real.log 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  rcases eq_or_lt_of_le hp with rfl | hp'
  · rcases eq_or_lt_of_le hq with rfl | hq'
    · simp
    · simp only [Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt hq, zero_add, Real.negMulLog_zero]
      have h1 : Real.negMulLog (q / 2) - Real.negMulLog q / 2 = q * Real.log 2 / 2 := by
        simp only [Real.negMulLog, Real.log_div hq'.ne' (by norm_num : (2 : ℝ) ≠ 0)]
        ring
      have h2 : Real.negMulLog (q / 2) / Real.log 2 - Real.negMulLog q / (2 * Real.log 2) =
          q / 2 := by
        rw [show Real.negMulLog (q / 2) / Real.log 2 - Real.negMulLog q / (2 * Real.log 2) =
          (Real.negMulLog (q / 2) - Real.negMulLog q / 2) / Real.log 2 by ring, h1]
        field_simp [hlog2_pos.ne']
      linarith
  · rcases eq_or_lt_of_le hq with rfl | hq'
    · simp only [Real.sqrt_zero, sub_zero, Real.sq_sqrt hp, add_zero, Real.negMulLog_zero]
      have h1 : Real.negMulLog (p / 2) - Real.negMulLog p / 2 = p * Real.log 2 / 2 := by
        simp only [Real.negMulLog, Real.log_div hp'.ne' (by norm_num : (2 : ℝ) ≠ 0)]
        ring
      have h2 : Real.negMulLog (p / 2) / Real.log 2 - Real.negMulLog p / (2 * Real.log 2) =
          p / 2 := by
        rw [show Real.negMulLog (p / 2) / Real.log 2 - Real.negMulLog p / (2 * Real.log 2) =
          (Real.negMulLog (p / 2) - Real.negMulLog p / 2) / Real.log 2 by ring, h1]
        field_simp [hlog2_pos.ne']
      linarith
    · -- Both `p > 0` and `q > 0`: normalize to `u = p / (p + q)`, `a = √u`, `b = √(1 - u)`.
      set m := (p + q) / 2
      have hm : 0 < m := by positivity
      have hpm : 0 < p / m := div_pos hp' hm
      have hqm : 0 < q / m := div_pos hq' hm
      have hrhs : Real.negMulLog m / Real.log 2 -
          (Real.negMulLog p + Real.negMulLog q) / (2 * Real.log 2) =
          (p * Real.log (p / m) + q * Real.log (q / m)) / (2 * Real.log 2) := by
        simp only [Real.negMulLog, Real.log_div hp'.ne' hm.ne', Real.log_div hq'.ne' hm.ne']
        have : m = (p + q) / 2 := rfl
        rw [this]
        ring
      rw [hrhs]
      -- Use `log (p / m) = 2 * log (√(p / m)) ≥ 2 * (1 - √(m / p))`
      -- via `Real.one_sub_inv_le_log_of_pos`.
      have hsp : 0 < Real.sqrt (p / m) := Real.sqrt_pos.mpr hpm
      have hsq : 0 < Real.sqrt (q / m) := Real.sqrt_pos.mpr hqm
      have hlp : 2 * (1 - (Real.sqrt (p / m))⁻¹) ≤ Real.log (p / m) := by
        have h1 := Real.one_sub_inv_le_log_of_pos hsp
        have h2 : Real.log (p / m) = 2 * Real.log (Real.sqrt (p / m)) := by
          conv_lhs => rw [← Real.sq_sqrt hpm.le]
          rw [Real.log_pow]; norm_num
        linarith
      have hlq : 2 * (1 - (Real.sqrt (q / m))⁻¹) ≤ Real.log (q / m) := by
        have h1 := Real.one_sub_inv_le_log_of_pos hsq
        have h2 : Real.log (q / m) = 2 * Real.log (Real.sqrt (q / m)) := by
          conv_lhs => rw [← Real.sq_sqrt hqm.le]
          rw [Real.log_pow]; norm_num
        linarith
      have hsp_eq : p * (Real.sqrt (p / m))⁻¹ = Real.sqrt m * Real.sqrt p := by
        rw [Real.sqrt_div hp, inv_div, ← mul_div_assoc, mul_comm p, mul_div_assoc,
          Real.div_sqrt]
      have hsq_eq : q * (Real.sqrt (q / m))⁻¹ = Real.sqrt m * Real.sqrt q := by
        rw [Real.sqrt_div hq, inv_div, ← mul_div_assoc, mul_comm q, mul_div_assoc,
          Real.div_sqrt]
      have hstep1 : 4 * m - 2 * Real.sqrt m * (Real.sqrt p + Real.sqrt q) ≤
          p * Real.log (p / m) + q * Real.log (q / m) := by
        have hp1 : p * (2 * (1 - (Real.sqrt (p / m))⁻¹)) ≤ p * Real.log (p / m) :=
          mul_le_mul_of_nonneg_left hlp hp
        have hq1 : q * (2 * (1 - (Real.sqrt (q / m))⁻¹)) ≤ q * Real.log (q / m) :=
          mul_le_mul_of_nonneg_left hlq hq
        have hsum_eq : p * (2 * (1 - (Real.sqrt (p / m))⁻¹)) +
            q * (2 * (1 - (Real.sqrt (q / m))⁻¹)) =
            4 * m - 2 * Real.sqrt m * (Real.sqrt p + Real.sqrt q) := by
          have : 4 * m = 2 * p + 2 * q := by simp only [m]; ring
          linarith [hsp_eq, hsq_eq]
        linarith
      have hsq_le : Real.sqrt p + Real.sqrt q ≤ 2 * Real.sqrt m := by
        have h1 : (Real.sqrt p + Real.sqrt q) ^ 2 ≤ (2 * Real.sqrt m) ^ 2 := by
          have h2 : (Real.sqrt p + Real.sqrt q) ^ 2 = p + q + 2 * (Real.sqrt p * Real.sqrt q) := by
            nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq]
          have h3 : (2 * Real.sqrt m) ^ 2 = 2 * (p + q) := by
            rw [mul_pow, Real.sq_sqrt hm.le]; simp only [m]; ring
          have h4 : 2 * (Real.sqrt p * Real.sqrt q) ≤ p + q := by
            nlinarith [sq_nonneg (Real.sqrt p - Real.sqrt q), Real.sq_sqrt hp, Real.sq_sqrt hq]
          linarith
        nlinarith [Real.sqrt_nonneg p, Real.sqrt_nonneg q, Real.sqrt_nonneg m]
      have hstep2 : (Real.sqrt p - Real.sqrt q) ^ 2 / 2 ≤
          4 * m - 2 * Real.sqrt m * (Real.sqrt p + Real.sqrt q) := by
        have hdiff_mul : (4 * m - 2 * Real.sqrt m * (Real.sqrt p + Real.sqrt q)) *
            (4 * m + 2 * Real.sqrt m * (Real.sqrt p + Real.sqrt q)) =
            4 * m * (Real.sqrt p - Real.sqrt q) ^ 2 := by
          have h4m : 4 * m = 2 * (p + q) := by simp only [m]; ring
          have hsm : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
          have hsp2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp
          have hsq2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq
          calc (4 * m - 2 * Real.sqrt m * (Real.sqrt p + Real.sqrt q)) *
                (4 * m + 2 * Real.sqrt m * (Real.sqrt p + Real.sqrt q))
              = 16 * m ^ 2 - 4 * Real.sqrt m ^ 2 * (Real.sqrt p + Real.sqrt q) ^ 2 := by ring
            _ = 4 * m * (4 * m - (Real.sqrt p + Real.sqrt q) ^ 2) := by rw [hsm]; ring
            _ = 4 * m * (2 * (Real.sqrt p ^ 2 + Real.sqrt q ^ 2) -
                (Real.sqrt p + Real.sqrt q) ^ 2) := by rw [h4m, hsp2, hsq2]
            _ = 4 * m * (Real.sqrt p - Real.sqrt q) ^ 2 := by ring
        have hpos_sum : 0 < 4 * m + 2 * Real.sqrt m * (Real.sqrt p + Real.sqrt q) := by positivity
        have hle_8m : 4 * m + 2 * Real.sqrt m * (Real.sqrt p + Real.sqrt q) ≤ 8 * m := by
          have := mul_le_mul_of_nonneg_left hsq_le (show 0 ≤ 2 * Real.sqrt m by positivity)
          nlinarith [Real.sq_sqrt hm.le]
        have hnonneg : 0 ≤ 4 * m - 2 * Real.sqrt m * (Real.sqrt p + Real.sqrt q) := by
          have := mul_le_mul_of_nonneg_left hsq_le (show 0 ≤ 2 * Real.sqrt m by positivity)
          nlinarith [Real.sq_sqrt hm.le]
        nlinarith [mul_le_mul_of_nonneg_left hle_8m hnonneg]
      have hnum : (Real.sqrt p - Real.sqrt q) ^ 2 / 2 ≤
          p * Real.log (p / m) + q * Real.log (q / m) := hstep2.trans hstep1
      have hdiv : ((Real.sqrt p - Real.sqrt q) ^ 2 / 2) / (2 * Real.log 2) ≤
          (p * Real.log (p / m) + q * Real.log (q / m)) / (2 * Real.log 2) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      have hcmp : (Real.sqrt p - Real.sqrt q) ^ 2 / 4 ≤
          ((Real.sqrt p - Real.sqrt q) ^ 2 / 2) / (2 * Real.log 2) := by
        rw [div_div, show 2 * (2 * Real.log 2) = 4 * Real.log 2 by ring]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      exact hcmp.trans hdiv

/-- Explicit entropy formula for Jensen–Shannon divergence:
`JS(p, q) = H((p + q) / 2) - (H(p) + H(q)) / 2`. -/
theorem jensenShannon_eq_entropy_sub {α : Type*} [Finite α] (p q : PMF α) :
    jensenShannon p q =
      entropy ((PMF.uniformOfFintype Bool).bind fun b ↦ cond b q p) -
        (entropy p + entropy q) / 2 := by
  have hmix : ((PMF.uniformOfFintype Bool).bind fun b ↦ (cond b q p).map (b, ·)).map Prod.snd =
      (PMF.uniformOfFintype Bool).bind fun b ↦ cond b q p := by
    rw [PMF.map_bind]
    refine congrArg _ (funext fun b ↦ ?_)
    rw [PMF.map_comp]
    exact PMF.map_id (cond b q p)
  rw [jensenShannon, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, hmix,
    conditionalEntropy_bind_pair]
  simp only [Fintype.sum_bool, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, Bool.cond_true, Bool.cond_false]
  ring

/-- Jensen–Shannon divergence (in bits) is at least half the squared Hellinger distance:
`hellingerSq p q / 2 ≤ jensenShannon p q`. -/
theorem half_hellingerSq_le_jensenShannon {α : Type*} [Finite α] (p q : PMF α) :
    hellingerSq p q / 2 ≤ jensenShannon p q := by
  let _ := Fintype.ofFinite α
  have hjs := jensenShannon_eq_entropy_sub p q
  rw [hjs, hellingerSq_eq_sum, entropy_eq_sum, entropy_eq_sum, entropy_eq_sum]
  have hsum_eq :
      (∑ a : α, Real.negMulLog
          (((PMF.uniformOfFintype Bool).bind fun b ↦ cond b q p) a).toReal) / Real.log 2 -
        ((∑ a : α, Real.negMulLog (p a).toReal) / Real.log 2 +
          (∑ a : α, Real.negMulLog (q a).toReal) / Real.log 2) / 2 =
        ∑ a : α, (Real.negMulLog (((p a).toReal + (q a).toReal) / 2) / Real.log 2 -
          (Real.negMulLog (p a).toReal + Real.negMulLog (q a).toReal) / (2 * Real.log 2)) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib]
    have hpt (a : α) :
        (((PMF.uniformOfFintype Bool).bind fun b ↦ cond b q p) a).toReal =
          ((p a).toReal + (q a).toReal) / 2 := by
      rw [bind_apply_toReal, Fintype.sum_bool]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, Bool.cond_true, Bool.cond_false]
      ring
    simp_rw [hpt]
    ring
  rw [hsum_eq, show (∑ a : α, (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) ^ 2) / 2 / 2 =
      ∑ a : α, (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) ^ 2 / 4 by
    rw [← Finset.sum_div]; ring]
  exact Finset.sum_le_sum fun a _ ↦
    js_pointwise_ge_hellinger ENNReal.toReal_nonneg ENNReal.toReal_nonneg

end Cslib.Probability.PMF
