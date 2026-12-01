/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Debate
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect

/-!
# Lower bounds on the acceptance of a proposer's attack, one round at a time

The attacks of `CopyChain.lean` and `TwoBlock.lean` bound from below the probability that the
verifier of `Debate.run` accepts, by induction on the rounds left. Each step of the induction is
one round in which the proposer's claim is known and the coin from its side is uniform, so that
the bit of the round is `true` with exactly the claimed probability.

## Main results

* `Cslib.Interactive.Debate.le_evalWith_runFrom_succ`: if a bound `g` on the acceptance
  probability holds after the round for each value of the bit, and an abort in this round is
  accepted at least as often, then the round is worth the mean of `g` under the claimed probability.
* `Cslib.Interactive.Debate.attackBound_step`: one round of a block in which the proposer claims
  `δ` where the true probability is `0`, for the potential of the two-block attacks.
-/

public section

namespace Cslib.Interactive.Debate

open OracleComp (sumHandler)
open scoped ENNReal

/-- One round with a known claim and a uniform coin from the proposer's side: if `g` bounds the
acceptance probability after the round, and an abort is accepted at least that often, then the
round is worth the mean of `g` under the claimed probability. The challenger decides after the
bit is set, as in Figure 1. -/
theorem le_evalWith_runFrom_succ {law : List Bool → PMF Bool} (P : Params)
    [NeZero P.grid] (A : Proposer P.grid) (B : Challenger P.grid) (n : ℕ)
    (history : History P.grid) (stateA stateA' : A.State) (stateB : B.State)
    (claim : Fin (P.grid + 1))
    (hclaim : OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
      ((A.claim history).run stateA) = PMF.pure (claim, stateA'))
    (hcoin : OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (A.coin history claim) =
      Probability.PMF.uniformOfFintype (ZMod P.grid))
    (g : Bool → ℝ≥0∞)
    (hab : ∀ bit, g bit ≤
      OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (verdict P history.bits claim) true)
    (hnext : ∀ coinA coinB stateB', g (coinBit claim coinA coinB) ≤
      OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
        (runFrom P A B n (⟨claim, coinA, coinB⟩ :: history) stateA' stateB') true) :
    (claim.val : ℝ≥0∞) / P.grid * g true + (1 - (claim.val : ℝ≥0∞) / P.grid) * g false ≤
      OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
        (runFrom P A B (n + 1) history stateA stateB) true := by
  simp only [runFrom, OracleComp.evalWith_bind,
    apply_ite (OracleComp.evalWith (sumHandler ProbComp.unifOracle law)), hclaim, hcoin,
    PMF.pure_bind]
  refine Probability.PMF.le_bind_apply_on_support _ fun coinA _ => ?_
  rw [PMF.bind_apply]
  have htrue := map_coinBit_uniformOfFintype_right claim coinA
  have hfalse := map_coinBit_uniformOfFintype_right_false claim coinA
  calc _ = ∑' coinB, Probability.PMF.uniformOfFintype (ZMod P.grid) coinB *
        g (coinBit claim coinA coinB) := by
        rw [← Probability.PMF.tsum_map_mul (Probability.PMF.uniformOfFintype (ZMod P.grid))
          (fun coinB => coinBit claim coinA coinB) g, tsum_bool, hfalse, htrue, add_comm]
    _ ≤ _ := tsum_le_tsum fun coinB => mul_le_mul_right ?_ _
  refine Probability.PMF.le_bind_apply_on_support _ fun r _ => ?_
  by_cases hr : r.1 = true
  · simp only [hr, ↓reduceIte]
    exact hab _
  · simp only [hr]
    exact hnext coinA coinB r.2

/-- One more round of a block in which a proposer claims `δ` where the true probability is `0`:
the bound `s (a + a (1 - (1 - δ) ^ (j + 1)))` with `j + 1` rounds left is at most its value after
the round, `s (2 a)` if the bit is `true` and the bound with `j` rounds left if not. The attacks on
the two-block machine and on the signed two-block machine use it. -/
theorem attackBound_step {s a δ : ℝ≥0∞} (hδ : δ ≤ 1) (j : ℕ) :
    s * (a + a * (1 - (1 - δ) ^ (j + 1))) ≤
      δ * (s * (2 * a)) + (1 - δ) * (s * (a + a * (1 - (1 - δ) ^ j))) := by
  have h1 : 1 - δ + δ = 1 := tsub_add_cancel_of_le hδ
  calc s * (a + a * (1 - (1 - δ) ^ (j + 1)))
      ≤ s * (a * (1 - δ + δ) + a * ((1 - δ) * (1 - (1 - δ) ^ j) + δ)) := by
        rw [h1, mul_one]
        gcongr
        exact ENNReal.one_sub_pow_succ_le hδ j
    _ = _ := by ring

end Cslib.Interactive.Debate
