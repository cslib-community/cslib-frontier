/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.CDHGame
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.BFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.CDHHitBridge
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.CDHTargetBridge
import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Reduction

/-!
# `BF-ROM` Threshold-CDH Reductions for Salted Threshold OPRF Pseudorandomness

Proves the concrete `(P, T)`-`BF-ROM` reduction from salted `t`-out-of-`n` threshold OPRF
evaluation-hitting (`saltedThreshOPRFHitExperiment`) and adaptive pseudorandomness
(`saltedThreshOPRFRealExperiment` vs. `saltedThreshOPRFIdealExperiment`) against any static corrupt
coalition `I subseteq J` (`J.card = params.threshold < t`) to the trapdoor-free Bellare-Rogaway
threshold CDH target game `saltedThreshOPRFCDHGame`.

The reduction combines:
1. Exact bit-fixing oracle factorization (`OracleFactor.toPMF_bind_restrictHashIn_combine`) and
   zero-loss Shamir/Feldman share simulation (`CDHHitBridge.bfrom_hit_le_sum_fdh`) into
   `SaltedFDH.bfrom_saltedFdh_le` on the restricted `hashIn` oracle.
2. Exact target-game equivalence for every `y != 0` plus `Pr[y = 0] = 1 / |G|`
   (`CDHTargetBridge.avg_fdhTarget_le_cdhGame`).
3. The direct evaluation-hitting bound `BFROM.bfrom_saltedThreshOPRF_hit_le` and zero-query bound
   `BFROM.succProbability_saltedThreshOPRFHit_zero_queries`.

All bounds handle `P = 0`, `T = 0`, `q = 0`, `|Salt| = 1`, and even empty input domain `IsEmpty X`
cleanly (collapsing to `0` for `Hit` and `P / |Salt|` for `Real` vs. `Ideal` at `T = 0`).

**Scope disclosure:** The CDH-conditioned reductions in this module and their conditional `AI-ROM`,
pure-ROM, and asymptotic lifts are intermediate reduction steps without an adversary efficiency
class or reduction efficiency certificate; standalone computational CDH hardness is tracked
separately in `#25914`.

## Main results

* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.bfrom_saltedThreshOPRFHit_cdh_le`: concrete `(P, T)`-
  `BF-ROM` evaluation-hitting bound via `saltedThreshOPRFCDHGame`.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.bfrom_saltedThreshOPRF_cdh_le`: concrete `(P, T)`-
  `BF-ROM` adaptive threshold OPRF pseudorandomness bound via `saltedThreshOPRFCDHGame`.
-/

namespace Cslib.Crypto.AIROM.SaltedThresholdOPRF

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open Cslib.Crypto.Protocols.SecretSharing
open scoped Probability

section MainCDH

variable {F Party G Salt X Out State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype X] [DecidableEq X] [Fintype Out] [Nonempty Out]

omit [DecidableEq Party] in
private theorem saltedThreshOPRFHit_eq_false_of_isEmpty {P q : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (hX : IsEmpty X)
    (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) :
    Game.succProbability (bfromGame O (saltedThreshOPRFHitExperiment params I g q) B) = 0 := by
  have hgame : bfromGame O (saltedThreshOPRFHitExperiment params I g q) B = PMF.pure false := by
    simp only [bfromGame, evalAgainstOracle, saltedThreshOPRFHitExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (congrArg (PMF.bind _) (funext fun _ => (congrArg (PMF.bind _) (funext fun _ =>
      (congrArg (PMF.bind _) (funext fun _ => (congrArg (PMF.bind _) (funext fun _ =>
        (congrArg (PMF.bind _) (funext fun ⟨⟨_, chal⟩, _⟩ => by
          cases chal with
          | none => simp [run_pure, ProbComp.eval_pure]
          | some xStar => exact hX.elim xStar)).trans (PMF.bind_const _ _))).trans
        (PMF.bind_const _ _))).trans (PMF.bind_const _ _))).trans
      (PMF.bind_const _ _))).trans (PMF.bind_const _ _)
  simp [hgame, Game.succProbability]

/-- **BF-ROM Salted Threshold OPRF Evaluation-Hitting Reduction to `saltedThreshOPRFCDHGame`.**
Against any `P`-bit-fixing oracle `O` and static corrupt coalition `I subseteq J`
(`J.card = params.threshold < t`), every adaptive `q`-partial-evaluation-query adversary `B` making
at most `T` random-oracle queries per round satisfies
`Pr[Hit] <= ((q + 2) * T) * (P / |Salt| + ((q + 1) * (3 * T) + 1) / |G| + ((q + 1) * (3 * T)) *
Pr[saltedThreshOPRFCDHGame])`. Handles `P = 0`, `T = 0`, `q = 0`, `|Salt| = 1`, and empty `X`. -/
public theorem bfrom_saltedThreshOPRFHit_cdh_le {P q T : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold)
    (g : G) (hg : Function.Bijective fun k : F => k • g)
    (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedThreshOPRFHitExperiment params I g q) B) : ℝ) ≤
      (((q + 2) * T : ℕ) : ℝ) *
        ((P : ℝ) / (Fintype.card Salt : ℝ) +
          (((q + 1) * (3 * T) + 1 : ℕ) : ℝ) / (Fintype.card G : ℝ) +
          (((q + 1) * (3 * T) : ℕ) : ℝ) *
            (Game.succProbability (saltedThreshOPRFCDHGame params I J hIJ g q T O B) : ℝ)) := by
  by_cases hT : 0 < T
  · by_cases hX : Nonempty X
    · obtain ⟨xDummy⟩ := hX
      have hOut_pos : (0 : ℝ) < (((q + 2) * T : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.succ_pos (q + 1)) hT
      have hsum := bfrom_hit_le_sum_fdh (q := q) params I J hIJ hJ g xDummy O hB
      let fdhP (idxOut : Fin ((q + 2) * T)) (H_aux : SaltedThreshOPRFDomain Salt X G →
          OPRFOReply G Out) : ℝ :=
        (Game.succProbability (bfromGame (restrictHashIn O) (saltedFdhExp blsPerm q)
          (oprfToFdh params I J hIJ g q H_aux idxOut.val xDummy B)) : ℝ)
      let tgtP (idxOut : Fin ((q + 2) * T)) (H_aux : SaltedThreshOPRFDomain Salt X G →
          OPRFOReply G Out) : ℝ :=
        (Game.succProbability (saltedFdhTargetInvertGame (fun s => blsPerm s) q (3 * T)
          (restrictHashIn O) (oprfToFdh params I J hIJ g q H_aux idxOut.val xDummy B)) : ℝ)
      have hfdh (idxOut : Fin ((q + 2) * T)) (H_aux) : fdhP idxOut H_aux ≤
          ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G : ℝ)) +
            (((q + 1) * (3 * T) : ℕ) : ℝ) * tgtP idxOut H_aux :=
        bfrom_saltedFdh_le (q := q) blsPerm (restrictHashIn O)
          (oprfToFdh params I J hIJ g q H_aux idxOut.val xDummy B)
          (isQueryBounded_oprfToFdh hT params I J hIJ g q H_aux idxOut.val xDummy hB)
      have hinner (idxOut : Fin ((q + 2) * T)) :
          ∑ H_aux, (O.toPMF H_aux).toReal * fdhP idxOut H_aux ≤
            ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G : ℝ)) +
              (((q + 1) * (3 * T) : ℕ) : ℝ) * ∑ H_aux, (O.toPMF H_aux).toReal * tgtP idxOut H_aux
          := by
        refine (Finset.sum_le_sum fun H_aux _ =>
          mul_le_mul_of_nonneg_left (hfdh idxOut H_aux) ENNReal.toReal_nonneg).trans_eq ?_
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Probability.PMF.sum_toReal,
          one_mul, mul_left_comm (O.toPMF _).toReal, ← Finset.mul_sum]
      have hstep : ∑ idxOut, ∑ H_aux, (O.toPMF H_aux).toReal * fdhP idxOut H_aux ≤
          (((q + 2) * T : ℕ) : ℝ) * ((P : ℝ) / (Fintype.card Salt : ℝ) +
            1 / (Fintype.card G : ℝ)) + (((q + 1) * (3 * T) : ℕ) : ℝ) *
            ∑ idxOut, ∑ H_aux, (O.toPMF H_aux).toReal * tgtP idxOut H_aux := by
        refine (Finset.sum_le_sum fun idxOut _ => hinner idxOut).trans_eq ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
      have havg := mul_le_mul_of_nonneg_left
        (avg_fdhTarget_le_cdhGame (q := q) hT params I J hIJ g hg xDummy O B) hOut_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hOut_pos.ne', one_mul] at havg
      have hcomb := hsum.trans (hstep.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left havg (by positivity))))
      refine hcomb.trans_eq ?_
      push_cast
      ring
    · have hEmpty : IsEmpty X := not_nonempty_iff.mp hX
      rw [saltedThreshOPRFHit_eq_false_of_isEmpty params I g hEmpty O B]
      positivity
  · have hT0 : T = 0 := Nat.eq_zero_of_not_pos hT
    subst hT0
    rw [succProbability_saltedThreshOPRFHit_zero_queries params I g O hB]
    simp

/-- **BF-ROM Salted Threshold OPRF Adaptive Pseudorandomness Reduction to
`saltedThreshOPRFCDHGame`.** Against any `P`-bit-fixing oracle `O` and static corrupt coalition
`I subseteq J` (`J.card = params.threshold < t`), every adaptive `q`-partial-evaluation-query
adversary `B` making at most `T` random-oracle queries per round has distinguishing advantage at
most `(((q + 2) * T + 1) * P) / |Salt| + ((q + 2) * T * ((q + 1) * (3 * T) + 1)) / |G| +
((q + 2) * T * ((q + 1) * (3 * T))) * Pr[saltedThreshOPRFCDHGame]`. Collapses cleanly to
`P / |Salt|` at `T = 0`, and handles `P = 0`, `q = 0`, `|Salt| = 1`, and empty `X`. -/
public theorem bfrom_saltedThreshOPRF_cdh_le {P q T : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold)
    (g : G) (hg : Function.Bijective fun k : F => k • g)
    (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedThreshOPRFRealExperiment params I g q) B)
      (bfromGame O (saltedThreshOPRFIdealExperiment params I g q) B) : ℝ) ≤
      ((((q + 2) * T + 1 : ℕ) : ℝ) * (P : ℝ)) / (Fintype.card Salt : ℝ) +
        (((q + 2) * T * ((q + 1) * (3 * T) + 1) : ℕ) : ℝ) / (Fintype.card G : ℝ) +
        (((q + 2) * T * ((q + 1) * (3 * T)) : ℕ) : ℝ) *
          (Game.succProbability (saltedThreshOPRFCDHGame params I J hIJ g q T O B) : ℝ) := by
  have h1 := bfrom_saltedThreshOPRF_hit_le (q := q) params I g O B
  have h2 := bfrom_saltedThreshOPRFHit_cdh_le (q := q) params I J hIJ hJ g hg O B hB
  refine (h1.trans (add_le_add le_rfl h2)).trans_eq ?_
  push_cast
  ring

end MainCDH

end Cslib.Crypto.AIROM.SaltedThresholdOPRF
