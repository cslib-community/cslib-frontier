/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.MPC.OTCommitment.Concrete
import CslibFrontier.Tactic.Negligible

/-!
# Concrete OT commitment security and tightness tests

Instantiates the concrete `Game.SuccWithin`, `Game.IndistinguishableWithin`, query-budget, and
certified `IsOraclePPTOn` tightness theorems from
`CslibFrontier/Crypto/Protocols/MPC/OTCommitment/Concrete.lean` on concrete schedules and
adaptive strategies, with no `False` or refutable hypotheses.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteMpcOtCommitYao

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.MPC OTCommitment
open Cslib.Crypto.Protocols.Commitment Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Binding bound and tight constant-table attack -/

example : Game.SuccWithin (bindingExperiment (fun n => n + 1))
    (fun (_ _ : ℕ) _ => True) (fun n _ => (2 : ℝ≥0)⁻¹ ^ (n + 1)) :=
  bindingGame_succWithin (fun n => n + 1) _

theorem bindingGuess_4_succProbability :
    Game.succProbability (bindingGame (bindingGuessAdversary 4).sender 4
      (bindingGuessAdversary 4).initial (bindingGuessAdversary 4).finish) =
    (1 / 16 : ℝ≥0) := by
  rw [succProbability_bindingGuessAdversary_eq 4]
  norm_num

example : ¬ Game.SuccWithin (bindingExperiment (fun n => n + 1))
    (fun (_ _ : ℕ) _ => True) (fun _ _ => (1 / 20 : ℝ≥0)) := by
  refine not_bindingGame_succWithin_lt (fun n => n + 1) _ _ 3 0 trivial ?_
  norm_num

example : ¬ Game.SuccWithin (bindingExperiment (fun n => 2 * n))
    (fun (_ _ : ℕ) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine not_bindingGame_succWithin_lt (fun n => 2 * n) _ _ 0 0 trivial ?_
  norm_num

/-! ### 2. Extraction & complete/serial sender bounds and tight `halfFlipSenderProgram` -/

example : Game.IndistinguishableWithin (extractionRealGame (fun n => 2 * n))
    (extractionIdealGame (fun n => 2 * n)) (fun (_ _ : ℕ) _ => True)
    (fun n _ => (2 : ℝ≥0)⁻¹ ^ n) := by
  intro n r adv hw
  have hcount : 2 * n - (2 * n) / 2 = n := by omega
  simpa only [hcount] using extraction_indistinguishableWithin (fun m => 2 * m)
    (fun (_ _ : ℕ) _ => True) n r adv hw

example : Game.IndistinguishableWithin (completeSenderRealGame (fun n => n))
    (completeSenderIdealGame (fun n => n)) (fun (_ _ : ℕ) _ => True)
    (fun n _ => (2 : ℝ≥0)⁻¹ ^ (n - n / 2)) :=
  completeSender_indistinguishableWithin (fun n => n) _

example : Game.IndistinguishableWithin (serialSenderRealGame (fun n => n))
    (completeSenderIdealGame (fun n => n)) (fun (_ _ : ℕ) _ => True)
    (fun n _ => (2 : ℝ≥0)⁻¹ ^ (n - n / 2)) :=
  serialSender_indistinguishableWithin (fun n => n) _

example : (halfFlipSenderProgram 4).IsQueryBounded 6 :=
  isQueryBounded_halfFlipSenderProgram 4

example : IsOraclePPTOn encUnary (encFinite Unit) halfFlipSenderProgram :=
  halfFlipSenderProgram_isOraclePPT

example : Game.advantage
    ((ProbComp.eval (completeSenderReal 3 (halfFlipSenderProgram 3))).bind halfFlipDistinguisher)
    ((ProbComp.eval (completeSenderIdeal 3 (halfFlipSenderProgram 3))).bind
      halfFlipDistinguisher) = (1 / 4 : ℝ≥0) := by
  rw [advantage_completeSender_halfFlipSenderProgram 3]
  norm_num

example : Game.advantage
    (((Serial.world 4).eval (Serial.senderAdapter 4 (halfFlipSenderProgram 4))).bind
      halfFlipDistinguisher)
    ((ProbComp.eval (completeSenderIdeal 4 (halfFlipSenderProgram 4))).bind
      halfFlipDistinguisher) = (1 / 4 : ℝ≥0) := by
  rw [advantage_serialSender_halfFlipSenderProgram 4]
  norm_num

example : ¬ Game.IndistinguishableWithin (completeSenderRealGame (fun n => n))
    (completeSenderIdealGame (fun n => n))
    (fun m r adv => (adv m).program.IsQueryBounded r)
    (fun _ _ => (1 / 5 : ℝ≥0)) := by
  refine not_completeSender_withinQueries_lt (fun n => n) _ 3 5 (by omega) ?_
  norm_num

example : ¬ Game.IndistinguishableWithin (serialSenderRealGame (fun n => 2 * n))
    (completeSenderIdealGame (fun n => 2 * n))
    (fun m r adv =>
      ∃ _ : IsOraclePPTOn encUnary (encFinite Unit)
          (fun j => (adv j).program >>= fun _ => pure ()),
        ProbOracleComp.IsQueryBounded (adv m).program r)
    (fun _ _ => (1 / 5 : ℝ≥0)) := by
  refine not_serialSender_withinTimeAndQueries_lt (fun n => 2 * n) (by fun_prop) _ 2 6
    (by omega) ?_
  norm_num

example (adv : (n : ℕ) → CompleteSenderChallenge) :
    Negligible (fun n => Game.advantage
      (serialSenderRealGame (fun m => 2 * m) adv n)
      (completeSenderIdealGame (fun m => 2 * m) adv n)) :=
  serialSender_two_mul_negligible_of_concrete adv

/-! ### 3. Corrupted-receiver equivocation and serial world bridge -/

private noncomputable def adaptiveSlotReceiver : Receiver Bool where
  choose _ prev := pure (if prev then 3 else 0, prev)
  receive _ answer := pure answer

example (k : ℕ → ℕ) (b : Bool)
    (finish : (n : ℕ) → (Fin (k n) → Fin 4 × Bool) → Bool → Opening (k n) → PMF Bool)
    (D : Bool → Game) :
    Game.advantage
      (equivocationRealGame k (fun n =>
        { State := Bool
          Output := Bool
          receiver := adaptiveSlotReceiver
          bit := b
          initState := false
          finish := finish n
          distinguisher := D }) 2)
      (equivocationIdealGame k (fun n =>
        { State := Bool
          Output := Bool
          receiver := adaptiveSlotReceiver
          bit := b
          initState := false
          finish := finish n
          distinguisher := D }) 2) ≤ 0 :=
  equivocation_indistinguishableWithin k (fun (_ _ : ℕ) _ => True) 2 0 _ trivial

example : Game.IndistinguishableWithin (serialReceiverRealGame (fun n => n))
    (serialReceiverIdealGame (fun n => n)) (fun (_ _ : ℕ) _ => True) (fun _ _ => 0) :=
  serialReceiver_indistinguishableWithin (fun n => n) _

end CslibFrontierTests.Crypto.ConcreteMpcOtCommitYao
