/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.MPC.OTCommitment.Concrete

/-!
# Concrete OT commitment security and tightness tests

Concrete boundary and numerical checks (`k = 0`, odd `k = 3`, even `k = 4`, adaptive corrupted
receiver) exercising `CslibFrontier.Crypto.Protocols.MPC.OTCommitment.Concrete`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteMpcOtCommitment

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.MPC.OTCommitment
open Cslib.Crypto.Protocols.Commitment
open scoped NNReal

/-! ### 1. Binding numerical and `k = 0` boundary checks -/

private theorem bindingGuess_4_succProbability :
    Game.succProbability (bindingGame (bindingGuessAdversary 4).sender 4
      (bindingGuessAdversary 4).initial (bindingGuessAdversary 4).finish) =
    (1 / 16 : ℝ≥0) := by
  rw [succProbability_bindingGuessAdversary_eq 4]
  norm_num

example : ¬ Game.SuccWithin (bindingExperiment (fun n => 2 * n))
    (fun (_ _ : ℕ) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro hsucc
  have hle := hsucc 0 0 (fun m => bindingGuessAdversary (2 * m)) trivial
  dsimp only [bindingExperiment] at hle
  rw [succProbability_bindingGuessAdversary_eq 0] at hle
  exact not_lt_of_ge hle (by norm_num)

/-! ### 2. Extraction odd/even `halfFlipSenderProgram` and query-bounded refutation -/

example : Game.advantage
    ((ProbComp.eval (completeSenderReal 3 (halfFlipSenderProgram 3))).bind halfFlipDistinguisher)
    ((ProbComp.eval (completeSenderIdeal 3 (halfFlipSenderProgram 3))).bind
      halfFlipDistinguisher) = (1 / 4 : ℝ≥0) := by
  rw [advantage_completeSender_halfFlipSenderProgram 3]
  norm_num

example : Game.advantage
    (serialSenderRealGame (fun _ => 4)
      (fun _ =>
        { Output := Unit
          program := halfFlipSenderProgram 4
          distinguisher := halfFlipDistinguisher }) 0)
    (completeSenderIdealGame (fun _ => 4)
      (fun _ =>
        { Output := Unit
          program := halfFlipSenderProgram 4
          distinguisher := halfFlipDistinguisher }) 0) = (1 / 4 : ℝ≥0) := by
  rw [serialSenderRealGame_eq_completeSenderRealGame]
  dsimp only [completeSenderRealGame, completeSenderIdealGame]
  rw [advantage_completeSender_halfFlipSenderProgram 4]
  norm_num

example : ¬ Game.IndistinguishableWithin (completeSenderRealGame (fun n => n))
    (completeSenderIdealGame (fun n => n))
    (fun m r adv => (adv m).program.IsQueryBounded r)
    (fun _ _ => (1 / 5 : ℝ≥0)) := by
  refine not_completeSender_withinQueries_lt (fun n => n) _ 3 5 (by omega) ?_
  norm_num

/-! ### 3. Adaptive corrupted-receiver equivocation check -/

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

end CslibFrontierTests.Crypto.ConcreteMpcOtCommitment
