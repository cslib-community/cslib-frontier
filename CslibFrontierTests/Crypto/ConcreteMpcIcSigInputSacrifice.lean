/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.ICSignature.Concrete
import CslibFrontier.Crypto.Protocols.MPC.InputConsistency.Concrete
import CslibFrontier.Crypto.Protocols.MPC.Sacrifice.Concrete

/-!
# Concrete Tests for MPC IC Signatures, Input Consistency, and Triple Sacrificing

Exercises `ICSignature.Concrete`, `InputConsistency.Concrete`, and `Sacrifice.Concrete` on prime
fields `ZMod 5` and `ZMod 7` with matching positive bounds and exact sharpness/separation
counterexamples on the same games.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteMpcIcSigInputSacrifice

open Cslib.Probability Cslib.Crypto
open Cslib.Crypto.Protocols.MPC.ICSignature
open Cslib.Crypto.Protocols.MPC.InputConsistency
open Cslib.Crypto.Protocols.MPC.Sacrifice
open Cslib.Crypto.Protocols.MPC.SPDZ
open scoped NNReal

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem not_succWithin_of_lt {Adv Res : Type*} {game : Adv → ℕ → Game}
    {Within : ℕ → Res → Adv → Prop} {ε : ℕ → Res → ℝ≥0} (n : ℕ) (r : Res) (A : Adv)
    (hw : Within n r A) (hlt : ε n r < Game.succProbability (game A n)) :
    ¬ Game.SuccWithin game Within ε :=
  fun h => not_le_of_gt hlt (h n r A hw)

private theorem check30_verify : (⟨3, 0⟩ : CheckVec 7).Verify ⟨1, 2⟩ := by
  simp only [CheckVec.Verify]
  decide

private theorem check31_not_verify : ¬ (⟨3, 1⟩ : CheckVec 7).Verify ⟨1, 2⟩ := by
  simp only [CheckVec.Verify]
  decide

/-! ### ICSignature concrete instantiations (`q = 5, 7`, `k = 2`) -/

private theorem icsig_unblinded_broken_zmod5 :
    ¬ Game.IndistinguishableWithin
      (icUnblindedCheckGame (fun _ => 5) (fun _ => (2 : ZMod 5)))
      (icUnblindedCheckGame (fun _ => 5) (fun _ => (4 : ZMod 5)))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  Game.IndistinguishableWithin.not_of_lt 0 () _ trivial
    ((by norm_num : (1 / 2 : ℝ≥0) < 1).trans_eq
      (advantage_icUnblindedCheckGame_eq_one (fun _ => 5) (by decide)).symm)

private theorem icsig_forge_zmod5 :
    Game.SuccWithin (icForgeUnitsConcreteGame (fun _ => 5) (fun _ => ⟨1, 2⟩))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  simpa only [show (((5 - 1 : ℕ) : ℝ≥0)⁻¹) = (1 / 4 : ℝ≥0) by norm_num] using
    icForgeUnits_succWithin (fun _ => 5) (fun _ => ⟨1, 2⟩) (fun (_ : ℕ) (_ : Unit) _ => True)

private theorem icsig_forge_zmod5_sharp :
    ¬ Game.SuccWithin (icForgeUnitsConcreteGame (fun _ => 5) (fun _ => ⟨1, 2⟩))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 8 : ℝ≥0)) :=
  not_succWithin_of_lt 0 () _ trivial
    ((by norm_num : (1 / 8 : ℝ≥0) < (((5 - 1 : ℕ) : ℝ≥0)⁻¹)).trans_eq
      (succProbability_icForgeUnitsConcreteGame_const (q := fun _ => 5)
        (fun _ => ⟨1, 2⟩) 0).symm)

private theorem icsig_batchForge_zmod5_k2 :
    Game.SuccWithin (icBatchForgeUnitsGame (fun _ => 5) (fun _ => 2) (fun _ => (1 : ZMod 5)))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 16 : ℝ≥0)) := by
  simpa only [show ((((5 - 1) ^ 2 : ℕ) : ℝ≥0)⁻¹) = (1 / 16 : ℝ≥0) by norm_num] using
    icBatchForgeUnits_succWithin (fun _ => 5) (fun _ => 2) (fun _ => (1 : ZMod 5))
      (fun (_ : ℕ) (_ : Unit) _ => True)

private theorem icsig_dealerCheck_zmod7 :
    Game.SuccWithin (dealerCheckCheatGame (fun _ => 7)
        (fun _ => ⟨1, 2⟩) (fun _ => ⟨3, 1⟩))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 7 : ℝ≥0)) := by
  simpa only [show (((7 : ℕ) : ℝ≥0)⁻¹) = (1 / 7 : ℝ≥0) by norm_num] using
    dealerCheckCheat_succWithin (fun _ => 7)
      (fun _ => ⟨1, 2⟩) (fun _ => ⟨3, 1⟩)
      (fun _ => check31_not_verify) (fun (_ : ℕ) (_ : Unit) _ => True)

private theorem icsig_dealerCheck_zmod7_sharp :
    ¬ Game.SuccWithin (dealerCheckCheatGame (fun _ => 7)
        (fun _ => ⟨1, 2⟩) (fun _ => ⟨3, 1⟩))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 14 : ℝ≥0)) :=
  not_succWithin_of_lt 0 () _ trivial
    ((by norm_num : (1 / 14 : ℝ≥0) < ((7 : ℕ) : ℝ≥0)⁻¹).trans_eq
      (succProbability_dealerCheckCheatGame_const (fun _ => 7)
        (fun _ => ⟨1, 2⟩) (fun _ => ⟨3, 1⟩) check31_not_verify).symm)

private theorem icsig_dealerCheckZeroChallenge_zmod7_broken :
    ¬ Game.SuccWithin (dealerCheckZeroChallengeGame (fun _ => 7)
        (fun _ => ⟨1, 2⟩) (fun _ => ⟨3, 1⟩))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_succWithin_of_lt 0 () _ trivial
    ((by norm_num : (1 / 2 : ℝ≥0) < 1).trans_eq
      (succProbability_dealerCheckZeroChallengeGame_const (fun _ => 7)
        (fun _ => ⟨1, 2⟩) (fun _ => ⟨3, 1⟩) 0).symm)

private theorem icsig_dealerCheckTranscript_zmod7_honest :
    Game.IndistinguishableWithin
      (dealerCheckTranscriptRealGame (fun _ => 7) (fun _ => ⟨1, 2⟩) (fun _ => ⟨3, 0⟩))
      (dealerCheckTranscriptSimGame (fun _ => 7) (fun _ => ⟨3, 0⟩))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  dealerCheckTranscript_indistinguishableWithin (fun _ => 7)
    (fun _ => ⟨1, 2⟩) (fun _ => ⟨3, 0⟩) (fun _ => check30_verify) _

private theorem icsig_dealerCheckTranscript_zmod7_cheat_broken :
    ¬ Game.IndistinguishableWithin
      (dealerCheckTranscriptRealGame (fun _ => 7) (fun _ => ⟨1, 2⟩) (fun _ => ⟨3, 1⟩))
      (dealerCheckTranscriptSimGame (fun _ => 7) (fun _ => ⟨3, 1⟩))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hlt : (1 / 2 : ℝ≥0) < 1 - ((7 : ℕ) : ℝ≥0)⁻¹ := by
    rw [lt_tsub_iff_left]
    norm_num
  exact Game.IndistinguishableWithin.not_of_lt 0 () _ trivial
    (hlt.trans_eq
      (advantage_dealerCheckTranscript_cheat (fun _ => 7)
        (fun _ => ⟨1, 2⟩) (fun _ => ⟨3, 1⟩) check31_not_verify).symm)

/-! ### InputConsistency concrete instantiations (`q = 5, 7`, `k = 2`) -/

private theorem inputcons_realBitCheck_shiftOne_broken_zmod5 :
    ¬ Game.IndistinguishableWithin
      (naiveBitCheckRealConcreteGame (fun _ => 5) false)
      (naiveBitCheckRealConcreteGame (fun _ => 5) true)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  Game.IndistinguishableWithin.not_of_lt 0 () _ trivial
    ((by norm_num : (1 / 2 : ℝ≥0) < 1).trans_eq
      (advantage_naiveBitCheckRealConcreteGame_shiftOne (q := fun _ => 5) (n := 0)
        (by decide)).symm)

private theorem inputcons_realBitCheckGuess_shiftOne_broken_zmod5 :
    ¬ Game.SuccWithin (naiveBitCheckRealGuessConcreteGame (fun _ => 5))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_succWithin_of_lt 0 () _ trivial
    ((by norm_num : (1 / 2 : ℝ≥0) < 1).trans_eq
      (succProbability_naiveBitCheckRealGuess_shiftOne (q := fun _ => 5) (n := 0)
        (by decide)).symm)

private theorem inputcons_vecLinearComb_zmod7 :
    Game.SuccWithin (vecLinearCombCheckAdvGame (fun _ => 7) (fun _ => 2) (fun _ _ => 3))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 7 : ℝ≥0)) := by
  simpa only [show (((7 : ℕ) : ℝ≥0)⁻¹) = (1 / 7 : ℝ≥0) by norm_num] using
    vecLinearCombCheck_succWithin (fun _ => 7) (fun _ => 2) (fun _ _ => 3)
      (fun (_ : ℕ) (_ : Unit) _ => True)

private theorem inputcons_vecLinearComb_zmod7_sharp :
    ¬ Game.SuccWithin (vecLinearCombCheckAdvGame (fun _ => 7) (fun _ => 2) (fun _ _ => 3))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 14 : ℝ≥0)) :=
  not_succWithin_of_lt 0 () _ trivial
    ((by norm_num : (1 / 14 : ℝ≥0) < ((7 : ℕ) : ℝ≥0)⁻¹).trans_eq
      (succProbability_vecLinearCombCheckAdvGame_const (fun _ => 7) (fun _ => 2)
        (fun _ _ => 3) (by decide)).symm)

private theorem inputcons_vecBatchMac_zmod5 :
    Game.SuccWithin (vecBatchMacCheckAdvGame (fun _ => 5) (fun _ => 2) (fun _ _ => 1))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (2 / 5 : ℝ≥0)) :=
  vecBatchMacCheck_succWithin (fun _ => 5) (fun _ => 2) (fun _ _ => 1)
    (fun (_ : ℕ) (_ : Unit) _ => True)

private theorem inputcons_vecBatchMac_zmod5_sharp_above_one_fifth :
    ¬ Game.SuccWithin (vecBatchMacCheckAdvGame (fun _ => 5) (fun _ => 2) (fun _ _ => 1))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 5 : ℝ≥0)) :=
  not_succWithin_of_lt 0 () _ trivial
    ((by norm_num : (1 / 5 : ℝ≥0) < ((2 * 5 - 1 : ℕ) : ℝ≥0) / (5 : ℝ≥0) ^ 2).trans_eq
      (succProbability_vecBatchMacCheckAdvGame_const (fun _ => 5) (fun _ => 2)
        (fun _ _ => 1) (by decide)).symm)

/-! ### Sacrifice concrete instantiations (`q = 5, 7`, `k = 2`) -/

private theorem sacrifice_soundness_zmod5 :
    Game.SuccWithin
      (sacrificeCheckAdvGame (fun _ => 5) (fun _ => 2) (fun _ => 3) (fun _ => 2))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 5 : ℝ≥0)) := by
  simpa only [show (((5 : ℕ) : ℝ≥0)⁻¹) = (1 / 5 : ℝ≥0) by norm_num] using
    sacrificeCheck_succWithin (fun _ => 5) (fun _ => 2) (fun _ => 3) (fun _ => 2)
      (fun _ => by decide) (fun (_ : ℕ) (_ : Unit) _ => True)

private theorem sacrifice_soundness_zmod5_sharp :
    ¬ Game.SuccWithin
      (sacrificeCheckAdvGame (fun _ => 5) (fun _ => 2) (fun _ => 3) (fun _ => 2))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 10 : ℝ≥0)) :=
  not_succWithin_of_lt 0 () _ trivial
    ((by norm_num : (1 / 10 : ℝ≥0) < ((5 : ℕ) : ℝ≥0)⁻¹).trans_eq
      (succProbability_sacrificeCheckAdvGame_const (fun _ => 5)
        (fun _ => 2) (fun _ => 3) (fun _ => 2) (by decide)).symm)

private theorem sacrifice_batch_zmod7_k2_sharp :
    ¬ Game.SuccWithin
      (sacrificeBatchCheckAdvGame (fun _ => 7) (fun _ => 2) (fun _ => 2) (fun _ => 3) (fun _ => 0))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 100 : ℝ≥0)) :=
  not_succWithin_of_lt 0 () _ trivial
    ((by norm_num : (1 / 100 : ℝ≥0) < (((7 : ℕ) : ℝ≥0)⁻¹) ^ 2).trans_eq
      (succProbability_sacrificeBatchCheckAdvGame_const (fun _ => 7) (fun _ => 2)
        (fun _ => 2) (fun _ => 3) (fun _ => 0) (by decide)).symm)

private theorem sacrifice_adaptive_broken_zmod5 :
    ¬ Game.SuccWithin
      (sacrificeAdaptiveTripleGame (fun _ => 5) (fun _ => 2) (fun _ => 3) (fun _ => 2))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_succWithin_of_lt 0 () _ trivial
    ((by norm_num : (1 / 2 : ℝ≥0) < 1).trans_eq
      (succProbability_sacrificeAdaptiveTripleGame_cheat (fun _ => 5)
        (fun _ => 2) (fun _ => 3) (fun _ => 2) 0).symm)

private theorem sacrifice_transcript_sim_zmod7 :
    Game.IndistinguishableWithin
      (sacrificeTranscriptRealGame (fun _ => 7) (fun _ => 2) (fun _ => 3) (fun _ => 6)
        (fun _ => 4))
      (sacrificeTranscriptSimGame (fun _ => 7))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  sacrificeTranscript_indistinguishableWithin (fun _ => 7)
    (fun _ => 2) (fun _ => 3) (fun _ => 6) (fun _ => 4) (fun _ => by decide) _

private theorem sacrifice_transcript_invalid_broken_zmod7 :
    ¬ Game.IndistinguishableWithin
      (sacrificeTranscriptRealGame (fun _ => 7) (fun _ => 2) (fun _ => 3) (fun _ => 0)
        (fun _ => 4))
      (sacrificeTranscriptSimGame (fun _ => 7))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  Game.IndistinguishableWithin.not_of_lt 0 () _ trivial
    ((by norm_num : (1 / 2 : ℝ≥0) < 1).trans_eq
      (advantage_sacrificeTranscriptGame_cheat (fun _ => 7)
        (fun _ => 2) (fun _ => 3) (fun _ => 0) (fun _ => 4) (by decide) (by decide)).symm)

private def zeroAuthShare5 : AuthShare 5 2 :=
  ⟨0, ![0, 0], ![0, 0]⟩

private theorem valid_zeroAuthShare5 (alpha : ZMod 5) : zeroAuthShare5.Valid alpha := by
  simp [zeroAuthShare5, AuthShare.Valid, AuthShare.macSum, AuthShare.secret, Fin.sum_univ_two]

private theorem sacrifice_authTamper_zmod5 :
    Game.SuccWithin
      (authSacrificeTamperGame (fun _ => 5) (fun _ => 2) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ _ => zeroAuthShare5) (fun _ _ => zeroAuthShare5)
        (fun _ _ => zeroAuthShare5) (fun _ _ => zeroAuthShare5))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 5 : ℝ≥0)) := by
  simpa only [show (((5 : ℕ) : ℝ≥0)⁻¹) = (1 / 5 : ℝ≥0) by norm_num] using
    authSacrificeTamper_succWithin (fun _ => 5) (fun _ => 2)
      (fun _ => 1) (fun _ => 0) (fun _ => 0)
      (fun _ _ => zeroAuthShare5) (fun _ _ => zeroAuthShare5)
      (fun _ _ => zeroAuthShare5) (fun _ _ => zeroAuthShare5)
      (fun _ alpha => ⟨valid_zeroAuthShare5 alpha, valid_zeroAuthShare5 alpha,
        valid_zeroAuthShare5 alpha, valid_zeroAuthShare5 alpha⟩)
      (fun (_ : ℕ) (_ : Unit) _ => True)

private theorem sacrifice_authTamper_zmod5_sharp :
    ¬ Game.SuccWithin
      (authSacrificeTamperGame (fun _ => 5) (fun _ => 2) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ _ => zeroAuthShare5) (fun _ _ => zeroAuthShare5)
        (fun _ _ => zeroAuthShare5) (fun _ _ => zeroAuthShare5))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 10 : ℝ≥0)) :=
  not_succWithin_of_lt 0 () _ trivial
    ((by norm_num : (1 / 10 : ℝ≥0) < ((5 : ℕ) : ℝ≥0)⁻¹).trans_eq
      (succProbability_authSacrificeTamperGame_const (fun _ => 5) (fun _ => 2)
        (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ _ => zeroAuthShare5) (fun _ _ => zeroAuthShare5)
        (fun _ _ => zeroAuthShare5) (fun _ _ => zeroAuthShare5)
        (fun alpha => ⟨valid_zeroAuthShare5 alpha, valid_zeroAuthShare5 alpha,
          valid_zeroAuthShare5 alpha, valid_zeroAuthShare5 alpha⟩)).symm)

end CslibFrontierTests.Crypto.ConcreteMpcIcSigInputSacrifice
