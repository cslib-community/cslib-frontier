/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.ICSignature.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.InputConsistency.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Sacrifice.Concrete

/-!
# Concrete tests for MPC IC signatures, input consistency, and triple sacrificing

Exercises `ICSignature.Concrete`, `InputConsistency.Concrete`, and `Sacrifice.Concrete` on prime
fields `ZMod 5` and `ZMod 7` with zero `False` or refutable premises.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Tests

open Cslib.Probability Cslib.Crypto
open Cslib.Crypto.Protocols.MPC.ICSignature
open Cslib.Crypto.Protocols.MPC.InputConsistency
open Cslib.Crypto.Protocols.MPC.Sacrifice
open Cslib.Crypto.Protocols.MPC.SPDZ
open scoped NNReal

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### ICSignature concrete instantiations (`q = 5, 7`, `k = 2`) -/

theorem icsig_receiverPrivacy_zmod5 :
    Game.IndistinguishableWithin
      (icGenViewGame (fun _ => 5) (fun _ => (2 : ZMod 5)))
      (icGenViewGame (fun _ => 5) (fun _ => (4 : ZMod 5)))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  icGen_receiverPrivacy_indistinguishableWithin _ _ _ _

theorem icsig_unblinded_broken_zmod5 :
    ¬ Game.IndistinguishableWithin
      (icUnblindedCheckGame (fun _ => 5) (fun _ => (2 : ZMod 5)))
      (icUnblindedCheckGame (fun _ => 5) (fun _ => (4 : ZMod 5)))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_icUnblindedCheckGame_indistinguishableWithin_lt (fun _ => 5) 0 ()
    (by decide) trivial (by norm_num)

theorem icsig_forge_zmod5 :
    Game.SuccWithin (icForgeUnitsConcreteGame (fun _ => 5) (fun _ => ⟨1, 2⟩))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  simpa only [show (((5 - 1 : ℕ) : ℝ≥0)⁻¹) = (1 / 4 : ℝ≥0) by norm_num] using
    icForgeUnits_succWithin (fun _ => 5) (fun _ => ⟨1, 2⟩) (fun (_ : ℕ) (_ : Unit) _ => True)

theorem icsig_forge_zmod5_sharp :
    ¬ Game.SuccWithin (icForgeUnitsConcreteGame (fun _ => 5) (fun _ => ⟨1, 2⟩))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 8 : ℝ≥0)) :=
  not_icForgeUnits_succWithin_lt (fun _ => 5) (fun _ => ⟨1, 2⟩) 0 () trivial (by norm_num)

theorem icsig_batchForge_zmod5_k2 :
    Game.SuccWithin (icBatchForgeUnitsGame (fun _ => 5) (fun _ => 2) (fun _ => (1 : ZMod 5)))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 16 : ℝ≥0)) := by
  simpa only [show ((((5 - 1) ^ 2 : ℕ) : ℝ≥0)⁻¹) = (1 / 16 : ℝ≥0) by norm_num] using
    icBatchForgeUnits_succWithin (fun _ => 5) (fun _ => 2) (fun _ => (1 : ZMod 5))
      (fun (_ : ℕ) (_ : Unit) _ => True)

theorem icsig_dealerCheck_zmod7 :
    Game.SuccWithin (dealerCheckCheatGame (fun _ => 7)
        (fun _ => ⟨1, 2⟩) (fun _ => ⟨3, 1⟩))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 7 : ℝ≥0)) := by
  simpa only [show (((7 : ℕ) : ℝ≥0)⁻¹) = (1 / 7 : ℝ≥0) by norm_num] using
    dealerCheckCheat_succWithin (fun _ => 7)
      (fun _ => ⟨1, 2⟩) (fun _ => ⟨3, 1⟩)
      (fun _ => by simp only [CheckVec.Verify]; decide) (fun (_ : ℕ) (_ : Unit) _ => True)

theorem icsig_dealerCheck_zmod7_sharp :
    ¬ Game.SuccWithin (dealerCheckCheatGame (fun _ => 7)
        (fun _ => ⟨1, 2⟩) (fun _ => ⟨3, 1⟩))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 14 : ℝ≥0)) :=
  not_dealerCheckCheat_succWithin_lt (fun _ => 7)
    (fun _ => ⟨1, 2⟩) (fun _ => ⟨3, 1⟩) 0 ()
    (by simp only [CheckVec.Verify]; decide) trivial (by norm_num)

theorem icsig_dealerCheckTranscript_zmod7_honest :
    Game.IndistinguishableWithin
      (dealerCheckTranscriptRealGame (fun _ => 7) (fun _ => ⟨1, 2⟩) (fun _ => ⟨3, 0⟩))
      (dealerCheckTranscriptSimGame (fun _ => 7) (fun _ => ⟨3, 0⟩))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  dealerCheckTranscript_indistinguishableWithin (fun _ => 7)
    (fun _ => ⟨1, 2⟩) (fun _ => ⟨3, 0⟩) (fun _ => by simp only [CheckVec.Verify]; decide) _

theorem icsig_dealerCheckTranscript_zmod7_cheat_broken :
    ¬ Game.IndistinguishableWithin
      (dealerCheckTranscriptRealGame (fun _ => 7) (fun _ => ⟨1, 2⟩) (fun _ => ⟨3, 1⟩))
      (dealerCheckTranscriptSimGame (fun _ => 7) (fun _ => ⟨3, 1⟩))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_dealerCheckTranscript_indistinguishableWithin_lt (fun _ => 7)
    (fun _ => ⟨1, 2⟩) (fun _ => ⟨3, 1⟩) 0 ()
    (by simp only [CheckVec.Verify]; decide) trivial (by rw [lt_tsub_iff_left]; norm_num)

/-! ### InputConsistency concrete instantiations (`q = 5, 7`, `k = 2`) -/

theorem inputcons_idealBitCheck_zmod5 :
    Game.IndistinguishableWithin
      (naiveBitCheckIdealConcreteGame (fun _ => 5) false)
      (naiveBitCheckIdealConcreteGame (fun _ => 5) true)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  naiveBitCheckIdealLR_indistinguishableWithin _ _

theorem inputcons_realBitCheck_shiftOne_broken_zmod5 :
    ¬ Game.IndistinguishableWithin
      (naiveBitCheckRealConcreteGame (fun _ => 5) false)
      (naiveBitCheckRealConcreteGame (fun _ => 5) true)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_naiveBitCheckRealLR_indistinguishableWithin_lt (fun _ => 5) 0 ()
    (by decide) trivial (by norm_num)

theorem inputcons_idealBitCheckGuess_zmod5 :
    Game.SuccWithin (naiveBitCheckIdealGuessConcreteGame (fun _ => 5))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  naiveBitCheckIdealGuess_succWithin _ _

theorem inputcons_realBitCheckGuess_shiftOne_broken_zmod5 :
    ¬ Game.SuccWithin (naiveBitCheckRealGuessConcreteGame (fun _ => 5))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_naiveBitCheckRealGuess_succWithin_lt (fun _ => 5) 0 ()
    (by decide) trivial (by norm_num)

theorem inputcons_vecLinearComb_zmod7 :
    Game.SuccWithin (vecLinearCombCheckAdvGame (fun _ => 7) (fun _ => 2) (fun _ _ => 3))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 7 : ℝ≥0)) := by
  simpa only [show (((7 : ℕ) : ℝ≥0)⁻¹) = (1 / 7 : ℝ≥0) by norm_num] using
    vecLinearCombCheck_succWithin (fun _ => 7) (fun _ => 2) (fun _ _ => 3)
      (fun (_ : ℕ) (_ : Unit) _ => True)

theorem inputcons_vecLinearComb_zmod7_sharp :
    ¬ Game.SuccWithin (vecLinearCombCheckAdvGame (fun _ => 7) (fun _ => 2) (fun _ _ => 3))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 14 : ℝ≥0)) :=
  not_vecLinearCombCheck_succWithin_lt (fun _ => 7) (fun _ => 2) (fun _ _ => 3)
    0 () (by decide) trivial (by norm_num)

theorem inputcons_vecBatchMac_zmod5 :
    Game.SuccWithin (vecBatchMacCheckAdvGame (fun _ => 5) (fun _ => 2) (fun _ _ => 1))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (2 / 5 : ℝ≥0)) :=
  vecBatchMacCheck_succWithin (fun _ => 5) (fun _ => 2) (fun _ _ => 1)
    (fun (_ : ℕ) (_ : Unit) _ => True)

theorem inputcons_vecBatchMac_zmod5_sharp_above_one_fifth :
    ¬ Game.SuccWithin (spdzBatchMacTamperGame (fun _ => 5) (fun _ => 2) (fun _ _ => 1))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 5 : ℝ≥0)) :=
  not_spdzBatchMacTamper_succWithin_lt (fun _ => 5) (fun _ => 2) (fun _ _ => 1)
    0 () (by decide) trivial (by norm_num)

/-! ### Sacrifice concrete instantiations (`q = 5, 7`, `k = 2`) -/

theorem sacrifice_soundness_zmod5 :
    Game.SuccWithin
      (sacrificeCheckAdvGame (fun _ => 5) (fun _ => 2) (fun _ => 3) (fun _ => 2))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 5 : ℝ≥0)) := by
  simpa only [show (((5 : ℕ) : ℝ≥0)⁻¹) = (1 / 5 : ℝ≥0) by norm_num] using
    sacrificeCheck_succWithin (fun _ => 5) (fun _ => 2) (fun _ => 3) (fun _ => 2)
      (fun _ => by decide) (fun (_ : ℕ) (_ : Unit) _ => True)

theorem sacrifice_soundness_zmod5_sharp :
    ¬ Game.SuccWithin
      (sacrificeCheckAdvGame (fun _ => 5) (fun _ => 2) (fun _ => 3) (fun _ => 2))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 10 : ℝ≥0)) :=
  not_sacrificeCheck_succWithin_lt (fun _ => 5)
    (fun _ => 2) (fun _ => 3) (fun _ => 2) 0 () (by decide) trivial (by norm_num)

theorem sacrifice_batch_zmod7_k2_sharp :
    ¬ Game.SuccWithin
      (sacrificeBatchCheckAdvGame (fun _ => 7) (fun _ => 2) (fun _ => 2) (fun _ => 3) (fun _ => 0))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 100 : ℝ≥0)) :=
  not_sacrificeBatchCheck_succWithin_lt (fun _ => 7) (fun _ => 2)
    (fun _ => 2) (fun _ => 3) (fun _ => 0) 0 () (by decide) trivial (by norm_num)

theorem sacrifice_adaptive_broken_zmod5 :
    ¬ Game.SuccWithin
      (sacrificeAdaptiveTripleGame (fun _ => 5) (fun _ => 2) (fun _ => 3) (fun _ => 2))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_sacrificeAdaptiveTriple_succWithin_lt (fun _ => 5)
    (fun _ => 2) (fun _ => 3) (fun _ => 2) 0 () trivial (by norm_num)

theorem sacrifice_transcript_sim_zmod7 :
    Game.IndistinguishableWithin
      (sacrificeTranscriptRealGame (fun _ => 7) (fun _ => 2) (fun _ => 3) (fun _ => 6)
        (fun _ => 4))
      (sacrificeTranscriptSimGame (fun _ => 7))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  sacrificeTranscript_indistinguishableWithin (fun _ => 7)
    (fun _ => 2) (fun _ => 3) (fun _ => 6) (fun _ => 4) (fun _ => by decide) _

theorem sacrifice_transcript_invalid_broken_zmod7 :
    ¬ Game.IndistinguishableWithin
      (sacrificeExposedTranscriptGame (fun _ => 7) (fun _ => 2) (fun _ => 3) (fun _ => 0)
        (fun _ => 4))
      (sacrificeZeroTauSimGame (fun _ => 7))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_sacrificeTranscript_indistinguishableWithin_lt (fun _ => 7)
    (fun _ => 2) (fun _ => 3) (fun _ => 0) (fun _ => 4)
    0 () (by decide) (by decide) trivial (by norm_num)

/-- Zero two-party SPDZ authenticated share over `ZMod 5` for concrete MAC tests. -/
def zeroAuthShare5 : AuthShare 5 2 :=
  ⟨0, ![0, 0], ![0, 0]⟩

theorem valid_zeroAuthShare5 (alpha : ZMod 5) : zeroAuthShare5.Valid alpha := by
  simp [zeroAuthShare5, AuthShare.Valid, AuthShare.macSum, AuthShare.secret, Fin.sum_univ_two]

theorem sacrifice_authTamper_zmod5 :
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

theorem sacrifice_authTamper_zmod5_sharp :
    ¬ Game.SuccWithin
      (authSacrificeTamperGame (fun _ => 5) (fun _ => 2) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ _ => zeroAuthShare5) (fun _ _ => zeroAuthShare5)
        (fun _ _ => zeroAuthShare5) (fun _ _ => zeroAuthShare5))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 10 : ℝ≥0)) :=
  not_authSacrificeTamper_succWithin_lt (fun _ => 5) (fun _ => 2)
    (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (fun _ _ => zeroAuthShare5) (fun _ _ => zeroAuthShare5)
    (fun _ _ => zeroAuthShare5) (fun _ _ => zeroAuthShare5)
    (fun _ alpha => ⟨valid_zeroAuthShare5 alpha, valid_zeroAuthShare5 alpha,
      valid_zeroAuthShare5 alpha, valid_zeroAuthShare5 alpha⟩)
    0 () trivial (by norm_num)

end Cslib.Crypto.Protocols.MPC.Tests
