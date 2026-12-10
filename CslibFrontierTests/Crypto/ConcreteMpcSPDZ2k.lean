/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.SPDZ2kConcrete

/-!
# Concrete tests for `SPDZ2kConcrete`

Non-vacuous witnesses exercising single-opening `1 / 2 ^ s` bounds, high-bit `1 / 2` separation,
`(s + 5) / (4 * 2 ^ s)` batch and authentic `SPDZ.PartyCheckInput` soundness bounds, quantitative
comparison against `(s + 1) / 2 ^ s`, and universal `halfShiftErr` tightness and refutations.
-/

set_option linter.privateModule false

namespace Cslib.Crypto.Protocols.ConcreteMpcSPDZ2kTests

open Cslib.Crypto Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC.SPDZ
open Cslib.Crypto.Protocols.MPC.SPDZ2k
open scoped ENNReal NNReal

private theorem nontrivial_Within (κ : ℕ) (r : ℕ) (A : Bool) :
    (fun _ _ _ => True : ℕ → ℕ → Bool → Prop) κ r A := trivial

/-! ### 1. Single-opening `1 / 2 ^ s` bounds and `1 / 2` high-bit separation -/

example :
    let adv : SPDZ2kSingleAdv 4 4 := ⟨3, 5⟩
    adv.err = 3 ∧ adv.deltaShift = 5 ∧
      Game.succProbability (ProbComp.eval (ringSingleOpeningGame 4 4 adv.err adv.deltaShift)) ≤
        ((2 : ℝ≥0) ^ 4)⁻¹ := by
  refine ⟨rfl, rfl, succProbability_ringSingleOpeningGame_le (k := 4) (s := 4) (by decide) 5⟩

example :
    let strat : Bool → ∀ _ : ℕ, SPDZ2kSingleAdv 4 4 := fun _ _ => ⟨3, 0⟩
    Game.SuccWithin
      (fun A κ => ProbComp.eval (ringSingleOpeningGame 4 4 (strat A κ).err (strat A κ).deltaShift))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 16) := by
  intro strat
  have h := ringSingleOpening_succWithin (k := fun _ => 4) (s := fun _ => 4)
    strat (fun _ (_ : Unit) _ => True) (fun _ _ _ _ => by decide)
  simpa only [show ((2 : ℝ≥0) ^ 4)⁻¹ = (1 : ℝ≥0) / 16 by norm_num] using h

example :
    Game.succProbability (ProbComp.eval (ringSingleOpeningGame 4 4 1 0)) = 1 / 16 ∧
      Game.succProbability (ProbComp.eval (ringSingleOpeningGame 3 2 1 0)) = 1 / 4 := by
  constructor
  · simpa only [show ((2 : ℝ≥0) ^ 4)⁻¹ = (1 : ℝ≥0) / 16 by norm_num] using
      succProbability_ringSingleOpeningGame_one_zero (k := 4) (s := 4) (by omega)
  · simpa only [show ((2 : ℝ≥0) ^ 2)⁻¹ = (1 : ℝ≥0) / 4 by norm_num] using
      succProbability_ringSingleOpeningGame_one_zero (k := 3) (s := 2) (by omega)

example :
    let strat : Bool → ∀ _ : ℕ, SPDZ2kSingleAdv 4 4 := fun _ _ => ⟨1, 0⟩
    ¬ Game.SuccWithin
        (fun A κ =>
          ProbComp.eval (ringSingleOpeningGame 4 4 (strat A κ).err (strat A κ).deltaShift))
        (fun κ r A => nontrivial_Within κ r A = trivial) (fun _ _ => (1 : ℝ≥0) / 32) := by
  intro strat
  exact not_ringSingleOpening_succWithin_lt (k := fun _ => 4) (s := fun _ => 4)
    strat (fun κ r A => nontrivial_Within κ r A = trivial) (fun _ _ => (1 : ℝ≥0) / 32)
    0 0 true rfl (by omega) rfl (by norm_num)

example :
    let e : ZMod (2 ^ (4 + 4)) := ((2 ^ (4 + 4 - 1) : ℕ) : ZMod (2 ^ (4 + 4)))
    plaintextHom 4 4 e = 0 ∧
      Game.succProbability (ProbComp.eval (ringSingleOpeningGame 4 4 e 0)) = 1 / 2 :=
  succProbability_ringSingleOpeningGame_highBit_eq (k := 4) (s := 4) (by omega)

example :
    let e : ZMod (2 ^ (4 + 4)) := ((2 ^ (4 + 4 - 1) : ℕ) : ZMod (2 ^ (4 + 4)))
    let strat : Bool → ∀ _ : ℕ, SPDZ2kSingleAdv 4 4 := fun _ _ => ⟨e, 0⟩
    ¬ Game.SuccWithin
        (fun A κ =>
          ProbComp.eval (ringSingleOpeningGame 4 4 (strat A κ).err (strat A κ).deltaShift))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3) := by
  intro e strat
  exact not_ringSingleOpening_unconstrained_succWithin_lt (k := fun _ => 4) (s := fun _ => 4)
    strat (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3) 0 () true trivial
    (by omega) rfl (by norm_num)

/-! ### 2. Batch, stateful, and authentic `SPDZ.PartyCheckInput` soundness bounds -/

example :
    let adv : SPDZ2kBatchAdv 4 4 2 := ⟨![1, 0], fun chi => (chi 0).cast⟩
    adv.err 0 = 1 ∧ adv.deltaShift (fun _ => 2) = 2 ∧
      Game.succProbability (ProbComp.eval
        (ringMacCheckSoundnessGame 4 4 2 adv.err adv.deltaShift)) ≤
        ((4 : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ 4) := by
  refine ⟨rfl, rfl, ?_⟩
  exact succProbability_ringMacCheckSoundnessGame_le ⟨0, by decide⟩ _

example :
    let strat : Bool → ∀ _ : ℕ, SPDZ2kBatchAdv 4 4 2 := fun _ _ => ⟨![1, 0], fun _ => 0⟩
    Game.SuccWithin
      (fun A κ => ProbComp.eval
        (ringMacCheckSoundnessGame 4 4 2 (strat A κ).err (strat A κ).deltaShift))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (9 : ℝ≥0) / 64) := by
  intro strat
  have h := spdz2kMacCheck_succWithin (k := fun _ => 4) (s := fun _ => 4) (T := fun _ => 2)
    strat (fun _ (_ : Unit) _ => True) (fun _ _ _ _ => ⟨0, by decide⟩)
  simpa only [show (((4 : ℕ) : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ 4) = (9 : ℝ≥0) / 64 by norm_num] using h

example :
    let adv : SPDZ2kStatefulAdv 4 4 2 := constSPDZ2kAdv ![1, 0] (fun chi => (chi 0).cast)
    adv.State = Unit ∧ adv.err () 0 = 1 ∧ adv.deltaShift () (fun _ => 3) = 3 ∧
      ProbComp.eval adv.adv = PMF.pure () ∧
      Game.succProbability (ProbComp.eval
        (ringMacCheckSoundnessAdvGame 4 4 2 adv.adv adv.err adv.deltaShift)) ≤
        ((4 : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ 4) := by
  refine ⟨rfl, rfl, rfl, ProbComp.eval_pure (), ?_⟩
  exact succProbability_ringMacCheckSoundnessAdvGame_le _ _ _

example :
    let strat : Bool → ∀ _ : ℕ, SPDZ2kStatefulAdv 4 4 2 :=
      fun _ _ => constSPDZ2kAdv ![1, 0] (fun _ => 0)
    Game.SuccWithin
      (fun A κ => ProbComp.eval
        (ringMacCheckSoundnessAdvGame 4 4 2
          (strat A κ).adv (strat A κ).err (strat A κ).deltaShift))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (9 : ℝ≥0) / 64) := by
  intro strat
  have h := spdz2kMacCheckAdv_succWithin (k := fun _ => 4) (s := fun _ => 4) (T := fun _ => 2)
    strat (fun _ (_ : Unit) _ => True)
  simpa only [show (((4 : ℕ) : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ 4) = (9 : ℝ≥0) / 64 by norm_num] using h

private def testAuthenticAdv : SPDZ2kAuthenticAdv 4 4 2 2 where
  corrKey := 17
  trueSecrets := ![5, 11]
  shares alpha l :=
    { delta := 0
      valShares := ![if l = 0 then 5 else 11, 0]
      macShares := ![((alpha.cast : ZMod 256) + 17) * (if l = 0 then 5 else 11), 0] }
  hsecret alpha l := by fin_cases l <;> simp [AuthShare.secret]
  opened := ![⟨5 + 8, 0⟩, ⟨11, 0⟩]
  inp alpha chi i :=
    { opened := ![⟨5 + 8, 0⟩, ⟨11, 0⟩]
      macShares := fun l =>
        if i = 0 then ((alpha.cast : ZMod 256) + 17) * (if l = 0 then 5 else 11) else 0
      keyShare := if i = 0 then alpha.cast else 17
      weights := fun l => (chi l).cast }
  hauth alpha chi :=
    { opened_eq := fun _ => rfl
      weights_eq := fun _ => rfl
      macShares_eq := fun i l => by fin_cases i <;> rfl
      delta_eq := fun l => by fin_cases l <;> rfl
      sum_keyShare := by simp
      valid_shares := fun l => by
        fin_cases l <;> simp [AuthShare.Valid, AuthShare.macSum, AuthShare.secret] }
  herr := ⟨0, by decide⟩
  deltaOpen _ := 0

example :
    testAuthenticAdv.corrKey = 17 ∧
      testAuthenticAdv.trueSecrets 0 = 5 ∧
      (testAuthenticAdv.shares 1 0).secret = 5 ∧
      testAuthenticAdv.hsecret 1 0 = rfl ∧
      (testAuthenticAdv.opened 0).value = 13 ∧
      (testAuthenticAdv.inp 1 (fun _ => 2) 1).keyShare = 17 ∧
      testAuthenticAdv.deltaOpen (fun _ => 0) = 0 ∧
      Game.succProbability (ProbComp.eval (ringMacCheckAuthenticGame 4 4 2 2 testAuthenticAdv)) ≤
        (9 : ℝ≥0) / 64 := by
  have _ := testAuthenticAdv.hauth
  have _ := testAuthenticAdv.herr
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have h := succProbability_ringMacCheckAuthenticGame_le testAuthenticAdv
  simpa only [show (((4 : ℕ) : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ 4) = (9 : ℝ≥0) / 64 by norm_num] using h

example :
    Game.SuccWithin
      (fun (_ : Bool) _ => ProbComp.eval (ringMacCheckAuthenticGame 4 4 2 2 testAuthenticAdv))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (9 : ℝ≥0) / 64) := by
  have h := ringMacCheckAuthentic_succWithin (Adversary := Bool) (k := fun _ => 4)
    (s := fun _ => 4) (n := fun _ => 2) (T := fun _ => 2)
    (fun _ _ => testAuthenticAdv) (fun _ (_ : Unit) _ => True)
  simpa only [show (((4 : ℕ) : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ 4) = (9 : ℝ≥0) / 64 by norm_num] using h

/-! ### 3. Comparison with `(s + 1) / 2 ^ s` and universal `halfShiftErr` tightness -/

example :
    (((1 : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ 1) < ((1 : ℝ≥0) + 1) / (2 : ℝ≥0) ^ 1) ∧
      (((4 : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ 4) < ((4 : ℝ≥0) + 1) / (2 : ℝ≥0) ^ 4) ∧
      (((4 : ℝ) + 1) / (2 : ℝ) ^ 4 - ((4 : ℝ) + 5) / (4 * (2 : ℝ) ^ 4) =
        (3 * (4 : ℝ) - 1) / (4 * (2 : ℝ) ^ 4)) := by
  exact ⟨by simpa using batchSoundnessBound_lt_cramer (s := 1) (by omega),
    by simpa using batchSoundnessBound_lt_cramer (s := 4) (by omega),
    cramer_sub_batchSoundnessBound_eq 4⟩

example :
    halfShiftErr 4 4 2 = ![8, 0] ∧
      halfShiftErr 3 2 3 = ![4, 0, 0] := by
  constructor <;> ext l <;> fin_cases l <;> decide

example :
    Game.succProbability (ProbComp.eval
        (ringMacCheckSoundnessGame 4 4 2 (halfShiftErr 4 4 2) (fun _ => 0))) = (9 : ℝ≥0) / 64 ∧
      Game.succProbability (ProbComp.eval
        (ringMacCheckSoundnessGame 3 2 3 (halfShiftErr 3 2 3) (fun _ => 0))) = (7 : ℝ≥0) / 16 := by
  constructor
  · simpa only [show (((4 : ℕ) : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ 4) = (9 : ℝ≥0) / 64 by norm_num] using
      succProbability_ringMacCheckSoundnessGame_halfShift_eq (k := 4) (s := 4) (T := 2)
        (by omega) (by omega)
  · simpa only [show (((2 : ℕ) : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ 2) = (7 : ℝ≥0) / 16 by norm_num] using
      succProbability_ringMacCheckSoundnessGame_halfShift_eq (k := 3) (s := 2) (T := 3)
        (by omega) (by omega)

example :
    Game.succProbability (ProbComp.eval (ringMacCheckSoundnessAdvGame 4 4 2
        (constSPDZ2kAdv (halfShiftErr 4 4 2) (fun _ => 0)).adv
        (constSPDZ2kAdv (halfShiftErr 4 4 2) (fun _ => 0)).err
        (constSPDZ2kAdv (halfShiftErr 4 4 2) (fun _ => 0)).deltaShift)) = (9 : ℝ≥0) / 64 ∧
      Game.succProbability (ProbComp.eval (ringMacCheckSoundnessAdvGame 3 2 3
        (constSPDZ2kAdv (halfShiftErr 3 2 3) (fun _ => 0)).adv
        (constSPDZ2kAdv (halfShiftErr 3 2 3) (fun _ => 0)).err
        (constSPDZ2kAdv (halfShiftErr 3 2 3) (fun _ => 0)).deltaShift)) = (7 : ℝ≥0) / 16 := by
  constructor
  · simpa only [show (((4 : ℕ) : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ 4) = (9 : ℝ≥0) / 64 by norm_num] using
      succProbability_ringMacCheckSoundnessAdvGame_halfShift_eq (k := 4) (s := 4) (T := 2)
        (by omega) (by omega)
  · simpa only [show (((2 : ℕ) : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ 2) = (7 : ℝ≥0) / 16 by norm_num] using
      succProbability_ringMacCheckSoundnessAdvGame_halfShift_eq (k := 3) (s := 2) (T := 3)
        (by omega) (by omega)

example :
    let strat : Bool → ∀ _ : ℕ, SPDZ2kBatchAdv 4 4 2 := fun _ _ => ⟨halfShiftErr 4 4 2, fun _ => 0⟩
    ¬ Game.SuccWithin
        (fun A κ => ProbComp.eval
          (ringMacCheckSoundnessGame 4 4 2 (strat A κ).err (strat A κ).deltaShift))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 8) := by
  intro strat
  refine not_spdz2kMacCheck_succWithin_lt (k := fun _ => 4) (s := fun _ => 4) (T := fun _ => 2)
    strat (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 8)
    0 () true trivial (by omega) (by omega) rfl (by norm_num)

example :
    let strat : Bool → ∀ _ : ℕ, SPDZ2kStatefulAdv 4 4 2 :=
      fun _ _ => constSPDZ2kAdv (halfShiftErr 4 4 2) (fun _ => 0)
    ¬ Game.SuccWithin
        (fun A κ => ProbComp.eval (ringMacCheckSoundnessAdvGame 4 4 2
          (strat A κ).adv (strat A κ).err (strat A κ).deltaShift))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 8) := by
  intro strat
  refine not_spdz2kMacCheckAdv_succWithin_lt (k := fun _ => 4) (s := fun _ => 4) (T := fun _ => 2)
    strat (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 8)
    0 () true trivial (by omega) (by omega) rfl (by norm_num)

end Cslib.Crypto.Protocols.ConcreteMpcSPDZ2kTests
