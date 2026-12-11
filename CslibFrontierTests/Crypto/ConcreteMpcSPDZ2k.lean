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
`(s + 5) / (4 * 2 ^ s)` batch and authentic `SPDZ.PartyCheckInput` soundness bounds under
non-trivial `Within` predicates, quantitative comparison against `(s + 1) / 2 ^ s`, and sharp
`Game.SuccWithin.not_of_lt` refutations via `halfShiftErr`.
-/

set_option linter.privateModule false

namespace Cslib.Crypto.Protocols.ConcreteMpcSPDZ2kTests

open Cslib.Crypto Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC.SPDZ
open Cslib.Crypto.Protocols.MPC.SPDZ2k
open scoped ENNReal NNReal

private def validSingleWithin (strat : Bool → ∀ _ : ℕ, SPDZ2kSingleAdv 4 4)
    (κ bound : ℕ) (b : Bool) : Prop :=
  plaintextHom 4 4 (strat b κ).err ≠ 0 ∧ (strat b κ).err.val ≤ bound

private def shiftCapWithin (strat : Bool → ∀ _ : ℕ, SPDZ2kSingleAdv 4 4)
    (κ cap : ℕ) (b : Bool) : Prop :=
  (strat b κ).deltaShift.val ≤ cap

private def validBatchWithin {T : ℕ} (strat : Bool → ∀ _ : ℕ, SPDZ2kBatchAdv 4 4 T)
    (κ errBound : ℕ) (b : Bool) : Prop :=
  (∃ l : Fin T, plaintextHom 4 4 ((strat b κ).err l) ≠ 0) ∧
    (strat b κ).deltaShift (fun _ => 0) = 0 ∧
    ∀ l : Fin T, ((strat b κ).err l).val ≤ errBound

private def boundedStateWithin {T : ℕ} [NeZero T]
    (strat : Bool → ∀ _ : ℕ, SPDZ2kStatefulAdv 4 4 T)
    (κ errBound : ℕ) (b : Bool) : Prop :=
  (∀ st, ((strat b κ).err st 0).val ≤ errBound) ∧
    (∀ st, (strat b κ).deltaShift st (fun _ => 0) = 0)

/-! ### 1. Single-opening `1 / 2 ^ s` bounds, tightness refutation, and `1 / 2` high-bit break -/

example :
    let stratOk : Bool → ∀ _ : ℕ, SPDZ2kSingleAdv 4 4 := fun b _ => if b then ⟨1, 0⟩ else ⟨3, 5⟩
    let stratBad : Bool → ∀ _ : ℕ, SPDZ2kSingleAdv 4 4 := fun b _ => if b then ⟨16, 0⟩ else ⟨3, 5⟩
    Game.SuccWithin
      (fun b κ => ProbComp.eval
        (ringSingleOpeningGame 4 4 (stratOk b κ).err (stratOk b κ).deltaShift))
      (validSingleWithin stratOk) (fun _ _ => (1 : ℝ≥0) / 16) ∧
    ¬ validSingleWithin stratBad 0 4 true ∧
    validSingleWithin stratBad 0 4 false := by
  intro stratOk stratBad
  refine ⟨?_, ?_, ⟨by decide, by simp only [stratBad]; decide⟩⟩
  · simpa only [show ((2 : ℝ≥0) ^ 4)⁻¹ = (1 : ℝ≥0) / 16 by norm_num] using
      ringSingleOpening_succWithin (k := fun _ => 4) (s := fun _ => 4)
        stratOk (validSingleWithin stratOk) (fun _ _ _ hw => hw.1)
  · rintro ⟨h, _⟩
    exact h (by simp only [stratBad]; decide)

example :
    let strat : Bool → ∀ _ : ℕ, SPDZ2kSingleAdv 4 4 := fun b _ => if b then ⟨1, 0⟩ else ⟨3, 0⟩
    Game.succProbability (ProbComp.eval (ringSingleOpeningGame 4 4 3 5)) ≤ (1 : ℝ≥0) / 16 ∧
    ¬ Game.SuccWithin
      (fun b κ => ProbComp.eval (ringSingleOpeningGame 4 4 (strat b κ).err (strat b κ).deltaShift))
      (validSingleWithin strat) (fun _ _ => (1 : ℝ≥0) / 32) := by
  intro strat
  refine ⟨?_, Game.SuccWithin.not_of_lt 0 4 true
      ⟨by decide, by simp only [strat]; decide⟩ ?_⟩
  · simpa only [show ((2 : ℝ≥0) ^ 4)⁻¹ = (1 : ℝ≥0) / 16 by norm_num] using
      succProbability_ringSingleOpeningGame_le (k := 4) (s := 4) (by decide) 5
  · rw [show strat true 0 = ⟨1, 0⟩ from rfl]
    rw [succProbability_ringSingleOpeningGame_one_zero (k := 4) (s := 4) (by omega)]
    norm_num

example :
    let e : ZMod (2 ^ (4 + 4)) := ((2 ^ (4 + 4 - 1) : ℕ) : ZMod (2 ^ (4 + 4)))
    let strat : Bool → ∀ _ : ℕ, SPDZ2kSingleAdv 4 4 := fun b _ => if b then ⟨e, 0⟩ else ⟨1, 1⟩
    plaintextHom 4 4 e = 0 ∧
    ¬ shiftCapWithin strat 0 0 false ∧
    ¬ Game.SuccWithin
      (fun b κ => ProbComp.eval (ringSingleOpeningGame 4 4 (strat b κ).err (strat b κ).deltaShift))
      (shiftCapWithin strat) (fun _ _ => (1 : ℝ≥0) / 3) := by
  intro e strat
  have ⟨hker, hhalf⟩ :=
    succProbability_ringSingleOpeningGame_highBit_eq (k := 4) (s := 4) (by omega)
  refine ⟨hker, by simp only [shiftCapWithin, strat]; decide,
    Game.SuccWithin.not_of_lt 0 0 true (by simp only [shiftCapWithin, strat]; decide) ?_⟩
  rw [show strat true 0 = ⟨_, 0⟩ from rfl, hhalf]
  norm_num

/-! ### 2. Batch, stateful, and authentic `SPDZ.PartyCheckInput` soundness bounds -/

example :
    let stratOk : Bool → ∀ _ : ℕ, SPDZ2kBatchAdv 4 4 2 :=
      fun b _ => if b then ⟨![1, 0], fun _ => 0⟩ else ⟨![1, 0], fun chi => (chi 0).cast⟩
    let stratBad : Bool → ∀ _ : ℕ, SPDZ2kBatchAdv 4 4 2 :=
      fun b _ => if b then ⟨![16, 0], fun _ => 0⟩ else ⟨![1, 0], fun chi => (chi 0).cast⟩
    Game.SuccWithin
      (fun b κ => ProbComp.eval
        (ringMacCheckSoundnessGame 4 4 2 (stratOk b κ).err (stratOk b κ).deltaShift))
      (validBatchWithin stratOk) (fun _ _ => (9 : ℝ≥0) / 64) ∧
    ¬ validBatchWithin stratBad 0 2 true ∧
    Game.succProbability
      (ProbComp.eval (ringMacCheckSoundnessGame 4 4 2 ![1, 0] fun chi => (chi 0).cast)) ≤
      (9 : ℝ≥0) / 64 := by
  intro stratOk stratBad
  refine ⟨?_, ?_, ?_⟩
  · simpa only [show (((4 : ℕ) : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ 4) = (9 : ℝ≥0) / 64 by norm_num] using
      spdz2kMacCheck_succWithin (k := fun _ => 4) (s := fun _ => 4) (T := fun _ => 2)
        stratOk (validBatchWithin stratOk) (fun _ _ _ hw => hw.1)
  · rintro ⟨⟨l, hl⟩, _⟩
    fin_cases l <;> exact hl (by simp only [stratBad]; decide)
  · simpa only [show (((4 : ℕ) : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ 4) = (9 : ℝ≥0) / 64 by norm_num] using
      succProbability_ringMacCheckSoundnessGame_le (k := 4) (s := 4) (T := 2)
        (err := ![1, 0]) ⟨0, by decide⟩ fun chi => (chi 0).cast

example :
    let stratOk : Bool → ∀ _ : ℕ, SPDZ2kStatefulAdv 4 4 2 :=
      fun b _ => constSPDZ2kAdv (if b then ![1, 0] else ![3, 0]) (fun _ => 0)
    let stratBad : Bool → ∀ _ : ℕ, SPDZ2kStatefulAdv 4 4 2 :=
      fun _ _ => constSPDZ2kAdv ![9, 0] (fun _ => 1)
    Game.SuccWithin
      (fun b κ => ProbComp.eval
        (ringMacCheckSoundnessAdvGame 4 4 2
          (stratOk b κ).adv (stratOk b κ).err (stratOk b κ).deltaShift))
      (boundedStateWithin stratOk) (fun _ _ => (9 : ℝ≥0) / 64) ∧
    ¬ boundedStateWithin stratBad 0 4 false ∧
    Game.succProbability
      (ProbComp.eval (ringMacCheckSoundnessAdvGame 4 4 2
        (pure ()) (fun _ => ![1, 0]) (fun _ chi => (chi 0).cast))) ≤ (9 : ℝ≥0) / 64 := by
  intro stratOk stratBad
  refine ⟨?_, ?_, ?_⟩
  · simpa only [show (((4 : ℕ) : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ 4) = (9 : ℝ≥0) / 64 by norm_num] using
      spdz2kMacCheckAdv_succWithin (k := fun _ => 4) (s := fun _ => 4) (T := fun _ => 2)
        stratOk (boundedStateWithin stratOk)
  · rintro ⟨h1, _⟩
    exact absurd (h1 ()) (by simp only [stratBad, constSPDZ2kAdv]; decide)
  · simpa only [show (((4 : ℕ) : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ 4) = (9 : ℝ≥0) / 64 by norm_num] using
      succProbability_ringMacCheckSoundnessAdvGame_le (k := 4) (s := 4) (T := 2)
        (pure ()) (fun _ => ![1, 0]) (fun _ chi => (chi 0).cast)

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

private def authenticWithin (_κ maxKey : ℕ) (S : SPDZ2kAuthenticAdv 4 4 2 2) : Prop :=
  S.corrKey.val ≤ maxKey

example :
    authenticWithin 0 17 testAuthenticAdv ∧
    ¬ authenticWithin 0 10 testAuthenticAdv ∧
    Game.succProbability (ProbComp.eval (ringMacCheckAuthenticGame 4 4 2 2 testAuthenticAdv)) ≤
      (9 : ℝ≥0) / 64 ∧
    Game.SuccWithin
      (fun S _ => ProbComp.eval (ringMacCheckAuthenticGame 4 4 2 2 S))
      authenticWithin (fun _ _ => (9 : ℝ≥0) / 64) := by
  refine ⟨by simp only [authenticWithin, testAuthenticAdv]; decide,
    by simp only [authenticWithin, testAuthenticAdv]; decide, ?_, ?_⟩
  · simpa only [show (((4 : ℕ) : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ 4) = (9 : ℝ≥0) / 64 by norm_num] using
      succProbability_ringMacCheckAuthenticGame_le testAuthenticAdv
  · simpa only [show (((4 : ℕ) : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ 4) = (9 : ℝ≥0) / 64 by norm_num] using
      ringMacCheckAuthentic_succWithin (Adversary := SPDZ2kAuthenticAdv 4 4 2 2)
        (k := fun _ => 4) (s := fun _ => 4) (n := fun _ => 2) (T := fun _ => 2)
        (fun S _ => S) authenticWithin

/-! ### 3. Comparison with `(s + 1) / 2 ^ s` and sharp `halfShiftErr` refutations -/

example :
    (((1 : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ 1) < ((1 : ℝ≥0) + 1) / (2 : ℝ≥0) ^ 1) ∧
      (((4 : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ 4) < ((4 : ℝ≥0) + 1) / (2 : ℝ≥0) ^ 4) ∧
      (((4 : ℝ) + 1) / (2 : ℝ) ^ 4 - ((4 : ℝ) + 5) / (4 * (2 : ℝ) ^ 4) =
        (3 * (4 : ℝ) - 1) / (4 * (2 : ℝ) ^ 4)) :=
  ⟨by simpa using batchSoundnessBound_lt_cramer (s := 1) (by omega),
    by simpa using batchSoundnessBound_lt_cramer (s := 4) (by omega),
    cramer_sub_batchSoundnessBound_eq 4⟩

example :
    let batchStrat : Bool → ∀ _ : ℕ, SPDZ2kBatchAdv 4 4 2 :=
      fun _ _ => ⟨halfShiftErr 4 4 2, fun _ => 0⟩
    let stateStrat : Bool → ∀ _ : ℕ, SPDZ2kStatefulAdv 4 4 2 :=
      fun _ _ => constSPDZ2kAdv (halfShiftErr 4 4 2) (fun _ => 0)
    ¬ Game.SuccWithin
      (fun b κ => ProbComp.eval
        (ringMacCheckSoundnessGame 4 4 2 (batchStrat b κ).err (batchStrat b κ).deltaShift))
      (validBatchWithin batchStrat) (fun _ _ => (1 : ℝ≥0) / 8) ∧
    ¬ Game.SuccWithin
      (fun b κ => ProbComp.eval
        (ringMacCheckSoundnessAdvGame 4 4 2
          (stateStrat b κ).adv (stateStrat b κ).err (stateStrat b κ).deltaShift))
      (boundedStateWithin stateStrat) (fun _ _ => (1 : ℝ≥0) / 8) ∧
    Game.succProbability
      (ProbComp.eval (ringMacCheckSoundnessGame 3 2 3 (halfShiftErr 3 2 3) (fun _ => 0))) =
      (7 : ℝ≥0) / 16 ∧
    Game.succProbability
      (ProbComp.eval (ringMacCheckSoundnessAdvGame 3 2 3
        (constSPDZ2kAdv (halfShiftErr 3 2 3) (fun _ => 0)).adv
        (constSPDZ2kAdv (halfShiftErr 3 2 3) (fun _ => 0)).err
        (constSPDZ2kAdv (halfShiftErr 3 2 3) (fun _ => 0)).deltaShift)) =
      (7 : ℝ≥0) / 16 := by
  intro batchStrat stateStrat
  refine ⟨Game.SuccWithin.not_of_lt 0 8 true
      ⟨⟨0, by simp only [batchStrat, halfShiftErr]; decide⟩, rfl, fun l => by
        fin_cases l <;> simp only [batchStrat, halfShiftErr] <;> decide⟩ ?_,
    Game.SuccWithin.not_of_lt 0 8 true
      ⟨fun _ => by simp only [stateStrat, constSPDZ2kAdv, halfShiftErr]; decide,
        fun _ => rfl⟩ ?_, ?_, ?_⟩
  · rw [show batchStrat true 0 = ⟨halfShiftErr 4 4 2, fun _ => 0⟩ from rfl]
    rw [succProbability_ringMacCheckSoundnessGame_halfShift_eq (k := 4) (s := 4) (T := 2)
      (by omega) (by omega)]
    norm_num
  · rw [show stateStrat true 0 = constSPDZ2kAdv (halfShiftErr 4 4 2) (fun _ => 0) from rfl]
    rw [succProbability_ringMacCheckSoundnessAdvGame_halfShift_eq (k := 4) (s := 4) (T := 2)
      (by omega) (by omega)]
    norm_num
  · simpa only [show (((2 : ℕ) : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ 2) = (7 : ℝ≥0) / 16 by norm_num] using
      succProbability_ringMacCheckSoundnessGame_halfShift_eq (k := 3) (s := 2) (T := 3)
        (by omega) (by omega)
  · simpa only [show (((2 : ℕ) : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ 2) = (7 : ℝ≥0) / 16 by norm_num] using
      succProbability_ringMacCheckSoundnessAdvGame_halfShift_eq (k := 3) (s := 2) (T := 3)
        (by omega) (by omega)

end Cslib.Crypto.Protocols.ConcreteMpcSPDZ2kTests
