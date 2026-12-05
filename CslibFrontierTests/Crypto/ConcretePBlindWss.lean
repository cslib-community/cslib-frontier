/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.PartiallyBlindSig.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.WeakSecretSharing.Concrete
public import Mathlib.Algebra.Field.ZMod

/-!
# Checked Concrete Security Instantiations for Partially Blind Signatures and Weak Secret Sharing

Finite-parameter instantiations with zero unproved hypotheses, exercising:

1. `Cslib.Crypto.Protocols.PartiallyBlindSig` (`Concrete.lean`):
   - `0`-error partial blindness (`partialBlindness_indistinguishableWithin`) and matching-info
     split-session indistinguishability (`splitInfo_indistinguishableWithin_of_eq`) over `ZMod 5`.
   - Exact advantage-`1` common-info linking refutation
     (`not_splitInfo_indistinguishableWithin_of_sep`) when `z₀ = 1 ≠ 2 = z₁`.
   - `0`-error session verification soundness (`sessionVerifyFailure_succWithin`) and advantage-`1`
     invalid challenge-split refutation (`not_sessionVerify_succWithin_of_invalidChalSplit`).
   - Parallel OR-branch fork-extraction reduction (`forkGame_succWithin_of_dlog`,
     `verifyForkGame_succWithin_of_dlog`) and advantage-`1` trapdoor-info fork refutation
     (`not_forkGame_succWithin_of_trapdoorInfo`).
2. `Cslib.Crypto.Protocols.SecretSharing.WSS` (`Concrete.lean`):
   - `0`-error privacy, validity, and weak binding (`wss_privacy_indistinguishableWithin`,
     `wssValidity_succWithin`, `wssWeakBinding_succWithin`) for `n = 4, t = 1` over `ZMod 7`.
   - Sharp threshold-violation recovery (`not_wss_privacy_indistinguishableWithin_of_corrupt_gt`)
     and false-accusation validity break (`not_wssValidity_succWithin_of_t_plus_one_corrupt`) at
     `corrupt.card = t + 1 = 2`, plus `interpCoeffs` equivocation break
     (`not_wssWeakBinding_succWithin_of_coreEquivocation`) at `n = 3, t = 1` over `ZMod 5`.
-/

public section

namespace CslibFrontierTests.Crypto.ConcretePBlindWss

open Cslib Cslib.Crypto
open Cslib.Crypto.Protocols.PartiallyBlindSig
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Crypto.Protocols.SecretSharing.WSS
open scoped ENNReal NNReal

instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Partially Blind Schnorr–OR Signatures over `ZMod 5` -/

/-- Tag-and-message challenge oracle over `ZMod 5` separating distinct info tags `z₁ ≠ z₀`. -/
@[expose] def tagHash5 (_ : ℕ) (_ _ z m : ZMod 5) : ZMod 5 := z + m

/-- Hash oracle independent of its first commitment coordinate `a`, enabling challenge-split
attacks. -/
@[expose] def splitHash5 (_ : ℕ) (_ b z m : ZMod 5) : ZMod 5 := b + z + m

/-- Matching-info partial blindness (`0`-error) over `ZMod 5`. -/
theorem pblind_partialBlindness_zmod5 :
    Game.IndistinguishableWithin
      (partialBlindnessGame tagHash5 (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5)))
      (partialBlindnessSwappedGame tagHash5 (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5)))
      (fun κ (_ : Unit) adv =>
        (∀ e, ViewValid (1 : ZMod 5) 2 (adv.z κ) (adv.cm₀ κ) e (adv.S₀ κ e)) ∧
        (∀ e₀ e₁, ViewValid (1 : ZMod 5) 2 (adv.z κ) (adv.cm₁ κ e₀) e₁ (adv.S₁ κ e₀ e₁)))
      (fun _ _ => 0) :=
  partialBlindness_indistinguishableWithin tagHash5
    (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5)) _ fun _ _ _ h => h

/-- Split-info indistinguishability (`0`-error) when both info tags match `3 : ZMod 5` and views are
valid. -/
theorem pblind_splitInfo_eq_zmod5 :
    Game.IndistinguishableWithin
      (splitInfoGame tagHash5 (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5)))
      (splitInfoSwappedGame tagHash5 (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5)))
      (fun κ (_ : Unit) adv =>
        adv.z₀ κ = 3 ∧ adv.z₁ κ = 3 ∧
        (∀ e, ViewValid (1 : ZMod 5) 2 (adv.z₀ κ) (adv.cm₀ κ) e (adv.S₀ κ e)) ∧
        (∀ e₀ e₁, ViewValid (1 : ZMod 5) 2 (adv.z₀ κ) (adv.cm₁ κ e₀) e₁ (adv.S₁ κ e₀ e₁)))
      (fun _ _ => 0) :=
  splitInfo_indistinguishableWithin_of_eq tagHash5
    (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5)) _ fun _ _ _ h =>
      ⟨h.1.trans h.2.1.symm, h.2.2⟩

/-- Exact info-mismatch attack (`z₀ = 1, z₁ = 2`) breaks `splitInfoGame` below `1`. -/
theorem pblind_infoMismatch_refutes_zmod5 :
    ¬ Game.IndistinguishableWithin
        (splitInfoGame tagHash5 (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5)))
        (splitInfoSwappedGame tagHash5 (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5)))
        (fun _ (_ : Unit) adv =>
          adv = infoMismatchAttack tagHash5 (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5))
            (fun _ => ⟨1, 2, 3⟩) (fun _ => ⟨2, 1, 4⟩) (fun _ => (1 : ZMod 5))
            (fun _ => (2 : ZMod 5)) (fun _ => (0 : ZMod 5)) (fun _ => (4 : ZMod 5)))
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hsep : ∀ sig : Signature 5,
      verify (tagHash5 0) 1 (2 • 1) 2 0 sig →
      ¬ verify (tagHash5 0) 1 (2 • 1) 1 0 sig := by
    intro sig h₁ h₀
    unfold verify tagHash5 at h₁ h₀
    rw [h₁] at h₀
    revert h₀
    decide
  exact not_splitInfo_indistinguishableWithin_of_sep tagHash5 (fun _ => (1 : ZMod 5))
    (fun _ => (2 : ZMod 5)) (fun _ => ⟨1, 2, 3⟩) (fun _ => ⟨2, 1, 4⟩)
    (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5)) (fun _ => (0 : ZMod 5))
    (fun _ => (4 : ZMod 5)) _ (κ := 0) (r := ()) hsep rfl (by norm_num)

/-- Honest-view session verification soundness (`0`-error) over `ZMod 5`. -/
theorem pblind_sessionVerify_valid_zmod5 :
    Game.SuccWithin
      (sessionVerifyFailureGame splitHash5 (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5)))
      (fun κ (_ : Unit) adv =>
        ∀ e, ViewValid (1 : ZMod 5) 2 (adv.z κ) (adv.cm κ) e (adv.S κ e))
      (fun _ _ => 0) :=
  sessionVerifyFailure_succWithin splitHash5 (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5))
    _ fun _ _ _ h => h

/-- Invalid challenge-split attack refutes session verification under `splitHash5` below `1`. -/
theorem pblind_invalidChalSplit_refutes_zmod5 :
    ¬ Game.SuccWithin
        (sessionVerifyFailureGame splitHash5 (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5)))
        (fun _ (_ : Unit) adv =>
          adv = invalidChalSplitAttack (fun _ => 5) (fun _ => (1 : ZMod 5))
            (fun _ => (0 : ZMod 5)))
        (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_sessionVerify_succWithin_of_invalidChalSplit splitHash5 (fun _ => (1 : ZMod 5))
    (fun _ => (2 : ZMod 5)) (fun _ => (1 : ZMod 5)) (fun _ => (0 : ZMod 5)) _ (κ := 0)
    (r := ()) (by decide) (fun _ _ _ => rfl) rfl (by norm_num)

/-- Parallel OR-branch reduction bounds both `forkGame` and `verifyForkGame` unconditionally by `0`
on the mismatched trapdoor-fork adversary `knownInfoTrapdoorFork (fun _ => 5) (fun _ => 0)` when
`z = 3 ≠ 0`. -/
theorem pblind_forkReduction_zmod5 :
    Game.SuccWithin
        (forkGame (G := fun _ => ZMod 5) (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5))
          (fun _ => (3 : ZMod 5)))
        (fun _ (_ : Unit) adv => adv = knownInfoTrapdoorFork (fun _ => 5) (fun _ => (0 : ZMod 5)))
        (fun _ _ => 0) ∧
      Game.SuccWithin
        (verifyForkGame splitHash5 splitHash5 (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5))
          (fun _ => (3 : ZMod 5)) (fun _ => (0 : ZMod 5)) (fun _ => (1 : ZMod 5)))
        (fun _ (_ : Unit) adv => adv = knownInfoTrapdoorFork (fun _ => 5) (fun _ => (0 : ZMod 5)))
        (fun _ _ => 0) := by
  have hPk : Game.SuccWithin
      (extractedPkDlogGame (G := fun _ => ZMod 5) (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5)))
      (fun _ (_ : Unit) adv => adv = knownInfoTrapdoorFork (fun _ => 5) (fun _ => (0 : ZMod 5)))
      (fun _ _ => 0) := by
    intro κ _ adv hadv
    subst hadv
    simp [extractedPkDlogGame, knownInfoTrapdoorFork, Game.succProbability]
  have hZ : Game.SuccWithin
      (extractedZDlogGame (G := fun _ => ZMod 5) (fun _ => (1 : ZMod 5)) (fun _ => (3 : ZMod 5)))
      (fun _ (_ : Unit) adv => adv = knownInfoTrapdoorFork (fun _ => 5) (fun _ => (0 : ZMod 5)))
      (fun _ _ => 0) := by
    intro κ _ adv hadv
    subst hadv
    have hneq : (0 : ZMod 5) ≠ 3 := by decide
    simp [extractedZDlogGame, knownInfoTrapdoorFork, extractDlog, hneq, Game.succProbability]
  have h0 :=
    forkGame_succWithin_of_dlog (G := fun _ => ZMod 5) (fun _ => (1 : ZMod 5))
      (fun _ => (2 : ZMod 5)) (fun _ => (3 : ZMod 5)) _
      (fun _ _ => 0) (fun _ _ => 0) hPk hZ
  have h1 :=
    verifyForkGame_succWithin_of_dlog splitHash5 splitHash5 (fun _ => (1 : ZMod 5))
      (fun _ => (2 : ZMod 5)) (fun _ => (3 : ZMod 5)) (fun _ => (0 : ZMod 5))
      (fun _ => (1 : ZMod 5)) _ (fun _ _ => 0) (fun _ _ => 0) hPk hZ
  simpa using And.intro h0 h1

/-- Sharp trapdoor-info fork refutation when `z = 3 • 1` and `d = 3`. -/
theorem pblind_trapdoorFork_refutes_zmod5 :
    ¬ Game.SuccWithin
        (forkGame (G := fun _ => ZMod 5) (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5))
          (fun _ => (3 : ZMod 5)))
        (fun _ (_ : Unit) adv => adv = knownInfoTrapdoorFork (fun _ => 5) (fun _ => (3 : ZMod 5)))
        (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_forkGame_succWithin_of_trapdoorInfo (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5))
    (fun _ => (3 : ZMod 5)) (fun _ => (3 : ZMod 5)) _ (κ := 0) (r := ())
    (by decide) rfl (by norm_num)

/-! ### 2. Weak Secret Sharing (`n = 4, t = 1` over `ZMod 7` and `n = 3, t = 1` over `ZMod 5`) -/

/-- `n = 4, t = 1` Shamir parameters over `ZMod 7` (`3 * 1 < 4`). -/
@[expose] def wssParams4 : Params (ZMod 7) (Fin 4) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 7)
  point_injective := by decide
  point_nonzero := by decide

/-- `n = 3, t = 1` boundary Shamir parameters over `ZMod 5` (`n = 3 * t`). -/
@[expose] def wssParams3 : Params (ZMod 5) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 5)
  point_injective := by decide
  point_nonzero := by decide

/-- Unconditional `0`-error privacy for `≤ 1` corruption on `wssParams4`. -/
theorem wss_privacy_zmod7 :
    Game.IndistinguishableWithin
      (sharingPrivacyGame (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
        (fun _ => wssParams4) true)
      (sharingPrivacyGame (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
        (fun _ => wssParams4) false)
      (fun κ (_ : Unit) adv => (adv.corrupt κ).card ≤ 1) (fun _ _ => 0) :=
  wss_privacy_indistinguishableWithin (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
    (fun _ => wssParams4) (fun κ (_ : Unit) adv => (adv.corrupt κ).card ≤ 1) fun _ _ _ h => h

/-- Unconditional `= 1` privacy attack by `{0, 1}` (`card = 2 = t + 1`) on `wssParams4`. -/
theorem wss_privacy_thresholdAttack_zmod7 :
    ¬ Game.IndistinguishableWithin
        (sharingPrivacyGame (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
          (fun _ => wssParams4) true)
        (sharingPrivacyGame (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
          (fun _ => wssParams4) false)
        (fun _ (_ : Unit) adv =>
          adv = shareRecoveryAttack (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
            (fun _ => wssParams4) (fun _ => {0, 1}) (fun _ _ => ∅)
            (fun _ => (2 : ZMod 7)) (fun _ => (5 : ZMod 7)))
        (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_wss_privacy_indistinguishableWithin_of_corrupt_gt
    (F := fun _ => ZMod 7) (Party := fun _ => Fin 4) (fun _ => wssParams4)
    (fun _ => {0, 1}) (fun _ _ => ∅) (fun _ => (2 : ZMod 7)) (fun _ => (5 : ZMod 7)) _
    (κ := 0) (r := ()) (by decide) (by decide) rfl (by norm_num)

/-- Unconditional `0`-error validity bound on admissible `wssParams4` executions. -/
theorem wss_validity_zmod7 :
    Game.SuccWithin
      (wssValidityFailureGame (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
        (fun _ => wssParams4))
      (fun κ (_ : Unit) adv =>
        (adv.corrupt κ).card ≤ 1 ∧ adv.disputed κ ⊆ adv.corrupt κ ∧
        ∀ rnd : Randomness wssParams4,
          (∀ i ∉ adv.corrupt κ, adv.w κ rnd i = share wssParams4 rnd (adv.s κ) i) ∧
          (∀ j ∉ adv.corrupt κ, ∀ i ∉ adv.corrupt κ, adv.accuse κ rnd j i = false) ∧
          (∀ j ∉ adv.corrupt κ, ∀ c ∈ adv.corrupt κ,
            adv.w κ rnd c ≠ share wssParams4 rnd (adv.s κ) c →
            adv.accuse κ rnd j c = true))
      (fun _ _ => 0) :=
  wssValidity_succWithin (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
    (fun _ => wssParams4) _ (fun _ => by decide) fun _ _ _ h => h

/-- Unconditional false-accusation validity break at `corrupt = {2, 3}` (`card = 2 = t + 1`). -/
theorem wss_validity_falseAccuse_refutes_zmod7 :
    ¬ Game.SuccWithin
        (wssValidityFailureGame (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
          (fun _ => wssParams4))
        (fun _ (_ : Unit) adv =>
          adv = falseAccusationValidityAttack (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
            (fun _ => wssParams4) (fun _ => {2, 3}) (fun _ => (4 : ZMod 7)))
        (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_wssValidity_succWithin_of_t_plus_one_corrupt
    (F := fun _ => ZMod 7) (Party := fun _ => Fin 4) (fun _ => wssParams4)
    (fun _ => {2, 3}) (fun _ => (4 : ZMod 7)) _ (κ := 0) (r := ())
    (by decide) (by decide) rfl (by norm_num)

/-- Unconditional `0`-error weak binding on admissible `wssParams4` executions. -/
theorem wss_weakBinding_zmod7 :
    Game.SuccWithin
      (wssBindingBreakGame (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
        (fun _ => wssParams4))
      (fun κ (_ : Unit) adv =>
        (adv.corrupt κ).card ≤ 1 ∧ acceptsSharing wssParams4 (adv.disputed κ) ∧
        HasConsistentCore wssParams4 (adv.corrupt κ) (adv.v κ) (adv.disputed κ) ∧
        ∀ wa ∈ (adv.strategy κ).support,
          (∀ i ∈ honestCore (adv.corrupt κ) (adv.disputed κ), wa.1 i = adv.v κ i) ∧
          (∀ j ∉ adv.corrupt κ, ∀ i ∈ honestCore (adv.corrupt κ) (adv.disputed κ),
            wa.2 j i = false))
      (fun _ _ => 0) :=
  wssWeakBinding_succWithin (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
    (fun _ => wssParams4) _ (fun _ => by decide) fun _ _ _ h => h

/-- Size bound `honestCore {2} {1} ≤ 1` for `wssParams3`. -/
theorem honestCore_wssParams3_le :
    ∀ _ : ℕ, (honestCore ({2} : Finset (Fin 3)) ({1} : Finset (Fin 3))).card ≤
      wssParams3.threshold := by
  intro _; decide

/-- Unconditional equivocation break on `wssParams3` (`n = 3 = 3 * 1`) with `corrupt = {2}` and
`disputed = {1}` (`honestCore = {0}`). -/
theorem wss_weakBinding_equivocation_refutes_zmod5 :
    ¬ Game.SuccWithin
        (wssBindingBreakGame (F := fun _ => ZMod 5) (Party := fun _ => Fin 3)
          (fun _ => wssParams3))
        (fun _ (_ : Unit) adv =>
          adv = coreEquivocationBindingAttack (F := fun _ => ZMod 5) (Party := fun _ => Fin 3)
            (fun _ => wssParams3) (fun _ => {2}) (fun _ => {1}) honestCore_wssParams3_le)
        (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_wssWeakBinding_succWithin_of_coreEquivocation
    (F := fun _ => ZMod 5) (Party := fun _ => Fin 3) (fun _ => wssParams3)
    (fun _ => {2}) (fun _ => {1}) honestCore_wssParams3_le _ (κ := 0) (r := ())
    (by decide) rfl (by norm_num)

end CslibFrontierTests.Crypto.ConcretePBlindWss
