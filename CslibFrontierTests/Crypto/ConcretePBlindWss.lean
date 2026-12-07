/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PartiallyBlindSig.Concrete
import CslibFrontier.Crypto.Protocols.SecretSharing.WeakSecretSharing.Concrete
import CslibFrontierTests.Crypto.PartiallyBlindSig
import CslibFrontierTests.Crypto.WeakSecretSharing

/-!
# Checked Concrete Security Witnesses and Refutations for Partially Blind Signatures and WSS

Standalone private regression suite with zero exported declarations and zero uninstantiated
hypotheses, exercising:

1. `Cslib.Crypto.Protocols.PartiallyBlindSig` (`Concrete.lean`):
   - `0`-error partial blindness (`partialBlindness_indistinguishableWithin`) over `ZMod 7` with an
     explicit `ViewValid` two-session adversary witness under `toyHash 7`.
   - Exact advantage-`1` linking refutation (`advantage_partialBlindnessGame_infoMismatchAttack` +
     `Game.IndistinguishableWithin.not_of_lt`) on an unrestricted adversary class (`Within := True`)
     under `sepHash7` when `z₀ = 0 ≠ 1 = z₁`.
   - `0`-error session verification soundness (`sessionVerifyFailure_succWithin`, witnessed by an
     honest signer) vs probability-`1` challenge-split failure
     (`succProbability_sessionVerifyFailureGame_invalidChalSplitAttack`) under `toyHash 7`
     (which depends on its first commitment coordinate `a`), refuting `Within := True`.
   - Strictly `< 1` (`1 / 2`) fork-extraction bounds via `succProbability_forkGame_le` and
     `succProbability_verifyForkGame_le` on half-probability `Bool`-coin adversaries, paired with
     probability-`1` witnesses (`succProbability_forkGame_knownInfoTrapdoorFork`,
     `succProbability_extractedZDlogGame_knownInfoTrapdoorFork`, `forkRealSig7` under
     `toyHash 7` vs `toyHashAlt 7`) refuting `Game.SuccWithin ... (fun _ _ => 1 / 2)` for
     `Within := True`.
2. `Cslib.Crypto.Protocols.SecretSharing.WSS` (`Concrete.lean`):
   - `0`-error privacy, validity, and weak binding (`wss_privacy_indistinguishableWithin`,
     `wssValidity_succWithin`, `wssWeakBinding_succWithin`) on `params4` over `ZMod 7`, each
     paired with a concrete satisfying adversary witness.
   - Threshold-violation recovery (`advantage_sharingPrivacyGame_shareRecoveryAttack`), universal
     false-accusation validity break (`succProbability_wssValidityFailureGame_falseAccusation`,
     exercised both at `t = 0` on `params1` and at `corrupt.card = 3 > t + 1` on `params4`), and
     `interpCoeffs` equivocation break (`coreEquivocationBindingAttack_props` and
     `succProbability_wssBindingBreakGame_coreEquivocation`) on `params3`, all refuting
     `Within := True`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePBlindWss

open Cslib Cslib.Crypto
open Cslib.Crypto.Protocols.PartiallyBlindSig
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Crypto.Protocols.SecretSharing.WSS
open CslibFrontierTests.Crypto.PartiallyBlindSig
open CslibFrontierTests.Crypto.WeakSecretSharing
open scoped ENNReal NNReal

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Partially Blind Schnorr–OR Signatures over `ZMod 7` -/

/-- Hash oracle over `ZMod 7` depending on all four inputs `(a, b, z, m)` and separating
`z₀ = 0` from `z₁ = 1` across all `b : ZMod 7` (since `b ^ 6 ∈ {0, 1}`). -/
private def sepHash7 (_ : ℕ) (a b z m : ZMod 7) : ZMod 7 :=
  a + b ^ 6 + 3 * z + 5 * m

private theorem pblind_partialBlindness_zmod7 :
    let Within : ℕ → Unit → PartialBlindnessAdversary (fun _ => ZMod 7) (fun _ => ZMod 7)
        (fun _ => 7) → Prop := fun κ _ adv =>
      adv.z₀ κ = 3 ∧ adv.z₁ κ = 3 ∧
      (∀ e, ViewValid (2 : ZMod 7) ((4 : ZMod 7) • 2) (adv.z₀ κ) (adv.cm₀ κ) e (adv.S₀ κ e)) ∧
      (∀ e₀ e₁, ViewValid (2 : ZMod 7) ((4 : ZMod 7) • 2) (adv.z₀ κ) (adv.cm₁ κ e₀) e₁
        (adv.S₁ κ e₀ e₁))
    let honestWitness : PartialBlindnessAdversary (fun _ => ZMod 7) (fun _ => ZMod 7)
        (fun _ => 7) := {
      z₀ := fun _ => 3
      z₁ := fun _ => 3
      m₀ := fun _ => 1
      m₁ := fun _ => 6
      cm₀ := fun _ => signerCommit 2 3 (sampleSignerCoins 7)
      S₀ := fun _ => signerRespond 4 (sampleSignerCoins 7)
      cm₁ := fun _ e₀ => signerCommit 2 3 (altSignerCoins 7 e₀)
      S₁ := fun _ e₀ => signerRespond 4 (altSignerCoins 7 e₀)
      distinguish := fun _ o => PMF.pure (decide (o.sig₀.omega = 0)) }
    Game.IndistinguishableWithin
        (partialBlindnessGame (fun _ => toyHash 7) (fun _ => (2 : ZMod 7))
          (fun _ => (4 : ZMod 7) • 2))
        (partialBlindnessSwappedGame (fun _ => toyHash 7) (fun _ => (2 : ZMod 7))
          (fun _ => (4 : ZMod 7) • 2))
        Within (fun _ _ => 0) ∧
      Within 0 () honestWitness := by
  refine ⟨partialBlindness_indistinguishableWithin (fun _ => toyHash 7) (fun _ => (2 : ZMod 7))
      (fun _ => (4 : ZMod 7) • 2) _ (fun _ _ _ h => ⟨h.1.trans h.2.1.symm, h.2.2⟩), ?_⟩
  exact ⟨rfl, rfl, fun e => viewValid_honest 2 3 4 (sampleSignerCoins 7) e,
    fun e₀ e₁ => viewValid_honest 2 3 4 (altSignerCoins 7 e₀) e₁⟩

private theorem pblind_infoMismatch_refutes_zmod7 :
    let atk := infoMismatchAttack sepHash7 (fun _ => (2 : ZMod 7))
      (fun _ => (4 : ZMod 7)) (fun _ => sampleSignerCoins 7)
      (fun _ => altSignerCoins 7 0) (fun _ => (0 : ZMod 7)) (fun _ => (1 : ZMod 7))
      (fun _ => (2 : ZMod 7)) (fun _ => (4 : ZMod 7))
    Game.advantage
        (partialBlindnessGame sepHash7 (fun _ => (2 : ZMod 7))
          (fun _ => (4 : ZMod 7) • 2) atk 0)
        (partialBlindnessSwappedGame sepHash7 (fun _ => (2 : ZMod 7))
          (fun _ => (4 : ZMod 7) • 2) atk 0) = 1 ∧
      ¬ Game.IndistinguishableWithin
          (partialBlindnessGame sepHash7 (fun _ => (2 : ZMod 7))
            (fun _ => (4 : ZMod 7) • 2))
          (partialBlindnessSwappedGame sepHash7 (fun _ => (2 : ZMod 7))
            (fun _ => (4 : ZMod 7) • 2))
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hsep : ∀ sig : Signature 7,
      verify (sepHash7 0) 2 ((4 : ZMod 7) • 2) 1 2 sig →
      ¬ verify (sepHash7 0) 2 ((4 : ZMod 7) • 2) 0 2 sig := by
    intro sig h₁ h₀
    unfold verify sepHash7 reconCommit at h₁ h₀
    dsimp only at h₁ h₀
    rw [h₁] at h₀
    have hpow : ∀ b₀ b₁ : ZMod 7, b₁ ^ 6 + 3 ≠ b₀ ^ 6 := by decide
    apply hpow (sig.sigma * 2) (sig.sigma * 2 + sig.delta)
    simp only [smul_eq_mul, mul_zero, mul_one, add_zero] at h₀
    linear_combination h₀
  have hadv := advantage_partialBlindnessGame_infoMismatchAttack sepHash7
    (fun _ => (2 : ZMod 7)) (fun _ => (4 : ZMod 7)) (fun _ => sampleSignerCoins 7)
    (fun _ => altSignerCoins 7 0) (fun _ => (0 : ZMod 7)) (fun _ => (1 : ZMod 7))
    (fun _ => (2 : ZMod 7)) (fun _ => (4 : ZMod 7)) 0 hsep
  exact ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 () _ trivial
    ((by norm_num : (1 / 2 : ℝ≥0) < 1).trans_eq hadv.symm)⟩

private theorem pblind_sessionVerify_and_chalSplit_zmod7 :
    let Within : ℕ → Unit → SessionSignerAdversary (fun _ => ZMod 7) (fun _ => ZMod 7)
        (fun _ => 7) → Prop := fun κ _ adv =>
      ∀ e, ViewValid (2 : ZMod 7) ((4 : ZMod 7) • 2) (adv.z κ) (adv.cm κ) e (adv.S κ e)
    let honestSess : SessionSignerAdversary (fun _ => ZMod 7) (fun _ => ZMod 7)
        (fun _ => 7) := {
      z := fun _ => 3
      m := fun _ => 1
      cm := fun _ => signerCommit 2 3 (sampleSignerCoins 7)
      S := fun _ => signerRespond 4 (sampleSignerCoins 7) }
    toyHash 7 0 0 3 1 ≠ toyHash 7 1 0 3 1 ∧
      Game.SuccWithin
          (sessionVerifyFailureGame (fun _ => toyHash 7) (fun _ => (2 : ZMod 7))
            (fun _ => (4 : ZMod 7) • 2))
          Within (fun _ _ => 0) ∧
        Within 0 () honestSess ∧
      Game.succProbability
          (sessionVerifyFailureGame (fun _ => toyHash 7) (fun _ => (2 : ZMod 7))
            (fun _ => (4 : ZMod 7) • 2)
            (invalidChalSplitAttack (fun _ => 7) (fun _ => 4) (fun _ => 3) (fun _ => 1)) 0) =
          1 ∧
        ¬ Game.SuccWithin
            (sessionVerifyFailureGame (fun _ => toyHash 7) (fun _ => (2 : ZMod 7))
              (fun _ => (4 : ZMod 7) • 2))
            (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hsound := sessionVerifyFailure_succWithin (fun _ => toyHash 7) (fun _ => (2 : ZMod 7))
    (fun _ => (4 : ZMod 7) • 2)
    (fun κ (_ : Unit) adv =>
      ∀ e, ViewValid (2 : ZMod 7) ((4 : ZMod 7) • 2) (adv.z κ) (adv.cm κ) e (adv.S κ e))
    (fun _ _ _ h => h)
  have hwit : ∀ e, ViewValid (2 : ZMod 7) ((4 : ZMod 7) • 2) 3
      (signerCommit 2 3 (sampleSignerCoins 7)) e (signerRespond 4 (sampleSignerCoins 7) e) :=
    viewValid_honest 2 3 4 (sampleSignerCoins 7)
  have hsucc := succProbability_sessionVerifyFailureGame_invalidChalSplitAttack
    (fun _ => toyHash 7) (fun _ => (2 : ZMod 7)) (fun _ => (4 : ZMod 7))
    (fun _ => (3 : ZMod 7)) (fun _ => (1 : ZMod 7)) 0 (by decide)
  have hnot : ¬ Game.SuccWithin
      (sessionVerifyFailureGame (fun _ => toyHash 7) (fun _ => (2 : ZMod 7))
        (fun _ => (4 : ZMod 7) • 2))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := fun h =>
    not_le_of_gt ((by norm_num : (1 / 2 : ℝ≥0) < 1).trans_eq hsucc.symm) (h 0 () _ trivial)
  exact ⟨by decide, hsound, hwit, hsucc, hnot⟩

private noncomputable def halfCoinFork (a b : Signature 7 × Signature 7) :
    ForkAdversary (fun _ => 7) where
  fork _ := (Cslib.Probability.PMF.uniformOfFintype Bool).map fun c => if c then a else b

private theorem succProbability_halfCoinFork_eq_zero {a b : Signature 7 × Signature 7}
    {P : Signature 7 × Signature 7 → Prop} (ha : ¬ P a) (hb : ¬ P b) :
    Game.succProbability (((halfCoinFork a b).fork 0).map fun p =>
      @decide (P p) (Classical.propDecidable _)) = 0 := by
  have hpure : ((halfCoinFork a b).fork 0).map (fun p =>
      @decide (P p) (Classical.propDecidable _)) = PMF.pure false := by
    calc ((halfCoinFork a b).fork 0).map (fun p => @decide (P p) (Classical.propDecidable _))
        = (Cslib.Probability.PMF.uniformOfFintype Bool).map (fun _ => false) := by
          dsimp only [halfCoinFork]
          rw [PMF.map_comp]
          congr 1
          funext c
          cases c
          · exact @decide_eq_false _ (Classical.propDecidable _) hb
          · exact @decide_eq_false _ (Classical.propDecidable _) ha
      _ = PMF.pure false := PMF.map_const _ false
  rw [hpure]
  simp [Game.succProbability]

private theorem succProbability_halfCoinFork_eq_half {a b : Signature 7 × Signature 7}
    {P : Signature 7 × Signature 7 → Prop} (ha : P a) (hb : ¬ P b) :
    Game.succProbability (((halfCoinFork a b).fork 0).map fun p =>
      @decide (P p) (Classical.propDecidable _)) = (1 / 2 : ℝ≥0) := by
  have hdist : ((halfCoinFork a b).fork 0).map (fun p =>
      @decide (P p) (Classical.propDecidable _)) =
      Cslib.Probability.PMF.uniformOfFintype Bool := by
    calc ((halfCoinFork a b).fork 0).map (fun p => @decide (P p) (Classical.propDecidable _))
        = (Cslib.Probability.PMF.uniformOfFintype Bool).map id := by
          dsimp only [halfCoinFork]
          rw [PMF.map_comp]
          congr 1
          funext c
          cases c
          · exact @decide_eq_false _ (Classical.propDecidable _) hb
          · exact @decide_eq_true _ (Classical.propDecidable _) ha
      _ = Cslib.Probability.PMF.uniformOfFintype Bool := PMF.map_id _
  rw [hdist]
  simp [Game.succProbability, Cslib.Probability.PMF.uniformOfFintype_apply,
    ENNReal.toNNReal_ofNat]

private theorem pblind_infoTrapdoor_fork_bounds_zmod7 :
    let forkInfoAdv := knownInfoTrapdoorFork (fun _ => 7) (fun _ => (5 : ZMod 7))
    let randInfoAdv :=
      halfCoinFork (⟨0, 0, (5 : ZMod 7), 0⟩, ⟨0, 0, 0, 1⟩) (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
    Game.succProbability (extractedPkDlogGame (G := fun _ => ZMod 7)
        (fun _ => (2 : ZMod 7)) (fun _ => (4 : ZMod 7) • 2) randInfoAdv 0) = 0 ∧
      Game.succProbability (extractedZDlogGame (G := fun _ => ZMod 7)
        (fun _ => (2 : ZMod 7)) (fun _ => (3 : ZMod 7)) randInfoAdv 0) = (1 / 2 : ℝ≥0) ∧
      Game.succProbability (forkGame (G := fun _ => ZMod 7) (fun _ => (2 : ZMod 7))
        (fun _ => (4 : ZMod 7) • 2) (fun _ => (3 : ZMod 7)) randInfoAdv 0) ≤ (1 / 2 : ℝ≥0) ∧
      Game.succProbability (forkGame (G := fun _ => ZMod 7) (fun _ => (2 : ZMod 7))
        (fun _ => (4 : ZMod 7) • 2) (fun _ => (3 : ZMod 7)) forkInfoAdv 0) = 1 ∧
      Game.succProbability (extractedZDlogGame (G := fun _ => ZMod 7)
        (fun _ => (2 : ZMod 7)) (fun _ => (3 : ZMod 7)) forkInfoAdv 0) = 1 ∧
      ¬ Game.SuccWithin (forkGame (G := fun _ => ZMod 7) (q := fun _ => 7) (fun _ => (2 : ZMod 7))
          (fun _ => (4 : ZMod 7) • 2) (fun _ => (3 : ZMod 7)))
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  let forkInfoAdv := knownInfoTrapdoorFork (fun _ => 7) (fun _ => (5 : ZMod 7))
  let randInfoAdv :=
    halfCoinFork (⟨0, 0, (5 : ZMod 7), 0⟩, ⟨0, 0, 0, 1⟩) (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  have hPk0 : Game.succProbability (extractedPkDlogGame (G := fun _ => ZMod 7)
      (fun _ => (2 : ZMod 7)) (fun _ => (4 : ZMod 7) • 2) randInfoAdv 0) = 0 := by
    rw [extractedPkDlogGame_eq]
    exact succProbability_halfCoinFork_eq_zero (fun h => h.1 rfl) fun h => h.1 rfl
  have hZHalf : Game.succProbability (extractedZDlogGame (G := fun _ => ZMod 7)
      (fun _ => (2 : ZMod 7)) (fun _ => (3 : ZMod 7)) randInfoAdv 0) = (1 / 2 : ℝ≥0) := by
    have hex : extractDlog (5 : ZMod 7) 0 0 1 • (2 : ZMod 7) = (3 : ZMod 7) := by
      have h5 : extractDlog (5 : ZMod 7) 0 0 1 = 5 := by simp [extractDlog]
      rw [h5]
      decide
    rw [extractedZDlogGame_eq]
    exact succProbability_halfCoinFork_eq_half ⟨by decide, hex⟩ fun h => h.1 rfl
  have hForkLe : Game.succProbability (forkGame (G := fun _ => ZMod 7) (fun _ => (2 : ZMod 7))
      (fun _ => (4 : ZMod 7) • 2) (fun _ => (3 : ZMod 7)) randInfoAdv 0) ≤ (1 / 2 : ℝ≥0) := by
    have hle := succProbability_forkGame_le (G := fun _ => ZMod 7) (fun _ => (2 : ZMod 7))
      (fun _ => (4 : ZMod 7) • 2) (fun _ => (3 : ZMod 7)) randInfoAdv 0
    rwa [hPk0, hZHalf, zero_add] at hle
  have hInfoSucc : Game.succProbability (forkGame (G := fun _ => ZMod 7)
      (fun _ => (2 : ZMod 7)) (fun _ => (4 : ZMod 7) • 2) (fun _ => (3 : ZMod 7))
      forkInfoAdv 0) = 1 :=
    succProbability_forkGame_knownInfoTrapdoorFork (fun _ => (2 : ZMod 7))
      (fun _ => (4 : ZMod 7) • 2) (fun _ => (3 : ZMod 7)) (fun _ => (5 : ZMod 7))
      (by decide) (by decide)
  have hZSucc : Game.succProbability (extractedZDlogGame (G := fun _ => ZMod 7)
      (fun _ => (2 : ZMod 7)) (fun _ => (3 : ZMod 7)) forkInfoAdv 0) = 1 :=
    succProbability_extractedZDlogGame_knownInfoTrapdoorFork (fun _ => (2 : ZMod 7))
      (fun _ => (3 : ZMod 7)) (fun _ => (5 : ZMod 7)) (by decide)
  have hnot : ¬ Game.SuccWithin (forkGame (G := fun _ => ZMod 7) (q := fun _ => 7)
      (fun _ => (2 : ZMod 7)) (fun _ => (4 : ZMod 7) • 2) (fun _ => (3 : ZMod 7)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := fun h =>
    not_le_of_gt ((by norm_num : (1 / 2 : ℝ≥0) < 1).trans_eq hInfoSucc.symm)
      (h 0 () forkInfoAdv trivial)
  exact ⟨hPk0, hZHalf, hForkLe, hInfoSucc, hZSucc, hnot⟩

private theorem pblind_verifyFork_bounds_zmod7 :
    let forkRealAdv : ForkAdversary (fun _ => 7) :=
      ⟨fun _ => PMF.pure (honestSig 7 2 4 3 1, forkRealSig7)⟩
    let randRealAdv := halfCoinFork (honestSig 7 2 4 3 1, forkRealSig7) (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
    Game.succProbability (extractedPkDlogGame (G := fun _ => ZMod 7)
        (fun _ => (2 : ZMod 7)) (fun _ => (4 : ZMod 7) • 2) randRealAdv 0) = (1 / 2 : ℝ≥0) ∧
      Game.succProbability (extractedZDlogGame (G := fun _ => ZMod 7)
        (fun _ => (2 : ZMod 7)) (fun _ => (3 : ZMod 7)) randRealAdv 0) = 0 ∧
      Game.succProbability (verifyForkGame (fun _ => toyHash 7) (fun _ => toyHashAlt 7)
        (fun _ => (2 : ZMod 7)) (fun _ => (4 : ZMod 7) • 2) (fun _ => (3 : ZMod 7))
        (fun _ => (1 : ZMod 7)) (fun _ => (1 : ZMod 7)) randRealAdv 0) ≤ (1 / 2 : ℝ≥0) ∧
      Game.succProbability (verifyForkGame (fun _ => toyHash 7) (fun _ => toyHashAlt 7)
        (fun _ => (2 : ZMod 7)) (fun _ => (4 : ZMod 7) • 2) (fun _ => (3 : ZMod 7))
        (fun _ => (1 : ZMod 7)) (fun _ => (1 : ZMod 7)) forkRealAdv 0) = 1 ∧
      ¬ Game.SuccWithin (verifyForkGame (fun _ => toyHash 7) (fun _ => toyHashAlt 7)
          (fun _ => (2 : ZMod 7)) (fun _ => (4 : ZMod 7) • 2) (fun _ => (3 : ZMod 7))
          (fun _ => (1 : ZMod 7)) (fun _ => (1 : ZMod 7)))
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  let forkRealAdv : ForkAdversary (fun _ => 7) :=
    ⟨fun _ => PMF.pure (honestSig 7 2 4 3 1, forkRealSig7)⟩
  let randRealAdv := halfCoinFork (honestSig 7 2 4 3 1, forkRealSig7) (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  have hPkHalf : Game.succProbability (extractedPkDlogGame (G := fun _ => ZMod 7)
      (fun _ => (2 : ZMod 7)) (fun _ => (4 : ZMod 7) • 2) randRealAdv 0) = (1 / 2 : ℝ≥0) := by
    have ht : (honestSig 7 2 4 3 1).omega ≠ forkRealSig7.omega ∧
        extractDlog (honestSig 7 2 4 3 1).rho (honestSig 7 2 4 3 1).omega
          forkRealSig7.rho forkRealSig7.omega • (2 : ZMod 7) = (4 : ZMod 7) • 2 := by
      decide +kernel
    rw [extractedPkDlogGame_eq]
    exact succProbability_halfCoinFork_eq_half ht fun h => h.1 rfl
  have hZ0 : Game.succProbability (extractedZDlogGame (G := fun _ => ZMod 7)
      (fun _ => (2 : ZMod 7)) (fun _ => (3 : ZMod 7)) randRealAdv 0) = 0 := by
    have hnd : ¬ (honestSig 7 2 4 3 1).delta ≠ forkRealSig7.delta := by decide +kernel
    rw [extractedZDlogGame_eq]
    exact succProbability_halfCoinFork_eq_zero (fun h => hnd h.1) fun h => h.1 rfl
  have hVerifyLe : Game.succProbability (verifyForkGame (fun _ => toyHash 7)
      (fun _ => toyHashAlt 7) (fun _ => (2 : ZMod 7)) (fun _ => (4 : ZMod 7) • 2)
      (fun _ => (3 : ZMod 7)) (fun _ => (1 : ZMod 7)) (fun _ => (1 : ZMod 7))
      randRealAdv 0) ≤ (1 / 2 : ℝ≥0) := by
    have hle := succProbability_verifyForkGame_le (fun _ => toyHash 7) (fun _ => toyHashAlt 7)
      (fun _ => (2 : ZMod 7)) (fun _ => (4 : ZMod 7) • 2) (fun _ => (3 : ZMod 7))
      (fun _ => (1 : ZMod 7)) (fun _ => (1 : ZMod 7)) randRealAdv 0
    rwa [hPkHalf, hZ0, add_zero] at hle
  have hRealSucc : Game.succProbability (verifyForkGame (fun _ => toyHash 7)
      (fun _ => toyHashAlt 7) (fun _ => (2 : ZMod 7)) (fun _ => (4 : ZMod 7) • 2)
      (fun _ => (3 : ZMod 7)) (fun _ => (1 : ZMod 7)) (fun _ => (1 : ZMod 7))
      forkRealAdv 0) = 1 := by
    have hv : verify (toyHash 7) 2 ((4 : ZMod 7) • 2) 3 1 (honestSig 7 2 4 3 1) ∧
        verify (toyHashAlt 7) 2 ((4 : ZMod 7) • 2) 3 1 forkRealSig7 ∧
        reconCommit (2 : ZMod 7) ((4 : ZMod 7) • 2) 3 (honestSig 7 2 4 3 1) =
          reconCommit 2 ((4 : ZMod 7) • 2) 3 forkRealSig7 ∧
        toyHash 7 (reconCommit (2 : ZMod 7) ((4 : ZMod 7) • 2) 3 (honestSig 7 2 4 3 1)).a
            (reconCommit (2 : ZMod 7) ((4 : ZMod 7) • 2) 3 (honestSig 7 2 4 3 1)).b 3 1 ≠
          toyHashAlt 7 (reconCommit (2 : ZMod 7) ((4 : ZMod 7) • 2) 3 (honestSig 7 2 4 3 1)).a
            (reconCommit (2 : ZMod 7) ((4 : ZMod 7) • 2) 3 (honestSig 7 2 4 3 1)).b 3 1 := by
      decide +kernel
    dsimp only [forkRealAdv]
    rw [verifyForkGame_eq, PMF.map, PMF.pure_bind]
    dsimp only [Function.comp_def]
    rw [@decide_eq_true _ (Classical.propDecidable _) hv]
    simp [Game.succProbability]
  have hnot : ¬ Game.SuccWithin (verifyForkGame (fun _ => toyHash 7) (fun _ => toyHashAlt 7)
      (fun _ => (2 : ZMod 7)) (fun _ => (4 : ZMod 7) • 2) (fun _ => (3 : ZMod 7))
      (fun _ => (1 : ZMod 7)) (fun _ => (1 : ZMod 7)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := fun h =>
    not_le_of_gt ((by norm_num : (1 / 2 : ℝ≥0) < 1).trans_eq hRealSucc.symm)
      (h 0 () forkRealAdv trivial)
  exact ⟨hPkHalf, hZ0, hVerifyLe, hRealSucc, hnot⟩

/-! ### 2. Weak Secret Sharing (`params4` over `ZMod 7`, `params3` & `params1` over `ZMod 5`) -/

private theorem wss_privacy_and_attack_zmod7 :
    let Within : ℕ → Unit → SharingPrivacyAdversary (fun _ => ZMod 7) (fun _ => Fin 4) →
        Prop := fun κ _ adv => (adv.corrupt κ).card ≤ 1
    let privWit : SharingPrivacyAdversary (fun _ => ZMod 7) (fun _ => Fin 4) := {
      corrupt := fun _ => {0}
      corruptDispute := fun _ _ => ∅
      s₀ := fun _ => 2
      s₁ := fun _ => 5
      distinguish := fun _ v => PMF.pure (decide (v.1 ⟨0, by decide⟩ = 0)) }
    Game.IndistinguishableWithin
        (sharingPrivacyGame (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
          (fun _ => params4) true)
        (sharingPrivacyGame (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
          (fun _ => params4) false)
        Within (fun _ _ => 0) ∧
      Within 0 () privWit ∧
      Game.advantage
          (sharingPrivacyGame (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
            (fun _ => params4) true
            (shareRecoveryAttack (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
              (fun _ => params4) (fun _ => {0, 1}) (fun _ _ => ∅)
              (fun _ => 2) (fun _ => 5)) 0)
          (sharingPrivacyGame (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
            (fun _ => params4) false
            (shareRecoveryAttack (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
              (fun _ => params4) (fun _ => {0, 1}) (fun _ _ => ∅)
              (fun _ => 2) (fun _ => 5)) 0) = 1 ∧
      ¬ Game.IndistinguishableWithin
          (sharingPrivacyGame (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
            (fun _ => params4) true)
          (sharingPrivacyGame (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
            (fun _ => params4) false)
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hpriv := wss_privacy_indistinguishableWithin (F := fun _ => ZMod 7)
    (Party := fun _ => Fin 4) (fun _ => params4)
    (fun κ (_ : Unit) adv => (adv.corrupt κ).card ≤ 1) fun _ _ _ h => h
  have hadv := advantage_sharingPrivacyGame_shareRecoveryAttack (F := fun _ => ZMod 7)
    (Party := fun _ => Fin 4) (fun _ => params4) (fun _ => {0, 1}) (fun _ _ => ∅)
    (fun _ => (2 : ZMod 7)) (fun _ => (5 : ZMod 7)) (κ := 0) (by decide) (by decide)
  exact ⟨hpriv, by decide, hadv, Game.IndistinguishableWithin.not_of_lt 0 () _ trivial
    ((by norm_num : (1 / 2 : ℝ≥0) < 1).trans_eq hadv.symm)⟩

private theorem wss_validity_and_falseAccuse_bounds :
    let Within : ℕ → Unit → WSSValidityAdversary (fun _ => ZMod 7) (fun _ => Fin 4)
        (fun _ => params4) → Prop := fun κ _ adv =>
      (adv.corrupt κ).card ≤ 1 ∧ adv.disputed κ ⊆ adv.corrupt κ ∧
      ∀ rnd : Randomness params4,
        (∀ i ∉ adv.corrupt κ, adv.w κ rnd i = share params4 rnd (adv.s κ) i) ∧
        (∀ j ∉ adv.corrupt κ, ∀ i ∉ adv.corrupt κ, adv.accuse κ rnd j i = false) ∧
        (∀ j ∉ adv.corrupt κ, ∀ c ∈ adv.corrupt κ,
          adv.w κ rnd c ≠ share params4 rnd (adv.s κ) c → adv.accuse κ rnd j c = true)
    let honestVal : WSSValidityAdversary (fun _ => ZMod 7) (fun _ => Fin 4)
        (fun _ => params4) := {
      corrupt := fun _ => {3}
      disputed := fun _ => ∅
      s := fun _ => 2
      w := fun _ rnd => share params4 rnd 2
      accuse := fun _ _ _ _ => false }
    Game.SuccWithin
        (wssValidityFailureGame (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
          (fun _ => params4))
        Within (fun _ _ => 0) ∧
      Within 0 () honestVal ∧
      Game.succProbability
          (wssValidityFailureGame (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
            (fun _ => params4)
            (falseAccusationValidityAttack (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
              (fun _ => params4) (fun _ => {0, 2, 3}) (fun _ => 4)) 0) = 1 ∧
      ¬ Game.SuccWithin
          (wssValidityFailureGame (F := fun _ => ZMod 5) (Party := fun _ => Fin 1)
            (fun _ => params1))
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hval := wssValidity_succWithin (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
    (fun _ => params4)
    (fun κ (_ : Unit) adv =>
      (adv.corrupt κ).card ≤ 1 ∧ adv.disputed κ ⊆ adv.corrupt κ ∧
      ∀ rnd : Randomness params4,
        (∀ i ∉ adv.corrupt κ, adv.w κ rnd i = share params4 rnd (adv.s κ) i) ∧
        (∀ j ∉ adv.corrupt κ, ∀ i ∉ adv.corrupt κ, adv.accuse κ rnd j i = false) ∧
        (∀ j ∉ adv.corrupt κ, ∀ c ∈ adv.corrupt κ,
          adv.w κ rnd c ≠ share params4 rnd (adv.s κ) c → adv.accuse κ rnd j c = true))
    (fun _ => by decide) fun _ _ _ h => h
  have hwit : ({3} : Finset (Fin 4)).card ≤ 1 ∧ (∅ : Finset (Fin 4)) ⊆ {3} ∧
      ∀ rnd : Randomness params4,
        (∀ i ∉ ({3} : Finset (Fin 4)), share params4 rnd 2 i = share params4 rnd 2 i) ∧
        (∀ j ∉ ({3} : Finset (Fin 4)), ∀ i ∉ ({3} : Finset (Fin 4)), false = false) ∧
        (∀ j ∉ ({3} : Finset (Fin 4)), ∀ c ∈ ({3} : Finset (Fin 4)),
          share params4 rnd 2 c ≠ share params4 rnd 2 c → false = true) :=
    ⟨by decide, Finset.empty_subset _, fun _ =>
      ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ hne => absurd rfl hne⟩⟩
  have hsucc4 := succProbability_wssValidityFailureGame_falseAccusation
    (F := fun _ => ZMod 7) (Party := fun _ => Fin 4) (fun _ => params4)
    (fun _ => {0, 2, 3}) (fun _ => (4 : ZMod 7)) (κ := 0) (by decide)
  have hsucc1 := succProbability_wssValidityFailureGame_falseAccusation
    (F := fun _ => ZMod 5) (Party := fun _ => Fin 1) (fun _ => params1)
    (fun _ => {0}) (fun _ => (3 : ZMod 5)) (κ := 0) (by decide)
  have hnot1 : ¬ Game.SuccWithin
      (wssValidityFailureGame (F := fun _ => ZMod 5) (Party := fun _ => Fin 1)
        (fun _ => params1))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := fun h =>
    not_le_of_gt ((by norm_num : (1 / 2 : ℝ≥0) < 1).trans_eq hsucc1.symm) (h 0 () _ trivial)
  exact ⟨hval, hwit, hsucc4, hnot1⟩

private theorem wss_weakBinding_and_equivocation_break :
    let Within : ℕ → Unit → WSSBindingAdversary (fun _ => ZMod 7) (fun _ => Fin 4) → Prop :=
      fun κ _ adv =>
        (adv.corrupt κ).card ≤ 1 ∧ acceptsSharing params4 (adv.disputed κ) ∧
        ∀ wa ∈ (adv.strategy κ).support,
          (∀ i ∈ honestCore (adv.corrupt κ) (adv.disputed κ), wa.1 i = adv.v κ i) ∧
          (∀ j ∉ adv.corrupt κ, ∀ i ∈ honestCore (adv.corrupt κ) (adv.disputed κ),
            wa.2 j i = false)
    let bindWit : WSSBindingAdversary (fun _ => ZMod 7) (fun _ => Fin 4) := {
      corrupt := fun _ => {3}
      disputed := fun _ => {2}
      v := fun _ => share params4 (fun _ => 3) 2
      strategy := fun _ => PMF.pure (share params4 (fun _ => 3) 2, fun _ _ => false) }
    Game.SuccWithin
        (wssBindingBreakGame (F := fun _ => ZMod 7) (Party := fun _ => Fin 4)
          (fun _ => params4))
        Within (fun _ _ => 0) ∧
      Within 0 () bindWit ∧
      ¬ Game.SuccWithin
          (wssBindingBreakGame (F := fun _ => ZMod 5) (Party := fun _ => Fin 3)
            (fun _ => params3))
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hwb := wssWeakBinding_succWithin (F := fun _ => ZMod 7)
    (Party := fun _ => Fin 4) (fun _ => params4)
    (fun κ (_ : Unit) adv =>
      (adv.corrupt κ).card ≤ 1 ∧ acceptsSharing params4 (adv.disputed κ) ∧
      ∀ wa ∈ (adv.strategy κ).support,
        (∀ i ∈ honestCore (adv.corrupt κ) (adv.disputed κ), wa.1 i = adv.v κ i) ∧
        (∀ j ∉ adv.corrupt κ, ∀ i ∈ honestCore (adv.corrupt κ) (adv.disputed κ),
          wa.2 j i = false))
    (fun _ => by decide) fun _ _ _ h => h
  have hwit : ({3} : Finset (Fin 4)).card ≤ 1 ∧ acceptsSharing params4 ({2} : Finset (Fin 4)) ∧
      ∀ wa ∈ (PMF.pure (share params4 (fun _ => 3) 2,
          fun (_ _ : Fin 4) => false)).support,
        (∀ i ∈ honestCore {3} {2}, wa.1 i = share params4 (fun _ => 3) 2 i) ∧
        (∀ j ∉ ({3} : Finset (Fin 4)), ∀ i ∈ honestCore {3} {2}, wa.2 j i = false) := by
    refine ⟨by decide, by decide, fun wa hwa => ?_⟩
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hwa
    subst hwa
    exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hcoreLe : ∀ _ : ℕ, (honestCore ({2} : Finset (Fin 3)) ({1} : Finset (Fin 3))).card ≤
      params3.threshold := fun _ => by decide
  have hsucc := succProbability_wssBindingBreakGame_coreEquivocation
    (F := fun _ => ZMod 5) (Party := fun _ => Fin 3) (fun _ => params3)
    (fun _ => {2}) (fun _ => {1}) hcoreLe (κ := 0) (by decide)
  have hnot : ¬ Game.SuccWithin
      (wssBindingBreakGame (F := fun _ => ZMod 5) (Party := fun _ => Fin 3)
        (fun _ => params3))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := fun h =>
    not_le_of_gt ((by norm_num : (1 / 2 : ℝ≥0) < 1).trans_eq hsucc.symm) (h 0 () _ trivial)
  exact ⟨hwb, hwit, hnot⟩

end CslibFrontierTests.Crypto.ConcretePBlindWss
