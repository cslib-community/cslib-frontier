/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.AOSRingSig.Concrete
import CslibFrontier.Crypto.Protocols.FROST.Concrete
import CslibFrontierTests.Crypto.AOSRingSig
import CslibFrontierTests.Crypto.FROST

/-!
# Behavioral and Boundary Tests for Ring and Threshold Signature Concrete Games

Checked finite behavioral tests and boundary checks exercising the `@[expose]` concrete games of
`CslibFrontier.Crypto.Protocols.AOSRingSig.Concrete` and
`CslibFrontier.Crypto.Protocols.FROST.Concrete` across the `module` boundary over `ZMod 7` and
`ZMod 7 × ZMod 7`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteRingThresholdSig

open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Probability
open scoped NNReal

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. CDS and AOS ring-signature guard and completeness behavior -/

private theorem cdsAnonymity_guard_and_ring2d_behavior :
    (AOSRingSig.cdsAnonymityGame (Adversary := Unit)
        (G := fun _ => ZMod 7) (M := fun _ => ZMod 7) (St := fun _ => Unit)
        (q := fun _ => 7) (ringSize := fun _ => 3)
        (fun _ => 3) (fun _ => AOSRingSig.toyHashCDS 7)
        (fun _ => AOSRingSig.ring7) (fun _ => AOSRingSig.sks7)
        (fun _ _ => PMF.pure ((), 5, 0, 2))
        (fun _ _ _ sig => PMF.pure (decide (AOSRingSig.verify 3 (AOSRingSig.toyHashCDS 7)
          AOSRingSig.ring7 5 sig)))
        false () 0 = PMF.pure true) ∧
    (AOSRingSig.cdsAnonymityGame (Adversary := Unit)
        (G := fun _ => ZMod 7) (M := fun _ => ZMod 7) (St := fun _ => Unit)
        (q := fun _ => 7) (ringSize := fun _ => 3)
        (fun _ => 3) (fun _ => AOSRingSig.toyHashCDS 7)
        (fun _ => AOSRingSig.ring7) (fun _ => 0)
        (fun _ _ => PMF.pure ((), 5, 0, 2))
        (fun _ _ _ sig => PMF.pure (decide (AOSRingSig.verify 3 (AOSRingSig.toyHashCDS 7)
          AOSRingSig.ring7 5 sig)))
        false () 0 = PMF.pure false) ∧
    (AOSRingSig.cdsAnonymityGame (Adversary := Unit)
        (G := fun _ => ZMod 7 × ZMod 7) (M := fun _ => ZMod 7) (St := fun _ => Unit)
        (q := fun _ => 7) (ringSize := fun _ => 3)
        (fun _ => AOSRingSig.g2d) (fun _ => AOSRingSig.toyHashCDS2d)
        (fun _ => AOSRingSig.ring2d) (fun _ => ![2, 0, 5])
        (fun _ _ => PMF.pure ((), 4, 0, 2))
        (fun _ _ _ sig => PMF.pure (decide (AOSRingSig.verify AOSRingSig.g2d
          AOSRingSig.toyHashCDS2d AOSRingSig.ring2d 4 sig)))
        true () 0 = PMF.pure true) := by
  refine ⟨?_, ?_, ?_⟩
  · have hok : AOSRingSig.ring7 0 = AOSRingSig.sks7 0 • (3 : ZMod 7) ∧
        AOSRingSig.ring7 2 = AOSRingSig.sks7 2 • (3 : ZMod 7) := by decide
    simp only [AOSRingSig.cdsAnonymityGame, Cslib.Probability.PMF.monad_bind_eq_bind,
      PMF.pure_bind]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hok)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [AOSRingSig.signDist, Cslib.Probability.PMF.monad_bind_eq_bind,
      Cslib.Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
      AOSRingSig.verify_sign (3 : ZMod 7) (AOSRingSig.toyHashCDS 7) AOSRingSig.ring7 5 0 hok.1,
      decide_true, PMF.bind_const]
  · have hbad : ¬ (AOSRingSig.ring7 0 = (0 : ZMod 7) • (3 : ZMod 7) ∧
        AOSRingSig.ring7 2 = (0 : ZMod 7) • (3 : ZMod 7)) := by decide
    simp only [AOSRingSig.cdsAnonymityGame, Cslib.Probability.PMF.monad_bind_eq_bind,
      PMF.pure_bind, Pi.zero_apply]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hbad)]
  · have hok : AOSRingSig.ring2d 0 = (![2, 0, 5] : Fin 3 → ZMod 7) 0 • AOSRingSig.g2d ∧
        AOSRingSig.ring2d 2 = (![2, 0, 5] : Fin 3 → ZMod 7) 2 • AOSRingSig.g2d := by decide
    simp only [AOSRingSig.cdsAnonymityGame, Cslib.Probability.PMF.monad_bind_eq_bind,
      PMF.pure_bind]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hok)]
    simp only [↓reduceIte]
    simp only [AOSRingSig.signDist, Cslib.Probability.PMF.monad_bind_eq_bind,
      Cslib.Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
      AOSRingSig.verify_sign AOSRingSig.g2d AOSRingSig.toyHashCDS2d AOSRingSig.ring2d 4 2 hok.2,
      decide_true, PMF.bind_const]

private theorem aosAnonymity_guard_and_ring2d_behavior :
    (AOSRingSig.aosAnonymityGame (Adversary := Unit)
        (G := fun _ => ZMod 7) (M := fun _ => ZMod 7) (St := fun _ => Unit)
        (q := fun _ => 7) (ringSize := fun _ => 3)
        (fun _ => 3) (fun _ => AOSRingSig.toyHashAOS 7)
        (fun _ => AOSRingSig.ring7) (fun _ => AOSRingSig.sks7)
        (fun _ _ => PMF.pure ((), 5, 1, 2))
        (fun _ _ _ sig => PMF.pure (decide (AOSRingSig.aosVerify 3 (AOSRingSig.toyHashAOS 7)
          AOSRingSig.ring7 5 sig)))
        false () 0 = PMF.pure true) ∧
    (AOSRingSig.aosAnonymityGame (Adversary := Unit)
        (G := fun _ => ZMod 7) (M := fun _ => ZMod 7) (St := fun _ => Unit)
        (q := fun _ => 7) (ringSize := fun _ => 3)
        (fun _ => 3) (fun _ => AOSRingSig.toyHashAOS 7)
        (fun _ => AOSRingSig.ring7) (fun _ => 0)
        (fun _ _ => PMF.pure ((), 5, 1, 2))
        (fun _ _ _ sig => PMF.pure (decide (AOSRingSig.aosVerify 3 (AOSRingSig.toyHashAOS 7)
          AOSRingSig.ring7 5 sig)))
        false () 0 = PMF.pure false) ∧
    (AOSRingSig.aosAnonymityGame (Adversary := Unit)
        (G := fun _ => ZMod 7 × ZMod 7) (M := fun _ => ZMod 7) (St := fun _ => Unit)
        (q := fun _ => 7) (ringSize := fun _ => 3)
        (fun _ => AOSRingSig.g2d) (fun _ => AOSRingSig.toyHashAOS2d)
        (fun _ => AOSRingSig.ring2d) (fun _ => ![2, 0, 5])
        (fun _ _ => PMF.pure ((), 4, 0, 2))
        (fun _ _ _ sig => PMF.pure (decide (AOSRingSig.aosVerify AOSRingSig.g2d
          AOSRingSig.toyHashAOS2d AOSRingSig.ring2d 4 sig)))
        true () 0 = PMF.pure true) := by
  refine ⟨?_, ?_, ?_⟩
  · have hok : AOSRingSig.ring7 1 = AOSRingSig.sks7 1 • (3 : ZMod 7) ∧
        AOSRingSig.ring7 2 = AOSRingSig.sks7 2 • (3 : ZMod 7) := by decide
    simp only [AOSRingSig.aosAnonymityGame, Cslib.Probability.PMF.monad_bind_eq_bind,
      PMF.pure_bind]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hok)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [AOSRingSig.aosSignDist, Cslib.Probability.PMF.monad_bind_eq_bind,
      Cslib.Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
      AOSRingSig.aosVerify_aosSign (3 : ZMod 7) (AOSRingSig.toyHashAOS 7) AOSRingSig.ring7 5 1
        hok.1,
      decide_true, PMF.bind_const]
  · have hbad : ¬ (AOSRingSig.ring7 1 = (0 : ZMod 7) • (3 : ZMod 7) ∧
        AOSRingSig.ring7 2 = (0 : ZMod 7) • (3 : ZMod 7)) := by decide
    simp only [AOSRingSig.aosAnonymityGame, Cslib.Probability.PMF.monad_bind_eq_bind,
      PMF.pure_bind, Pi.zero_apply]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hbad)]
  · have hok : AOSRingSig.ring2d 0 = (![2, 0, 5] : Fin 3 → ZMod 7) 0 • AOSRingSig.g2d ∧
        AOSRingSig.ring2d 2 = (![2, 0, 5] : Fin 3 → ZMod 7) 2 • AOSRingSig.g2d := by decide
    simp only [AOSRingSig.aosAnonymityGame, Cslib.Probability.PMF.monad_bind_eq_bind,
      PMF.pure_bind]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hok)]
    simp only [↓reduceIte]
    simp only [AOSRingSig.aosSignDist, Cslib.Probability.PMF.monad_bind_eq_bind,
      Cslib.Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
      AOSRingSig.aosVerify_aosSign AOSRingSig.g2d AOSRingSig.toyHashAOS2d AOSRingSig.ring2d 4 2
        hok.2,
      decide_true, PMF.bind_const]

/-! ### 2. FROST concrete quorum nonce uniformity, SHVZK, and nonce-reuse boundaries -/

private theorem frostAggNonce_honest_vs_noHonest_boundary :
    (Game.succProbability
        (FROST.frostAggNonceRealGame (Adversary := Unit) (Party := fun _ => Fin 3)
          (q := fun _ => 7) (fun _ => FROST.quorum01) (fun _ => 0)
          (fun _ => FROST.nonces7) (fun _ => FROST.rho7A)
          (fun _ _ x => PMF.pure (decide (x = 0))) () 0) = (7 : ℝ≥0)⁻¹) ∧
    (FROST.frostAggNonceRealGame (Adversary := Unit) (Party := fun _ => Fin 3)
        (q := fun _ => 7) (fun _ => FROST.quorum01) (fun _ => 2)
        (fun _ => FROST.nonces7) (fun _ => FROST.rho7A)
        (fun _ _ x => PMF.pure (decide (x =
          FROST.aggEffectiveNonce FROST.quorum01 FROST.nonces7 FROST.rho7A))) () 0 =
      PMF.pure true) ∧
    (Game.advantage
        (FROST.frostAggNonceRealGame (Adversary := Unit) (Party := fun _ => Fin 3)
          (q := fun _ => 7) (fun _ => FROST.quorum01) (fun _ => 2)
          (fun _ => FROST.nonces7) (fun _ => FROST.rho7A)
          (fun _ _ x => PMF.pure (decide (x =
            FROST.aggEffectiveNonce FROST.quorum01 FROST.nonces7 FROST.rho7A))) () 0)
        (FROST.frostAggNonceIdealGame (Adversary := Unit) (q := fun _ => 7)
          (fun _ _ x => PMF.pure (decide (x =
            FROST.aggEffectiveNonce FROST.quorum01 FROST.nonces7 FROST.rho7A))) () 0) =
      1 - (7 : ℝ≥0)⁻¹) := by
  have hconst : ∀ np : FROST.NoncePair 7,
      FROST.aggEffectiveNonce FROST.quorum01 (Function.update FROST.nonces7 2 np) FROST.rho7A =
        FROST.aggEffectiveNonce FROST.quorum01 FROST.nonces7 FROST.rho7A := by
    intro np
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ 2 := by
      intro he
      subst he
      exact absurd hi (by decide)
    simp [Function.update_of_ne hne]
  have hreal2 : FROST.frostAggNonceRealGame (Adversary := Unit) (Party := fun _ => Fin 3)
      (q := fun _ => 7) (fun _ => FROST.quorum01) (fun _ => 2)
      (fun _ => FROST.nonces7) (fun _ => FROST.rho7A)
      (fun _ _ x => PMF.pure (decide (x =
        FROST.aggEffectiveNonce FROST.quorum01 FROST.nonces7 FROST.rho7A))) () 0 =
      PMF.pure true := by
    simp only [FROST.frostAggNonceRealGame, Cslib.Probability.PMF.monad_bind_eq_bind, hconst,
      decide_true]
    exact (PMF.uniformOfFintype (FROST.NoncePair 7)).bind_const _
  refine ⟨?_, hreal2, ?_⟩
  · rw [FROST.frostAggNonceRealGame_eq_ideal _ _ _ (by decide), FROST.frostAggNonceIdealGame,
      Game.succProbability]
    simp [PMF.bind_apply, PMF.uniformOfFintype_apply, ZMod.card, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_ofNat]
  · rw [hreal2, Game.advantage_pure_true_left, Game.failProbability_eq,
      FROST.frostAggNonceIdealGame, Game.succProbability]
    simp [PMF.bind_apply, PMF.uniformOfFintype_apply, ZMod.card, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_ofNat]

private theorem frostShareSHVZK_valid_vs_badVk_boundary :
    (FROST.frostShareRealGame (Adversary := Unit) (G := fun _ => ZMod 7) (q := fun _ => 7)
        (fun _ => 1) (fun _ => FROST.rho7A 0) (fun _ => FROST.lam01Mod7 0)
        (fun _ => FROST.shares7 0) (fun _ => FROST.hSig7 FROST.groupR01Mod7 5 0)
        (fun _ _ tr => PMF.pure (decide (FROST.verifyShare (1 : ZMod 7) tr.commit
          (FROST.rho7A 0) (FROST.lam01Mod7 0) (FROST.hSig7 FROST.groupR01Mod7 5 0)
          (FROST.vk7 0) tr.z))) () 0 = PMF.pure true) ∧
    (FROST.frostShareRealGame (Adversary := Unit) (G := fun _ => ZMod 7) (q := fun _ => 7)
        (fun _ => 1) (fun _ => FROST.rho7A 0) (fun _ => FROST.lam01Mod7 0)
        (fun _ => FROST.shares7 0) (fun _ => FROST.hSig7 FROST.groupR01Mod7 5 0)
        (fun _ _ tr => PMF.pure (decide (FROST.verifyShare (1 : ZMod 7) tr.commit
          (FROST.rho7A 0) (FROST.lam01Mod7 0) (FROST.hSig7 FROST.groupR01Mod7 5 0)
          (FROST.vk7 0 + 1) tr.z))) () 0 = PMF.pure false) ∧
    (FROST.frostShareSimGame (Adversary := Unit) (G := fun _ => ZMod 7) (q := fun _ => 7)
        (fun _ => 1) (fun _ => FROST.vk7 0 + 1) (fun _ => FROST.rho7A 0)
        (fun _ => FROST.lam01Mod7 0) (fun _ => FROST.hSig7 FROST.groupR01Mod7 5 0)
        (fun _ _ tr => PMF.pure (decide (FROST.verifyShare (1 : ZMod 7) tr.commit
          (FROST.rho7A 0) (FROST.lam01Mod7 0) (FROST.hSig7 FROST.groupR01Mod7 5 0)
          (FROST.vk7 0 + 1) tr.z))) () 0 = PMF.pure true) := by
  refine ⟨?_, ?_, ?_⟩
  · have hvk : FROST.vk7 0 = FROST.shares7 0 • (1 : ZMod 7) := rfl
    simp only [FROST.frostShareRealGame, Cslib.Probability.PMF.monad_bind_eq_bind, hvk,
      FROST.verifyShare_partialSign, decide_true]
    exact (PMF.uniformOfFintype (FROST.NoncePair 7)).bind_const _
  · have hfail : ∀ np : FROST.NoncePair 7,
        ¬ FROST.verifyShare (1 : ZMod 7) (FROST.commitNonces (1 : ZMod 7) np) (FROST.rho7A 0)
            (FROST.lam01Mod7 0) (FROST.hSig7 FROST.groupR01Mod7 5 0) (FROST.vk7 0 + 1)
            (FROST.partialSign np (FROST.rho7A 0) (FROST.lam01Mod7 0) (FROST.shares7 0)
              (FROST.hSig7 FROST.groupR01Mod7 5 0)) := by
      intro np hver
      have h0 := (FROST.verifyShare_partialSign (1 : ZMod 7) np (FROST.rho7A 0)
        (FROST.lam01Mod7 0) (FROST.shares7 0) (FROST.hSig7 FROST.groupR01Mod7 5 0)).symm.trans
        hver
      have hsmul : (FROST.hSig7 FROST.groupR01Mod7 5 0 * FROST.lam01Mod7 0) •
            (FROST.shares7 0 • (1 : ZMod 7)) =
          (FROST.hSig7 FROST.groupR01Mod7 5 0 * FROST.lam01Mod7 0) • (FROST.vk7 0 + 1) :=
        add_left_cancel h0
      have hcl : FROST.hSig7 FROST.groupR01Mod7 5 0 * FROST.lam01Mod7 0 ≠ 0 := by decide
      have hinv := congrArg ((FROST.hSig7 FROST.groupR01Mod7 5 0 * FROST.lam01Mod7 0)⁻¹ • ·) hsmul
      rw [inv_smul_smul₀ hcl, inv_smul_smul₀ hcl] at hinv
      exact (by decide : FROST.vk7 0 + 1 ≠ FROST.shares7 0 • (1 : ZMod 7)) hinv.symm
    simp only [FROST.frostShareRealGame, Cslib.Probability.PMF.monad_bind_eq_bind, hfail,
      decide_false]
    exact (PMF.uniformOfFintype (FROST.NoncePair 7)).bind_const _
  · have hsim : ∀ ze : ZMod 7 × ZMod 7,
        FROST.verifyShare (1 : ZMod 7)
          (FROST.simShareTranscript (1 : ZMod 7) (FROST.vk7 0 + 1) (FROST.rho7A 0)
            (FROST.lam01Mod7 0) (FROST.hSig7 FROST.groupR01Mod7 5 0) ze.1 ze.2).commit
          (FROST.rho7A 0) (FROST.lam01Mod7 0) (FROST.hSig7 FROST.groupR01Mod7 5 0)
          (FROST.vk7 0 + 1)
          (FROST.simShareTranscript (1 : ZMod 7) (FROST.vk7 0 + 1) (FROST.rho7A 0)
            (FROST.lam01Mod7 0) (FROST.hSig7 FROST.groupR01Mod7 5 0) ze.1 ze.2).z := by
      intro ⟨z, e⟩
      simp only [FROST.simShareTranscript, FROST.verifyShare, FROST.boundCommit]
      abel
    simp only [FROST.frostShareSimGame, Cslib.Probability.PMF.monad_bind_eq_bind, hsim,
      decide_true]
    exact (PMF.uniformOfFintype (ZMod 7 × ZMod 7)).bind_const _

private theorem frostNonceReuse_vs_activeBinding_boundary :
    (FROST.frostShareRecoveryGame (Adversary := Unit) (q := fun _ => 7)
        (fun _ => 5) (fun _ => 4) (fun _ => 0) (fun _ => 0)
        (fun _ => FROST.lam01Mod7 0) (fun _ => FROST.shares7 0) (fun _ => 1) (fun _ => 4)
        (fun _ _ z₁ z₂ => PMF.pure ((z₁ - z₂) * (FROST.lam01Mod7 0 * (1 - 4))⁻¹)) () 0 =
      PMF.pure true) ∧
    (FROST.frostShareRecoveryGame (Adversary := Unit) (q := fun _ => 7)
        (fun _ => 5) (fun _ => 4) (fun _ => 1) (fun _ => 2)
        (fun _ => FROST.lam01Mod7 0) (fun _ => FROST.shares7 0) (fun _ => 1) (fun _ => 4)
        (fun _ _ z₁ z₂ => PMF.pure ((z₁ - z₂) * (FROST.lam01Mod7 0 * (1 - 4))⁻¹)) () 0 ≠
      PMF.pure true) := by
  refine ⟨?_, ?_⟩
  · have heff (d : ZMod 7) :
        FROST.effectiveNonce ⟨d, (5 : ZMod 7)⟩ 0 = FROST.effectiveNonce ⟨d, (4 : ZMod 7)⟩ 0 := by
      simp [FROST.effectiveNonce]
    simp only [FROST.frostShareRecoveryGame, Cslib.Probability.PMF.monad_bind_eq_bind]
    trans (PMF.uniformOfFintype (ZMod 7)).bind fun _ => PMF.pure true
    · congr 1
      funext d
      rw [PMF.pure_map, FROST.recoverShare_of_effectiveNonce_eq (heff d) (by decide) (by decide)]
      simp
    · exact (PMF.uniformOfFintype (ZMod 7)).bind_const _
  · intro heq
    have hl : FROST.lam01Mod7 0 * (1 - 4) = (1 : ZMod 7) := by decide
    have hd : decide
        (((FROST.partialSign ⟨0, 5⟩ 1 (FROST.lam01Mod7 0) (FROST.shares7 0) 1 -
            FROST.partialSign ⟨0, 4⟩ 2 (FROST.lam01Mod7 0) (FROST.shares7 0) 4) *
          (FROST.lam01Mod7 0 * (1 - 4))⁻¹) = FROST.shares7 0) = false := by
      rw [hl, inv_one, mul_one]
      decide
    have hmem : false ∈ (FROST.frostShareRecoveryGame (Adversary := Unit) (q := fun _ => 7)
        (fun _ => 5) (fun _ => 4) (fun _ => 1) (fun _ => 2)
        (fun _ => FROST.lam01Mod7 0) (fun _ => FROST.shares7 0) (fun _ => 1) (fun _ => 4)
        (fun _ _ z₁ z₂ => PMF.pure ((z₁ - z₂) * (FROST.lam01Mod7 0 * (1 - 4))⁻¹))
        () 0).support := by
      rw [FROST.frostShareRecoveryGame, Cslib.Probability.PMF.monad_bind_eq_bind,
        PMF.mem_support_bind_iff]
      refine ⟨(0 : ZMod 7), (PMF.mem_support_iff _ _).2 (by
        simp [PMF.uniformOfFintype_apply, ZMod.card]), ?_⟩
      simp only [PMF.pure_map, hd, PMF.support_pure, Set.mem_singleton_iff]
    rw [heq] at hmem
    simp at hmem

end CslibFrontierTests.Crypto.ConcreteRingThresholdSig
