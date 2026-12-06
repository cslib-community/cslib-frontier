/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.ProxySignature.Concrete
import CslibFrontier.Probability.PMF.Support
import Mathlib.Tactic.NormNum.Prime

set_option linter.privateModule false

/-!
# Tests for concrete ProxySignature games and boundaries

Direct checked witnesses over `ZMod 7` exercising:
* honest deterministic consistency (`verifyDelegation_delegate`,
  `deriveProxySk_smul_eq_proxyPubKey`, and `verifyAuthorizedProxySig_sign`),
* paired cross-proxy distinct-key reuse: fixed-hash collision break (`proxyHijackCollisionGame`,
  `succProbability_proxyHijackCollision_eq_one`), explicit same-key zero success probability
  (`sub.skE • g = p.pkP`), hash-separated rejection (`proxyHijackGame`), and `proxyHijackGame_eq` /
  `proxyHijackCollisionGame_eq` unfolding,
* paired retained-warrant replay: dropped-check break (`proxyWarrantDropGame`,
  `succProbability_proxyWarrantDrop_eq_one`), retained-warrant rejection (`proxyWarrantBindGame`),
  and `proxyWarrantBindGame_eq` / `proxyWarrantDropGame_eq` unfolding,
* `proxyAcceptGame` acceptance witnesses for `origSignerRogueAttacker` (without `skP`) and leaked
  `(del, skP)` signing,
* concrete supplied-fork boundaries on `delegationForkGame` (`delegationForkGame_eq`, `g = 0`
  rejection `= 0`, and unconditional `succWithin_suppliedDelegationFork_of_dlog` transfer) and
  `proxySigForkGame` (`proxySigForkGame_eq`, `= 1` extraction of `skP`).
-/

namespace CslibFrontierTests.Crypto.ConcreteProxySignature

open Cslib Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ProxySignature
open Cslib.Probability
open scoped NNReal

private theorem prime7 : Nat.Prime 7 := by norm_num

local instance : Fact (Nat.Prime 7) := ⟨prime7⟩

private def proxyHw7 (w : ℕ) (pkP kPt : ZMod 7) : ZMod 7 :=
  (w : ZMod 7) + 3 * pkP + 2 * kPt + 1

private def proxyHm7 (w : ℕ) (commitK : ZMod 7) (m : ℕ) (rPt : ZMod 7) : ZMod 7 :=
  (w : ZMod 7) + commitK + (m : ZMod 7) + 3 * rPt + 2

private abbrev proxySetup7 : Protocols.ProxySignature.Setup 7 where
  G := ZMod 7
  W := ℕ
  M := ℕ
  g := 2
  Hw := proxyHw7
  Hm := proxyHm7

private abbrev proxySetupColliding7 : Protocols.ProxySignature.Setup 7 where
  G := ZMod 7
  W := ℕ
  M := ℕ
  g := 2
  Hw := fun w _ kPt => (w : ZMod 7) + 2 * kPt + 1
  Hm := proxyHm7

private abbrev proxySetupZero7 : Protocols.ProxySignature.Setup 7 where
  G := ZMod 7
  W := ℕ
  M := ℕ
  g := 0
  Hw := proxyHw7
  Hm := proxyHm7

private noncomputable abbrev honestDel7 : Delegation (ZMod 7) ℕ 7 :=
  delegate proxySetup7.g proxySetup7.Hw 3 10 (4 • proxySetup7.g) 5

private noncomputable abbrev honestSig7 : ProxySig (ZMod 7) ℕ 7 :=
  Protocols.ProxySignature.sign proxySetup7.g proxySetup7.Hm (deriveProxySk 4 honestDel7)
    honestDel7 20 6

private noncomputable abbrev honestReplayInst7 : WarrantReplayInstance proxySetup7 :=
  ⟨6, 1, 10, 20, honestSig7⟩

private theorem honest7_consistent :
    verifyDelegation proxySetup7.g proxySetup7.Hw 6 1 honestDel7 = true ∧
      deriveProxySk 4 honestDel7 • proxySetup7.g =
        proxyPubKey proxySetup7.Hw 6 1 10 honestDel7.commitK ∧
      verifyAuthorizedProxySig proxySetup7 6 1 10 20 honestSig7 = true := by
  have hdel : verifyDelegation proxySetup7.g proxySetup7.Hw 6 (4 • proxySetup7.g) honestDel7 =
      true :=
    verifyDelegation_delegate proxySetup7.g proxySetup7.Hw (by decide : (6 : ZMod 7) = 3 • 2)
      10 (4 • proxySetup7.g) 5
  have hkey := deriveProxySk_smul_eq_proxyPubKey
    (rfl : (4 : ZMod 7) • proxySetup7.g = (4 : ZMod 7) • proxySetup7.g) hdel
  have hsig := verifyAuthorizedProxySig_sign proxySetup7
    (by decide : (6 : ZMod 7) = (3 : ZMod 7) • proxySetup7.g)
    (rfl : (4 : ZMod 7) • proxySetup7.g = (4 : ZMod 7) • proxySetup7.g) 10 5 20 6
  rw [← show (4 : ZMod 7) • proxySetup7.g = 1 from by decide]
  exact ⟨hdel, hkey, hsig⟩

private theorem proxyHijackCollision7_breaks :
    Game.succProbability (proxyHijackCollisionGame (fun _ => proxySetupColliding7)
        (fun _ => PMF.pure ⟨3, 1, 10, 5⟩)
        (hijackCollisionAttacker (fun _ => proxySetupColliding7)
          (fun _ => 2) (fun _ => 7) (fun _ => 4)) 0) = 1 ∧
      ¬ Game.SuccWithin (proxyHijackCollisionGame (fun _ => proxySetupColliding7)
          (fun _ => PMF.pure ⟨3, 1, 10, 5⟩))
        (fun (_ : ℕ) (_ : Unit) A => A = hijackCollisionAttacker
          (fun _ => proxySetupColliding7) (fun _ => 2) (fun _ => 7) (fun _ => 4))
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have heq : Game.succProbability (proxyHijackCollisionGame (fun _ => proxySetupColliding7)
      (fun _ => PMF.pure ⟨3, 1, 10, 5⟩)
      (hijackCollisionAttacker (fun _ => proxySetupColliding7)
        (fun _ => 2) (fun _ => 7) (fun _ => 4)) 0) = 1 := by
    refine succProbability_proxyHijackCollision_eq_one (fun _ => proxySetupColliding7)
      (fun _ => PMF.pure ⟨3, 1, 10, 5⟩) (fun _ => 2) (fun _ => 7) (fun _ => 4) 0 fun p hmem => ?_
    rw [PMF.mem_support_pure_iff] at hmem
    subst hmem
    exact ⟨by decide, by decide, rfl⟩
  refine ⟨heq, fun hsucc => ?_⟩
  have hle := hsucc 0 () _ rfl
  rw [heq] at hle
  exact absurd hle (by norm_num)

/-- External `module` test unfolding `proxyHijackGame_eq` and `proxyHijackCollisionGame_eq` directly
via `Game.withSetup`. -/
private theorem proxyHijack_unfolding_checks :
    (proxyHijackGame (fun _ => proxySetup7) (fun _ => PMF.pure ⟨3, 1, 10, 5⟩)
        (hijackCollisionAttacker (fun _ => proxySetup7) (fun _ => 2) (fun _ => 7) (fun _ => 4))
        0 =
      Game.withSetup (PMF.pure ⟨3, 1, 10, 5⟩) fun (p : DelegationParams proxySetup7) => do
        let pkO := p.skO • proxySetup7.g
        let del := delegate proxySetup7.g proxySetup7.Hw p.skO p.warrant p.pkP p.nonceK
        let sub ← hijackCollisionAttacker (fun _ => proxySetup7) (fun _ => 2) (fun _ => 7)
          (fun _ => 4) 0 pkO p.pkP del
        let pkE := sub.skE • proxySetup7.g
        return decide
          (proxySetup7.Hw del.warrant pkE del.commitK ≠
              proxySetup7.Hw del.warrant p.pkP del.commitK ∧
            pkO ≠ 0 ∧ pkE ≠ p.pkP ∧
            (verifyDelegation proxySetup7.g proxySetup7.Hw pkO pkE del = true ∨
              (proxySetup7.Hm del.warrant del.commitK sub.message (sub.nonceR • proxySetup7.g) ≠ 0 ∧
                verifyProxySig proxySetup7.g proxySetup7.Hw proxySetup7.Hm pkO pkE sub.message
                  (Protocols.ProxySignature.sign proxySetup7.g proxySetup7.Hm
                    (deriveProxySk sub.skE del) del sub.message sub.nonceR) = true)))) ∧
    (proxyHijackCollisionGame (fun _ => proxySetupColliding7) (fun _ => PMF.pure ⟨3, 1, 10, 5⟩)
        (hijackCollisionAttacker (fun _ => proxySetupColliding7)
          (fun _ => 2) (fun _ => 7) (fun _ => 4)) 0 =
      Game.withSetup (PMF.pure ⟨3, 1, 10, 5⟩)
        fun (p : DelegationParams proxySetupColliding7) => do
        let pkO := p.skO • proxySetupColliding7.g
        let del := delegate proxySetupColliding7.g proxySetupColliding7.Hw p.skO p.warrant p.pkP
          p.nonceK
        let sub ← hijackCollisionAttacker (fun _ => proxySetupColliding7)
          (fun _ => 2) (fun _ => 7) (fun _ => 4) 0 pkO p.pkP del
        let pkE := sub.skE • proxySetupColliding7.g
        return decide
          (pkO ≠ 0 ∧ pkE ≠ p.pkP ∧
            (verifyDelegation proxySetupColliding7.g proxySetupColliding7.Hw pkO pkE del = true ∨
              (proxySetupColliding7.Hm del.warrant del.commitK sub.message
                  (sub.nonceR • proxySetupColliding7.g) ≠ 0 ∧
                verifyProxySig proxySetupColliding7.g proxySetupColliding7.Hw
                  proxySetupColliding7.Hm pkO pkE sub.message
                  (Protocols.ProxySignature.sign proxySetupColliding7.g proxySetupColliding7.Hm
                    (deriveProxySk sub.skE del) del sub.message sub.nonceR) = true)))) :=
  ⟨proxyHijackGame_eq _ _ _ _, proxyHijackCollisionGame_eq _ _ _ _⟩

private theorem proxyHijackCollision7_sameKey_zero :
    Game.succProbability (proxyHijackCollisionGame (fun _ => proxySetupColliding7)
      (fun _ => PMF.pure ⟨3, 1, 10, 5⟩)
      (hijackCollisionAttacker (fun _ => proxySetupColliding7)
        (fun _ => 4) (fun _ => 7) (fun _ => 4)) 0) = 0 := by
  refine succProbability_proxyHijackCollision_sameKey_eq_zero (fun _ => proxySetupColliding7)
    (fun _ => PMF.pure ⟨3, 1, 10, 5⟩) _ 0 fun p hmem sub hsub => ?_
  rw [PMF.mem_support_pure_iff] at hmem
  simp only [hijackCollisionAttacker, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsub
  subst hmem hsub
  decide

private theorem proxyHijack7_distinctKey_rejected :
    Game.succProbability (proxyHijackGame (fun _ => proxySetup7)
      (fun _ => PMF.pure ⟨3, 1, 10, 5⟩)
      (hijackCollisionAttacker (fun _ => proxySetup7)
        (fun _ => 2) (fun _ => 7) (fun _ => 4)) 0) = 0 := by
  have hle := proxyHijack_succWithin (fun _ => proxySetup7) (fun _ => PMF.pure ⟨3, 1, 10, 5⟩)
    (fun (_ : ℕ) (_ : Unit) _ => True) 0 ()
    (hijackCollisionAttacker (fun _ => proxySetup7) (fun _ => 2) (fun _ => 7) (fun _ => 4))
    trivial
  exact le_antisymm hle zero_le

private theorem proxyWarrantDrop7_breaks :
    Game.succProbability (proxyWarrantDropGame (fun _ => proxySetup7)
        (fun _ => PMF.pure honestReplayInst7)
        (warrantDropAttacker (fun _ => proxySetup7) (fun _ => 11)) 0) = 1 ∧
      ¬ Game.SuccWithin (proxyWarrantDropGame (fun _ => proxySetup7)
          (fun _ => PMF.pure honestReplayInst7))
        (fun (_ : ℕ) (_ : Unit) A => A = warrantDropAttacker (fun _ => proxySetup7) (fun _ => 11))
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have heq : Game.succProbability (proxyWarrantDropGame (fun _ => proxySetup7)
      (fun _ => PMF.pure honestReplayInst7)
      (warrantDropAttacker (fun _ => proxySetup7) (fun _ => 11)) 0) = 1 := by
    refine succProbability_proxyWarrantDrop_eq_one (fun _ => proxySetup7)
      (fun _ => PMF.pure honestReplayInst7) (fun _ => 11) 0 fun inst hmem => ?_
    rw [PMF.mem_support_pure_iff] at hmem
    subst hmem
    refine ⟨rfl, by norm_num, ?_⟩
    have hdel : verifyDelegation proxySetup7.g proxySetup7.Hw 6 (4 • proxySetup7.g) honestDel7 =
        true :=
      verifyDelegation_delegate proxySetup7.g proxySetup7.Hw (by decide : (6 : ZMod 7) = 3 • 2)
        10 (4 • proxySetup7.g) 5
    have hsig := verifyProxySig_sign proxySetup7.g proxySetup7.Hw proxySetup7.Hm
      (skP := (4 : ZMod 7)) (rfl : 4 • proxySetup7.g = (4 : ZMod 7) • proxySetup7.g) hdel 20 6
    dsimp only [honestReplayInst7]
    rw [← show (4 : ZMod 7) • (2 : ZMod 7) = 1 from by decide]
    exact hsig
  refine ⟨heq, fun hsucc => ?_⟩
  have hle := hsucc 0 () _ rfl
  rw [heq] at hle
  exact absurd hle (by norm_num)

/-- External `module` test unfolding `proxyWarrantBindGame_eq` and `proxyWarrantDropGame_eq`. -/
private theorem proxyWarrant_unfolding_checks :
    (proxyWarrantBindGame (fun _ => proxySetup7) (fun _ => PMF.pure honestReplayInst7)
        (warrantDropAttacker (fun _ => proxySetup7) (fun _ => 11)) 0 =
      Game.withSetup (PMF.pure honestReplayInst7) fun inst => do
        let sub ← warrantDropAttacker (fun _ => proxySetup7) (fun _ => 11) 0 inst
        let replayed : ProxySig (ZMod 7) ℕ 7 :=
          ⟨inst.sig.warrant, inst.sig.commitK, sub.sigR', sub.sigS'⟩
        return decide
          (inst.sig.warrant = inst.wIssued ∧ sub.wTarget ≠ inst.wIssued ∧
            verifyAuthorizedProxySig proxySetup7 inst.pkO inst.pkP sub.wTarget sub.mStar
              replayed = true)) ∧
    (proxyWarrantDropGame (fun _ => proxySetup7) (fun _ => PMF.pure honestReplayInst7)
        (warrantDropAttacker (fun _ => proxySetup7) (fun _ => 11)) 0 =
      Game.withSetup (PMF.pure honestReplayInst7) fun inst => do
        let sub ← warrantDropAttacker (fun _ => proxySetup7) (fun _ => 11) 0 inst
        let replayed : ProxySig (ZMod 7) ℕ 7 :=
          ⟨inst.sig.warrant, inst.sig.commitK, sub.sigR', sub.sigS'⟩
        return decide
          (inst.sig.warrant = inst.wIssued ∧ sub.wTarget ≠ inst.wIssued ∧
            verifyProxySig proxySetup7.g proxySetup7.Hw proxySetup7.Hm inst.pkO inst.pkP
              sub.mStar replayed = true)) :=
  ⟨proxyWarrantBindGame_eq _ _ _ _, proxyWarrantDropGame_eq _ _ _ _⟩

private theorem proxyWarrantBind7_replayed_rejected :
    Game.succProbability (proxyWarrantBindGame (fun _ => proxySetup7)
      (fun _ => PMF.pure honestReplayInst7)
      (warrantDropAttacker (fun _ => proxySetup7) (fun _ => 11)) 0) = 0 := by
  have hle := proxyWarrantBind_succWithin (fun _ => proxySetup7)
    (fun _ => PMF.pure honestReplayInst7) (fun (_ : ℕ) (_ : Unit) _ => True) 0 ()
    (warrantDropAttacker (fun _ => proxySetup7) (fun _ => 11)) trivial
  exact le_antisymm hle zero_le

private theorem origSignerRogue7_accepts :
    Game.succProbability (proxyAcceptGame (fun _ => proxySetup7) (fun _ => ZMod 7)
      (fun _ => PMF.pure ⟨6, 5, 3⟩)
      (origSignerRogueAttacker (fun _ => proxySetup7)
        (fun _ => 10) (fun _ => 20) (fun _ => 5) (fun _ => 6)) 0) = 1 := by
  refine succProbability_origSignerRogue_eq_one (fun _ => proxySetup7)
    (fun _ => PMF.pure ⟨6, 5, 3⟩) (fun _ => 10) (fun _ => 20) (fun _ => 5) (fun _ => 6) 0
    fun inst hmem => ?_
  rw [PMF.mem_support_pure_iff] at hmem
  subst hmem
  decide

private theorem proxyLeakSigner7_accepts :
    Game.succProbability (proxyAcceptGame (fun _ => proxySetup7)
      (fun _ => Delegation (ZMod 7) ℕ 7 × ZMod 7)
      (fun _ => PMF.pure ⟨6, 1, (honestDel7, 4)⟩)
      (fun _ inst => pure ⟨inst.aux.1.warrant, 20,
        Protocols.ProxySignature.sign proxySetup7.g proxySetup7.Hm
          (deriveProxySk inst.aux.2 inst.aux.1) inst.aux.1 20 6⟩) 0) = 1 := by
  have hpure : proxyAcceptGame (fun _ => proxySetup7)
      (fun _ => Delegation (ZMod 7) ℕ 7 × ZMod 7)
      (fun _ => PMF.pure ⟨6, 1, (honestDel7, 4)⟩)
      (fun _ inst => pure ⟨inst.aux.1.warrant, 20,
        Protocols.ProxySignature.sign proxySetup7.g proxySetup7.Hm
          (deriveProxySk inst.aux.2 inst.aux.1) inst.aux.1 20 6⟩) 0 = PMF.pure true := by
    simp only [proxyAcceptGame, Game.withSetup, PMF.pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure]
    exact congrArg PMF.pure honest7_consistent.2.2
  simp [hpure, Game.succProbability]

private noncomputable abbrev delegationForkAdv7 : DelegationForkAdversary (fun _ => proxySetup7) :=
  fun _ _ => pure ⟨1, ⟨10, 5 • (2 : ZMod 7), (5 : ZMod 7) + 1 * 3⟩,
    2, ⟨10, 5 • (2 : ZMod 7), (5 : ZMod 7) + 2 * 3⟩⟩

private theorem delegationFork7_extracts_skO :
    Game.succProbability (delegationForkGame (fun _ => proxySetup7) (fun _ => PMF.pure 3)
        delegationForkAdv7 0) = 1 ∧
      Game.succProbability (dlogRecoveryGame (fun _ => proxySetup7) (fun _ => PMF.pure 3)
        (delegationForkToDlog (fun _ => proxySetup7) delegationForkAdv7) 0) = 1 := by
  have h1 : verifyDelegationWith proxySetup7.g ((3 : ZMod 7) • proxySetup7.g) 1
      ⟨10, 5 • (2 : ZMod 7), (5 : ZMod 7) + 1 * 3⟩ = true := by
    change (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod 7)) (2 : ZMod 7)).Accepts
      ((3 : ZMod 7) • 2) (5 • 2) 1 ((5 : ZMod 7) + 1 * 3)
    rw [SigmaProtocol.schnorr_accepts_iff]
    decide
  have h2 : verifyDelegationWith proxySetup7.g ((3 : ZMod 7) • proxySetup7.g) 2
      ⟨10, 5 • (2 : ZMod 7), (5 : ZMod 7) + 2 * 3⟩ = true := by
    change (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod 7)) (2 : ZMod 7)).Accepts
      ((3 : ZMod 7) • 2) (5 • 2) 2 ((5 : ZMod 7) + 2 * 3)
    rw [SigmaProtocol.schnorr_accepts_iff]
    decide
  have hfork : delegationForkGame (fun _ => proxySetup7) (fun _ => PMF.pure 3)
      delegationForkAdv7 0 = PMF.pure true := by
    rw [delegationForkGame_eq]
    simp only [Game.withSetup, delegationForkAdv7, PMF.pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure]
    exact congrArg PMF.pure (decide_eq_true ⟨by decide, by decide, trivial, h1, h2⟩)
  have hdlog : dlogRecoveryGame (fun _ => proxySetup7) (fun _ => PMF.pure 3)
      (delegationForkToDlog (fun _ => proxySetup7) delegationForkAdv7) 0 = PMF.pure true := by
    have hex : extractOriginalSk (q := 7) (G := ZMod 7) (W := ℕ) 1 2
        ⟨10, 5 • (2 : ZMod 7), (5 : ZMod 7) + 1 * 3⟩
        ⟨10, 5 • (2 : ZMod 7), (5 : ZMod 7) + 2 * 3⟩ = 3 :=
      extractOriginalSk_of_delegation_fork (by decide : (2 : ZMod 7) ≠ 0) rfl
        (by decide : (1 : ZMod 7) ≠ 2) rfl h1 h2
    simp only [dlogRecoveryGame, Game.withSetup, delegationForkToDlog, delegationForkAdv7,
      PMF.pure_bind, ProbComp.eval_bind, ProbComp.eval_pure]
    exact congrArg PMF.pure (decide_eq_true ⟨by decide, hex⟩)
  exact ⟨by simp [hfork, Game.succProbability], by simp [hdlog, Game.succProbability]⟩

private theorem delegationFork7_zeroGen_loses :
    Game.succProbability (delegationForkGame (fun _ => proxySetupZero7) (fun _ => PMF.pure 3)
      (fun _ _ => pure ⟨1, ⟨10, 0, 5⟩, 2, ⟨10, 0, 5⟩⟩) 0) = 0 := by
  rw [delegationForkGame_eq]
  simp [Game.withSetup, Game.succProbability, proxySetupZero7]

private theorem delegationFork7_conditional_transfer_zero :
    Game.SuccWithin (delegationForkGame (fun _ => proxySetup7) (fun _ => PMF.pure 3))
      (fun (_ : ℕ) (_ : Unit) A =>
        ∀ n pk, ∀ sk' ∈
          (ProbComp.eval (delegationForkToDlog (fun _ => proxySetup7) A n pk)).support,
          sk' ≠ 3)
      (fun _ _ => 0) := by
  have hDlog : Game.SuccWithin (dlogRecoveryGame (fun _ => proxySetup7) (fun _ => PMF.pure 3))
      (fun (_ : ℕ) (_ : Unit) B =>
        ∀ n pk, ∀ sk' ∈ (ProbComp.eval (B n pk)).support, sk' ≠ 3)
      (fun _ _ => 0) := by
    intro n _ B hB
    have hpure : dlogRecoveryGame (fun _ => proxySetup7) (fun _ => PMF.pure 3) B n =
        PMF.pure false := by
      simp only [dlogRecoveryGame, Game.withSetup, PMF.pure_bind, ProbComp.eval_bind,
        ProbComp.eval_pure]
      refine PMF.bind_eq_pure_of_forall_mem_support fun sk' hsk' => ?_
      simp [decide_eq_false (hB n (3 • 2) sk' hsk')]
    simp [hpure, Game.succProbability]
  exact succWithin_suppliedDelegationFork_of_dlog (fun _ => proxySetup7) (fun _ => PMF.pure 3)
    hDlog (fun _ r => r) fun _ _ _ hA => hA

private noncomputable abbrev proxySigForkAdv7 : ProxySigForkAdversary (fun _ => proxySetup7) :=
  let skProxy := deriveProxySk 4 honestDel7
  fun _ _ _ _ =>
    pure ⟨1, ⟨honestDel7.warrant, honestDel7.commitK, 6 • (2 : ZMod 7), 6 + 1 * skProxy⟩,
      2, ⟨honestDel7.warrant, honestDel7.commitK, 6 • (2 : ZMod 7), 6 + 2 * skProxy⟩⟩

private theorem proxySigFork7_extracts_skP :
    let delGen : ∀ _ : ℕ, ZMod 7 → ProbComp (SuppliedDelegation proxySetup7) :=
      fun _ _ => pure ⟨6, honestDel7⟩
    Game.succProbability (proxySigForkGame (fun _ => proxySetup7) delGen (fun _ => PMF.pure 4)
        proxySigForkAdv7 0) = 1 ∧
      Game.succProbability (dlogRecoveryGame (fun _ => proxySetup7) (fun _ => PMF.pure 4)
        (sigForkToDlog (fun _ => proxySetup7) delGen proxySigForkAdv7) 0) = 1 := by
  dsimp only
  have hdel : verifyDelegation proxySetup7.g proxySetup7.Hw 6 ((4 : ZMod 7) • proxySetup7.g)
      honestDel7 = true :=
    verifyDelegation_delegate proxySetup7.g proxySetup7.Hw (by decide : (6 : ZMod 7) = 3 • 2)
      10 (4 • proxySetup7.g) 5
  have hkey := deriveProxySk_smul_eq_proxyPubKey
    (rfl : (4 : ZMod 7) • proxySetup7.g = (4 : ZMod 7) • proxySetup7.g) hdel
  have hs (e : ZMod 7) :
      verifyProxySigWith proxySetup7.g proxySetup7.Hw 6 ((4 : ZMod 7) • proxySetup7.g) e
        ⟨honestDel7.warrant, honestDel7.commitK, 6 • (2 : ZMod 7),
          6 + e * deriveProxySk 4 honestDel7⟩ = true := by
    change (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod 7)) (2 : ZMod 7)).Accepts
      (proxyPubKey proxySetup7.Hw 6 ((4 : ZMod 7) • 2) honestDel7.warrant honestDel7.commitK)
      (6 • 2) e (6 + e * deriveProxySk 4 honestDel7)
    rw [SigmaProtocol.schnorr_accepts_iff]
    simp only [Function.Embedding.refl_apply, add_smul, mul_smul]
    exact congrArg (6 • (2 : ZMod 7) + e • ·) hkey
  have h1 := hs 1
  have h2 := hs 2
  have hfork : proxySigForkGame (fun _ => proxySetup7) (fun _ _ => pure ⟨6, honestDel7⟩)
      (fun _ => PMF.pure 4) proxySigForkAdv7 0 = PMF.pure true := by
    rw [proxySigForkGame_eq]
    simp only [Game.withSetup, proxySigForkAdv7, PMF.pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure]
    exact congrArg PMF.pure (decide_eq_true ⟨by decide, hdel, by decide, trivial, trivial,
      trivial, trivial, trivial, h1, h2⟩)
  have hdlog : dlogRecoveryGame (fun _ => proxySetup7) (fun _ => PMF.pure 4)
      (sigForkToDlog (fun _ => proxySetup7) (fun _ _ => pure ⟨6, honestDel7⟩) proxySigForkAdv7) 0 =
      PMF.pure true := by
    have hex := (extractProxySk_of_sig_fork (g := proxySetup7.g) (Hw := proxySetup7.Hw)
      (pkO := 6) (pkP := (4 : ZMod 7) • proxySetup7.g) (skP := 4)
      (sig₁ := ⟨honestDel7.warrant, honestDel7.commitK, 6 • (2 : ZMod 7),
        6 + 1 * deriveProxySk 4 honestDel7⟩)
      (sig₂ := ⟨honestDel7.warrant, honestDel7.commitK, 6 • (2 : ZMod 7),
        6 + 2 * deriveProxySk 4 honestDel7⟩)
      (by decide : (2 : ZMod 7) ≠ 0) rfl hdel (by decide : (1 : ZMod 7) ≠ 2)
      rfl rfl rfl rfl rfl h1 h2).2
    simp only [dlogRecoveryGame, Game.withSetup, sigForkToDlog, proxySigForkAdv7, PMF.pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure]
    exact congrArg PMF.pure (decide_eq_true ⟨by decide, hex⟩)
  exact ⟨by simp [hfork, Game.succProbability], by simp [hdlog, Game.succProbability]⟩

end CslibFrontierTests.Crypto.ConcreteProxySignature
