/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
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
* paired cross-proxy distinct-key reuse: fixed-hash collision break (`proxyHijackCollisionGame`),
  explicit same-key zero success probability (`sub.skE • g = p.pkP`), and hash-separated rejection
  (`proxyHijackGame`),
* paired retained-warrant replay: dropped-check break (`proxyWarrantDropGame`) and
  retained-warrant rejection (`proxyWarrantBindGame`) on the exact same `WarrantReplayInstance` and
  attacker,
* `proxyAcceptGame` acceptance witnesses for `origSignerRogueAttacker` (without `skP`) and leaked
  `(del, skP)` signing,
* concrete supplied-fork boundaries on `delegationForkGame` (`g ≠ 0` extraction `= 1`, `g = 0`
  rejection `= 0`, and unconditional `succWithin_suppliedDelegationFork_of_dlog` transfer) and
  `proxySigForkGame` (`= 1` extraction of `skP`).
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
    ¬ Game.SuccWithin (proxyHijackCollisionGame (fun _ => proxySetupColliding7)
        (fun _ => PMF.pure ⟨3, 1, 10, 5⟩))
      (fun (_ : ℕ) (_ : Unit) A => A = hijackCollisionAttacker
        (fun _ => proxySetupColliding7) (fun _ => 2) (fun _ => 7) (fun _ => 4))
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine not_proxyHijackCollision_succWithin_of_admits (fun _ => proxySetupColliding7)
    (fun _ => PMF.pure ⟨3, 1, 10, 5⟩) (fun _ => 2) (fun _ => 7) (fun _ => 4)
    (Within := fun (_ : ℕ) (_ : Unit) A => A = hijackCollisionAttacker
      (fun _ => proxySetupColliding7) (fun _ => 2) (fun _ => 7) (fun _ => 4))
    (n := 0) (r := ()) ?_ rfl (by norm_num)
  intro p hmem
  rw [PMF.mem_support_pure_iff] at hmem
  subst hmem
  exact ⟨by decide, by decide, rfl⟩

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
    ¬ Game.SuccWithin (proxyWarrantDropGame (fun _ => proxySetup7)
        (fun _ => PMF.pure honestReplayInst7))
      (fun (_ : ℕ) (_ : Unit) A => A = warrantDropAttacker (fun _ => proxySetup7) (fun _ => 11))
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine not_proxyWarrantDrop_succWithin_of_admits (fun _ => proxySetup7)
    (fun _ => PMF.pure honestReplayInst7) (fun _ => 11)
    (Within := fun (_ : ℕ) (_ : Unit) A =>
      A = warrantDropAttacker (fun _ => proxySetup7) (fun _ => 11))
    (n := 0) (r := ()) ?_ rfl (by norm_num)
  intro inst hmem
  rw [PMF.mem_support_pure_iff] at hmem
  subst hmem
  refine ⟨rfl, by norm_num, ?_⟩
  have hdel : verifyDelegation proxySetup7.g proxySetup7.Hw 6 (4 • proxySetup7.g) honestDel7 =
      true :=
    verifyDelegation_delegate proxySetup7.g proxySetup7.Hw (by decide : (6 : ZMod 7) = 3 • 2)
      10 (4 • proxySetup7.g) 5
  have hsig := verifyProxySig_sign proxySetup7.g proxySetup7.Hw proxySetup7.Hm (skP := (4 : ZMod 7))
    (rfl : 4 • proxySetup7.g = (4 : ZMod 7) • proxySetup7.g) hdel 20 6
  dsimp only [honestReplayInst7]
  rw [← show (4 : ZMod 7) • (2 : ZMod 7) = 1 from by decide]
  exact hsig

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
  have hfork : Game.succProbability (delegationForkGame (fun _ => proxySetup7)
      (fun _ => PMF.pure 3) delegationForkAdv7 0) = 1 := by
    refine succProbability_delegationForkGame_eq_one_of_support (fun _ => proxySetup7)
      (fun _ => PMF.pure 3) delegationForkAdv7 0 (by decide) fun skO hskO tr htr => ?_
    rw [PMF.mem_support_pure_iff] at hskO
    simp only [delegationForkAdv7, ProbComp.eval_pure, PMF.mem_support_pure_iff] at htr
    subst hskO htr
    exact ⟨by decide, rfl, h1, h2⟩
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
  exact ⟨hfork, by simp [hdlog, Game.succProbability]⟩

private theorem delegationFork7_zeroGen_loses :
    Game.succProbability (delegationForkGame (fun _ => proxySetupZero7) (fun _ => PMF.pure 3)
      (fun _ _ => pure ⟨1, ⟨10, 0, 5⟩, 2, ⟨10, 0, 5⟩⟩) 0) = 0 :=
  succProbability_delegationForkGame_eq_zero_of_g_eq_zero (fun _ => proxySetupZero7)
    (fun _ => PMF.pure 3) _ 0 rfl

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
    have hzero := succProbability_dlogRecoveryGame_eq_zero_of_forall (fun _ => proxySetup7)
      (fun _ => PMF.pure 3) B n fun sk hsk sk' hsk' ⟨_, heq⟩ => by
        rw [PMF.mem_support_pure_iff] at hsk
        subst hsk
        exact hB n (3 • _) sk' hsk' heq
    exact le_of_eq hzero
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
  have hfork : Game.succProbability (proxySigForkGame (fun _ => proxySetup7)
      (fun _ _ => pure ⟨6, honestDel7⟩) (fun _ => PMF.pure 4) proxySigForkAdv7 0) = 1 := by
    refine succProbability_proxySigForkGame_eq_one_of_support (fun _ => proxySetup7)
      (fun _ _ => pure ⟨6, honestDel7⟩) (fun _ => PMF.pure 4) proxySigForkAdv7 0 (by decide)
      fun skP hskP sup hsup tr htr => ?_
    rw [PMF.mem_support_pure_iff] at hskP
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsup
    simp only [proxySigForkAdv7, ProbComp.eval_pure, PMF.mem_support_pure_iff] at htr
    subst hskP hsup htr
    exact ⟨hdel, by decide, rfl, rfl, rfl, rfl, rfl, h1, h2⟩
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
  exact ⟨hfork, by simp [hdlog, Game.succProbability]⟩

end CslibFrontierTests.Crypto.ConcreteProxySignature
