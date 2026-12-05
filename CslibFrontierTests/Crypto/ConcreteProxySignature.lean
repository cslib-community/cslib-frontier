/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.ProxySignature.Concrete
import CslibFrontier.Probability.PMF.Support
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for concrete ProxySignature games and boundaries

Direct checked witnesses over `ZMod 7` exercising:
* `0`-error honest consistency (`proxyConsistency_succWithin`),
* paired cross-proxy distinct-key reuse: unbound-hash break (`proxyHijackUnboundGame`), explicit
  same-key loss (`skE • g = pkP`), and bound-hash rejection (`proxyHijackGame`),
* paired retained-warrant replay: dropped-check break (`proxyWarrantDropGame`) and retained-warrant
  rejection (`proxyWarrantBindGame`) on the exact same `WarrantReplayInstance` and attacker,
* `proxyAcceptGame` acceptance witnesses for `origSignerRogueAttacker` and `proxyLeakSigner`,
* concrete supplied-fork boundaries on `delegationForkGame` (`g ≠ 0` extraction `= 1`, `g = 0`
  rejection `= 0`, and unconditional `succWithin_suppliedDelegationFork_of_dlog` transfer) and
  `proxySigForkGame` (`= 1` extraction of `skP`).
-/

public section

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

private abbrev proxySetupUnbound7 : Protocols.ProxySignature.Setup 7 where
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

/-- Parametric boundary check: submitting the original proxy's own key always loses
`proxyHijackUnboundGame` with probability `0`. -/
theorem proxyHijackUnbound_sameKey_zero {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Protocols.ProxySignature.Setup (q n))
    (paramDist : ∀ n, PMF (DelegationParams (S n)))
    (skPChoice : ∀ n, ZMod (q n)) (mChoice : ∀ n, (S n).M) (rChoice : ∀ n, ZMod (q n)) (n : ℕ)
    (hsame : ∀ p ∈ (paramDist n).support, skPChoice n • (S n).g = p.pkP) :
    Game.succProbability (proxyHijackUnboundGame S paramDist
      (delegationNoBindHijackAttacker S skPChoice mChoice rChoice) n) = 0 := by
  refine succProbability_proxyHijackUnbound_sameKey_eq_zero S paramDist _ n
    fun p hmem out hout => ?_
  simp only [delegationNoBindHijackAttacker, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
  subst hout
  exact hsame p hmem

/-- Parametric boundary check: any setup with `(S n).g = 0` yields probability `0` in
`delegationForkGame`. -/
theorem delegationFork_zeroGen_zero {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Protocols.ProxySignature.Setup (q n)) (keyDist : ∀ n, PMF (ZMod (q n)))
    (A : DelegationForkAdversary S) (n : ℕ) (hg : (S n).g = 0) :
    Game.succProbability (delegationForkGame S keyDist A n) = 0 := by
  have hpure : delegationForkGame S keyDist A n = PMF.pure false := by
    refine PMF.bind_eq_pure_of_forall_mem_support fun skO _ => ?_
    rw [ProbComp.eval_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun tr _ => ?_
    simp [ProbComp.eval_pure, hg]
  simp [hpure, Game.succProbability]

private theorem proxyConsistency7_honest_zero :
    Game.succProbability (proxyConsistencyGame (fun _ => proxySetup7) (fun _ => PMF.pure (3, 4))
      (fun _ _ _ => pure (10, 5, 20, 6)) 0) = 0 := by
  have hle := proxyConsistency_succWithin (fun _ => proxySetup7) (fun _ => PMF.pure (3, 4))
    (fun (_ : ℕ) (_ : Unit) _ => True) 0 () (fun _ _ _ => pure (10, 5, 20, 6)) trivial
  exact le_antisymm hle zero_le

private theorem proxyHijackUnbound7_breaks :
    ¬ Game.SuccWithin (proxyHijackUnboundGame (fun _ => proxySetupUnbound7)
        (fun _ => PMF.pure ⟨3, 1, 10, 5⟩))
      (fun (_ : ℕ) (_ : Unit) A => A = delegationNoBindHijackAttacker
        (fun _ => proxySetupUnbound7) (fun _ => 2) (fun _ => 7) (fun _ => 4))
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine not_proxyHijackUnbound_succWithin_of_admits (fun _ => proxySetupUnbound7)
    (fun _ => PMF.pure ⟨3, 1, 10, 5⟩) (fun _ => 2) (fun _ => 7) (fun _ => 4) ?_
    (Within := fun (_ : ℕ) (_ : Unit) A => A = delegationNoBindHijackAttacker
      (fun _ => proxySetupUnbound7) (fun _ => 2) (fun _ => 7) (fun _ => 4))
    (n := 0) (r := ()) rfl (by norm_num)
  intro _ p hmem
  rw [PMF.mem_support_pure_iff] at hmem
  subst hmem
  refine ⟨by decide, by decide, rfl⟩

private theorem proxyHijackUnbound7_sameKey_loses :
    Game.succProbability (proxyHijackUnboundGame (fun _ => proxySetupUnbound7)
      (fun _ => PMF.pure ⟨3, 1, 10, 5⟩)
      (delegationNoBindHijackAttacker (fun _ => proxySetupUnbound7)
        (fun _ => 4) (fun _ => 7) (fun _ => 4)) 0) = 0 := by
  refine proxyHijackUnbound_sameKey_zero (fun _ => proxySetupUnbound7)
    (fun _ => PMF.pure ⟨3, 1, 10, 5⟩) (fun _ => 4) (fun _ => 7) (fun _ => 4) 0 fun p hmem => ?_
  rw [PMF.mem_support_pure_iff] at hmem
  subst hmem
  decide

private theorem proxyHijack7_distinctKey_rejected :
    Game.succProbability (proxyHijackGame (fun _ => proxySetup7)
      (fun _ => PMF.pure ⟨3, 1, 10, 5⟩)
      (delegationNoBindHijackAttacker (fun _ => proxySetup7)
        (fun _ => 2) (fun _ => 7) (fun _ => 4)) 0) = 0 := by
  have hle := proxyHijack_succWithin (fun _ => proxySetup7) (fun _ => PMF.pure ⟨3, 1, 10, 5⟩)
    (fun (_ : ℕ) (_ : Unit) _ => True) 0 ()
    (delegationNoBindHijackAttacker (fun _ => proxySetup7) (fun _ => 2) (fun _ => 7) (fun _ => 4))
    trivial
  exact le_antisymm hle zero_le

private theorem proxyWarrantDrop7_breaks :
    ¬ Game.SuccWithin (proxyWarrantDropGame (fun _ => proxySetup7)
        (fun _ => PMF.pure honestReplayInst7))
      (fun (_ : ℕ) (_ : Unit) A => A = warrantDropAttacker (fun _ => proxySetup7) (fun _ => 11))
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine not_proxyWarrantDrop_succWithin_of_admits (fun _ => proxySetup7)
    (fun _ => PMF.pure honestReplayInst7) (fun _ => 11) ?_
    (Within := fun (_ : ℕ) (_ : Unit) A =>
      A = warrantDropAttacker (fun _ => proxySetup7) (fun _ => 11))
    (n := 0) (r := ()) rfl (by norm_num)
  intro _ inst hmem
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

private theorem origSignerRogue7_breaks :
    ¬ Game.SuccWithin (proxyAcceptGame (fun _ => proxySetup7)
        (fun _ => ZMod 7) (fun _ => PMF.pure (6, 5, 3)))
      (fun (_ : ℕ) (_ : Unit) A => A = origSignerRogueAttacker (fun _ => proxySetup7)
        (fun _ => 10) (fun _ => 20) (fun _ => 5) (fun _ => 6))
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine not_proxyAccept_origLeak_succWithin_of_admits (fun _ => proxySetup7)
    (fun _ => PMF.pure (6, 5, 3)) ?_ (fun _ => 10) (fun _ => 20) (fun _ => 5) (fun _ => 6)
    (Within := fun (_ : ℕ) (_ : Unit) A => A = origSignerRogueAttacker (fun _ => proxySetup7)
      (fun _ => 10) (fun _ => 20) (fun _ => 5) (fun _ => 6))
    (n := 0) (r := ()) rfl (by norm_num)
  intro _ inst hmem
  rw [PMF.mem_support_pure_iff] at hmem
  subst hmem
  dsimp only
  decide

private theorem proxyLeakSigner7_accepts :
    Game.succProbability (proxyAcceptGame (fun _ => proxySetup7)
      (fun _ => Delegation (ZMod 7) ℕ 7 × ZMod 7)
      (fun _ => PMF.pure (6, 1, honestDel7, 4))
      (proxyLeakSigner (fun _ => proxySetup7) (fun _ => 20) (fun _ => 6)) 0) = 1 := by
  refine succProbability_proxyLeakSigner_eq_one (fun _ => proxySetup7)
    (fun _ => PMF.pure (6, 1, honestDel7, 4)) ?_ (fun _ => 20) (fun _ => 6) 0
  intro _ inst hmem
  rw [PMF.mem_support_pure_iff] at hmem
  subst hmem
  refine ⟨by decide, ?_⟩
  have hdel := verifyDelegation_delegate proxySetup7.g proxySetup7.Hw
    (by decide : (6 : ZMod 7) = (3 : ZMod 7) • proxySetup7.g) 10 (4 • proxySetup7.g) 5
  rw [← show (4 : ZMod 7) • (2 : ZMod 7) = 1 from by decide]
  exact hdel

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
    simp only [delegationForkGame, delegationForkAdv7, PMF.pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure]
    exact congrArg PMF.pure (decide_eq_true ⟨by decide, by decide, trivial, h1, h2⟩)
  have hdlog : dlogRecoveryGame (fun _ => proxySetup7) (fun _ => PMF.pure 3)
      (delegationForkToDlog (fun _ => proxySetup7) delegationForkAdv7) 0 = PMF.pure true := by
    have hex : extractOriginalSk (q := 7) (G := ZMod 7) (W := ℕ) 1 2
        ⟨10, 5 • (2 : ZMod 7), (5 : ZMod 7) + 1 * 3⟩
        ⟨10, 5 • (2 : ZMod 7), (5 : ZMod 7) + 2 * 3⟩ = 3 :=
      extractOriginalSk_of_delegation_fork (by decide : (2 : ZMod 7) ≠ 0) rfl
        (by decide : (1 : ZMod 7) ≠ 2) rfl h1 h2
    simp only [dlogRecoveryGame, delegationForkToDlog, delegationForkAdv7, PMF.pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure]
    exact congrArg PMF.pure (decide_eq_true ⟨by decide, hex⟩)
  exact ⟨by simp [hfork, Game.succProbability], by simp [hdlog, Game.succProbability]⟩

private theorem delegationFork7_zeroGen_loses :
    Game.succProbability (delegationForkGame (fun _ => proxySetupZero7) (fun _ => PMF.pure 3)
      (fun _ _ => pure ⟨1, ⟨10, 0, 5⟩, 2, ⟨10, 0, 5⟩⟩) 0) = 0 :=
  delegationFork_zeroGen_zero (fun _ => proxySetupZero7) (fun _ => PMF.pure 3) _ 0 rfl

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
      rw [dlogRecoveryGame, PMF.pure_bind, ProbComp.eval_bind]
      refine PMF.bind_eq_pure_of_forall_mem_support fun sk' hsk' => ?_
      simp [ProbComp.eval_pure, hB n _ sk' hsk']
    simp [hpure, Game.succProbability]
  exact succWithin_suppliedDelegationFork_of_dlog (fun _ => proxySetup7) (fun _ => PMF.pure 3)
    hDlog (fun _ r => r) fun _ _ _ hA => hA

private noncomputable abbrev proxySigForkAdv7 : ProxySigForkAdversary (fun _ => proxySetup7) :=
  let skProxy := deriveProxySk 4 honestDel7
  fun _ _ _ _ =>
    pure ⟨1, ⟨honestDel7.warrant, honestDel7.commitK, 6 • (2 : ZMod 7), 6 + 1 * skProxy⟩,
      2, ⟨honestDel7.warrant, honestDel7.commitK, 6 • (2 : ZMod 7), 6 + 2 * skProxy⟩⟩

private theorem proxySigFork7_extracts_skP :
    let delGen : ∀ _ : ℕ, ZMod 7 → ProbComp (ZMod 7 × Delegation (ZMod 7) ℕ 7) :=
      fun _ _ => pure (6, honestDel7)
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
  have hfork : proxySigForkGame (fun _ => proxySetup7) (fun _ _ => pure (6, honestDel7))
      (fun _ => PMF.pure 4) proxySigForkAdv7 0 = PMF.pure true := by
    simp only [proxySigForkGame, proxySigForkAdv7, PMF.pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure]
    exact congrArg PMF.pure
      (decide_eq_true ⟨by decide, hdel, by decide, trivial, trivial, trivial, trivial, trivial,
        h1, h2⟩)
  have hdlog : dlogRecoveryGame (fun _ => proxySetup7) (fun _ => PMF.pure 4)
      (sigForkToDlog (fun _ => proxySetup7) (fun _ _ => pure (6, honestDel7)) proxySigForkAdv7) 0 =
      PMF.pure true := by
    have hex := (extractProxySk_of_sig_fork (g := proxySetup7.g) (Hw := proxySetup7.Hw)
      (pkO := 6) (pkP := (4 : ZMod 7) • proxySetup7.g) (skP := 4)
      (sig₁ := ⟨honestDel7.warrant, honestDel7.commitK, 6 • (2 : ZMod 7),
        6 + 1 * deriveProxySk 4 honestDel7⟩)
      (sig₂ := ⟨honestDel7.warrant, honestDel7.commitK, 6 • (2 : ZMod 7),
        6 + 2 * deriveProxySk 4 honestDel7⟩)
      (by decide : (2 : ZMod 7) ≠ 0) rfl hdel (by decide : (1 : ZMod 7) ≠ 2)
      rfl rfl rfl rfl rfl h1 h2).2
    simp only [dlogRecoveryGame, sigForkToDlog, proxySigForkAdv7, PMF.pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure]
    exact congrArg PMF.pure (decide_eq_true ⟨by decide, hex⟩)
  exact ⟨by simp [hfork, Game.succProbability], by simp [hdlog, Game.succProbability]⟩

end CslibFrontierTests.Crypto.ConcreteProxySignature
