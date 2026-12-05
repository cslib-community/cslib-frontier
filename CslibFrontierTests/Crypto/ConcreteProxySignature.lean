/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.ProxySignature.Concrete
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for concrete ProxySignature games

Non-trivial finite instantiations (`ZMod 7`) verifying `0`-error consistency
(`proxyConsistency_succWithin`), hijack resistance (`proxyHijack_succWithin`), warrant binding
(`proxyWarrantBind_succWithin`), two-fork `dlogRecoveryGame` transfers
(`succWithin_delegationFork_of_dlog`), and exact `= 1` rogue original signer, dropped-warrant,
and unbound-hash attacks.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteProxySignature

open Cslib.Crypto
open Cslib.Crypto.Protocols.ProxySignature
open Cslib.Probability
open scoped NNReal

private theorem prime7 : Nat.Prime 7 := by norm_num

local instance : Fact (Nat.Prime 7) := ⟨prime7⟩

/-- Sample warrant hash over `ZMod 7`. -/
@[expose] def proxyHw7 (w : ℕ) (pkP kPt : ZMod 7) : ZMod 7 :=
  (w : ZMod 7) + 3 * pkP + 2 * kPt + 1

/-- Sample message hash over `ZMod 7`. -/
@[expose] def proxyHm7 (w : ℕ) (commitK : ZMod 7) (m : ℕ) (rPt : ZMod 7) : ZMod 7 :=
  (w : ZMod 7) + commitK + (m : ZMod 7) + 3 * rPt + 2

/-- Sample `ZMod 7` proxy signature setup. -/
abbrev proxySetup7 : Protocols.ProxySignature.Setup 7 where
  G := ZMod 7
  W := ℕ
  M := ℕ
  g := 2
  Hw := proxyHw7
  Hm := proxyHm7

theorem proxyConsistency7_zero
    {Resource : Type} (Within : ℕ → Resource → ConsistencyAdversary (fun _ => proxySetup7) → Prop) :
    Game.SuccWithin (proxyConsistencyGame (fun _ => proxySetup7)
      (fun _ => PMF.pure (3, 4))) Within (fun _ _ => 0) :=
  proxyConsistency_succWithin _ _ Within

theorem proxyHijack7_zero
    {Resource : Type} (Within : ℕ → Resource → HijackAdversary (fun _ => proxySetup7) → Prop) :
    Game.SuccWithin (proxyHijackGame (fun _ => proxySetup7)
      (fun _ => PMF.pure (3, (1, 10, 5)))) Within (fun _ _ => 0) :=
  proxyHijack_succWithin _ _ Within

theorem proxyWarrantBind7_zero
    {Resource : Type} (Within : ℕ → Resource →
      WarrantReuseAdversary (fun _ => proxySetup7) → Prop) :
    Game.SuccWithin (proxyWarrantBindGame (fun _ => proxySetup7)
      (fun _ => PMF.pure (6, 1, 10, ⟨10, 3, 2, 5⟩))) Within (fun _ _ => 0) :=
  proxyWarrantBind_succWithin _ _ Within

theorem origSignerRogue7_breaks :
    ¬ Game.SuccWithin (proxyAuthorizedForgeGame (fun _ => proxySetup7)
        (fun _ => ZMod 7) (fun _ => PMF.pure (6, 5, 3)))
      (fun (_ : ℕ) (_ : Unit) A => A = origSignerRogueAttacker (fun _ => proxySetup7)
        (fun _ => 10) (fun _ => 20) (fun _ => 5) (fun _ => 6))
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine not_proxyAuthorizedForge_origLeak_succWithin_of_admits (fun _ => proxySetup7)
    (fun _ => PMF.pure (6, 5, 3)) ?_ (fun _ => 10) (fun _ => 20) (fun _ => 5) (fun _ => 6)
    (Within := fun (_ : ℕ) (_ : Unit) A => A = origSignerRogueAttacker (fun _ => proxySetup7)
      (fun _ => 10) (fun _ => 20) (fun _ => 5) (fun _ => 6))
    (n := 0) (r := ()) rfl (by norm_num)
  intro _ inst hmem
  rw [PMF.mem_support_pure_iff] at hmem
  subst hmem
  dsimp only
  decide

/-- Unbound-hash `ZMod 7` proxy signature setup omitting `pkP` from `Hw`. -/
abbrev proxySetupUnbound7 : Protocols.ProxySignature.Setup 7 where
  G := ZMod 7
  W := ℕ
  M := ℕ
  g := 2
  Hw := fun w _ kPt => (w : ZMod 7) + 2 * kPt + 1
  Hm := proxyHm7

theorem proxyHijackUnbound7_breaks :
    ¬ Game.SuccWithin (proxyHijackUnboundGame (fun _ => proxySetupUnbound7)
        (fun _ => PMF.pure (3, (1, 10, 5))))
      (fun (_ : ℕ) (_ : Unit) A => A = delegationNoBindHijackAttacker
        (fun _ => proxySetupUnbound7) (fun _ => 2) (fun _ => 7) (fun _ => 4))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_proxyHijackUnbound_succWithin_of_admits (fun _ => proxySetupUnbound7)
    (fun _ => PMF.pure (3, (1, 10, 5))) (fun _ => 2) (fun _ => 7) (fun _ => 4)
    (fun _ _ _ => rfl)
    (Within := fun (_ : ℕ) (_ : Unit) A => A = delegationNoBindHijackAttacker
      (fun _ => proxySetupUnbound7) (fun _ => 2) (fun _ => 7) (fun _ => 4))
    (n := 0) (r := ()) rfl (by norm_num)

theorem proxyWarrantDrop7_breaks :
    let del := delegate proxySetup7.g proxySetup7.Hw 3 10 (4 • proxySetup7.g) 5
    let sig := Protocols.ProxySignature.sign proxySetup7.g proxySetup7.Hm (deriveProxySk 4 del)
      del 20 6
    ¬ Game.SuccWithin (proxyWarrantDropGame (fun _ => proxySetup7)
        (fun _ => PMF.pure (6, 1, 10, 11, 20, sig)))
      (fun (_ : ℕ) (_ : Unit) A => A = warrantDropAttacker (fun _ => proxySetup7)
        (fun _ => 11) (fun _ => 20))
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  dsimp only
  refine not_proxyWarrantDrop_succWithin_of_admits (fun _ => proxySetup7)
    (fun _ => PMF.pure (6, 1, 10, 11, 20,
      Protocols.ProxySignature.sign proxySetup7.g proxySetup7.Hm
        (deriveProxySk 4 (delegate proxySetup7.g proxySetup7.Hw 3 10 (4 • proxySetup7.g) 5))
        (delegate proxySetup7.g proxySetup7.Hw 3 10 (4 • proxySetup7.g) 5) 20 6))
    (fun _ => 11) (fun _ => 20) ?_
    (Within := fun (_ : ℕ) (_ : Unit) A => A = warrantDropAttacker (fun _ => proxySetup7)
      (fun _ => 11) (fun _ => 20))
    (n := 0) (r := ()) rfl (by norm_num)
  intro _ inst hmem
  rw [PMF.mem_support_pure_iff] at hmem
  subst hmem
  refine ⟨rfl, by norm_num, ?_⟩
  have hdel : verifyDelegation proxySetup7.g proxySetup7.Hw 6 (4 • proxySetup7.g)
      (delegate proxySetup7.g proxySetup7.Hw 3 10 (4 • proxySetup7.g) 5) = true :=
    verifyDelegation_delegate proxySetup7.g proxySetup7.Hw (by decide : (6 : ZMod 7) = 3 • 2)
      10 (4 • proxySetup7.g) 5
  have hsig := verifyProxySig_sign proxySetup7.g proxySetup7.Hw proxySetup7.Hm (skP := (4 : ZMod 7))
    (rfl : 4 • proxySetup7.g = (4 : ZMod 7) • proxySetup7.g) hdel 20 6
  rw [← show (4 : ZMod 7) • (2 : ZMod 7) = 1 from by decide]
  exact hsig

theorem proxyDelegationFork7_transfer
    {WithinFork : ℕ → ℕ → DelegationForkAdversary (fun _ => proxySetup7) → Prop}
    {WithinDlog : ℕ → ℕ → DlogRecoveryAdversary (fun _ => proxySetup7) → Prop}
    {ε : ℕ → ℕ → ℝ≥0}
    (hDlog : Game.SuccWithin (dlogRecoveryGame (fun _ => proxySetup7) (fun _ => PMF.pure 3))
      WithinDlog ε)
    (mapRes : ℕ → ℕ → ℕ)
    (hwithin : ∀ n r A, WithinFork n r A →
      WithinDlog n (mapRes n r) (delegationForkToDlog (fun _ => proxySetup7) A)) :
    Game.SuccWithin (delegationForkGame (fun _ => proxySetup7) (fun _ => PMF.pure 3))
      WithinFork (fun n r => ε n (mapRes n r)) :=
  succWithin_delegationFork_of_dlog (fun _ => proxySetup7) (fun _ => PMF.pure 3) hDlog mapRes
    hwithin

end CslibFrontierTests.Crypto.ConcreteProxySignature
