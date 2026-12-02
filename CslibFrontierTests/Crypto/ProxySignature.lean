/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.ProxySignature
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for warrant-based Schnorr proxy signatures

Exercises `Cslib.Crypto.Protocols.ProxySignature` over `ZMod 7` and `ZMod 11`: delegation and
proxy-signature completeness, `DecidableEq` on `Delegation` and `ProxySig`, two-fork extraction
of `skO` from a delegation fork and `(skProxy, skP)` from a proxy-signature fork, exact `PMF`
special HVZK simulation (`simDelegation_eq_delegateDist` and `simProxySig_eq_signDist`), and
negative boundaries (altered warrant `w' ≠ w`, wrong proxy secret `skP' ≠ skP`, invalid
delegation failing `verifyProxySig`, and `g = 0` degeneracy).
-/

public section

namespace CslibFrontierTests.Crypto.ProxySignature

open Cslib.Crypto.Protocols.ProxySignature

/-- Proof that `7` is prime. -/
theorem prime7 : Nat.Prime 7 := by norm_num

/-- Proof that `11` is prime. -/
theorem prime11 : Nat.Prime 11 := by norm_num

/-- Sample warrant hash `Hw : ℕ → ZMod 7 → ZMod 7` binding warrant and commitment. -/
@[expose] def hw7 (w : ℕ) (kPt : ZMod 7) : ZMod 7 := (w : ZMod 7) + 2 * kPt + 1

/-- Sample message hash `Hm` over `ZMod 7`. -/
@[expose] def hm7 (del : Delegation (ZMod 7) ℕ 7) (m : ℕ) (rPt : ZMod 7) : ZMod 7 :=
  (del.warrant : ZMod 7) + del.commitK + (m : ZMod 7) + 3 * rPt + 2

/-- Sample warrant hash `Hw` over `ZMod 11`. -/
@[expose] def hw11 (w : ℕ) (kPt : ZMod 11) : ZMod 11 := 3 * (w : ZMod 11) + kPt + 2

/-- Sample message hash `Hm` over `ZMod 11`. -/
@[expose] def hm11 (del : Delegation (ZMod 11) ℕ 11) (m : ℕ) (rPt : ZMod 11) : ZMod 11 :=
  del.respSigma + 2 * (m : ZMod 11) + rPt + 1

/-- Generator in `ZMod 7`. -/
@[expose] def g7 : ZMod 7 := 2

/-- Original signer secret key in `ZMod 7`. -/
@[expose] def skO7 : ZMod 7 := 3

/-- Original signer public key in `ZMod 7`. -/
@[expose] def pkO7 : ZMod 7 := skO7 • g7

/-- Proxy signer secret key in `ZMod 7`. -/
@[expose] def skP7 : ZMod 7 := 4

/-- Proxy signer public key in `ZMod 7`. -/
@[expose] def pkP7 : ZMod 7 := skP7 • g7

/-- Honest `ZMod 7` delegation for warrant `w = 1`, nonce `k = 4`. -/
@[expose] def del7 : Delegation (ZMod 7) ℕ 7 := delegate g7 hw7 skO7 1 4

/-- Delegation for the same nonce `k = 4` under a different warrant `w = 2`. -/
@[expose] def del7Alt : Delegation (ZMod 7) ℕ 7 := delegate g7 hw7 skO7 2 4

/-- Tampered `ZMod 7` delegation with wrong response scalar. -/
@[expose] def badDel7 : Delegation (ZMod 7) ℕ 7 := ⟨1, del7.commitK, del7.respSigma + 1⟩

/-- Honest `ZMod 7` proxy signature on message `m = 3`, nonce `r = 6`. -/
@[expose] def sig7 : ProxySig (ZMod 7) ℕ 7 :=
  sign g7 hm7 (deriveProxySk skP7 del7) del7 3 6

/-- Second `ZMod 7` proxy signature reusing `del7` and `r = 6` on message `m = 4`. -/
@[expose] def sig7Alt : ProxySig (ZMod 7) ℕ 7 :=
  sign g7 hm7 (deriveProxySk skP7 del7) del7 4 6

/-- Forged proxy signature using wrong proxy secret `skP7 + 1`. -/
@[expose] def badSigWrongSk7 : ProxySig (ZMod 7) ℕ 7 :=
  sign g7 hm7 (deriveProxySk (skP7 + 1) del7) del7 3 6

/-- Proxy signature carrying tampered delegation `badDel7`. -/
@[expose] def badSigDel7 : ProxySig (ZMod 7) ℕ 7 :=
  sign g7 hm7 (deriveProxySk skP7 badDel7) badDel7 3 6

/-- Proxy signature with tampered warrant inside delegation. -/
@[expose] def badSigWarrant7 : ProxySig (ZMod 7) ℕ 7 :=
  ⟨⟨2, del7.commitK, del7.respSigma⟩, sig7.commitR, sig7.respS⟩

/-- Generator and keys in `ZMod 11`. -/
@[expose] def g11 : ZMod 11 := 3

/-- Original signer secret key in `ZMod 11`. -/
@[expose] def skO11 : ZMod 11 := 4

/-- Original signer public key in `ZMod 11`. -/
@[expose] def pkO11 : ZMod 11 := skO11 • g11

/-- Proxy signer secret key in `ZMod 11`. -/
@[expose] def skP11 : ZMod 11 := 9

/-- Proxy signer public key in `ZMod 11`. -/
@[expose] def pkP11 : ZMod 11 := skP11 • g11

/-- Honest `ZMod 11` delegation for warrant `w = 2`, nonce `k = 5`. -/
@[expose] def del11 : Delegation (ZMod 11) ℕ 11 := delegate g11 hw11 skO11 2 5

/-- Honest `ZMod 11` proxy signature on message `m = 7`, nonce `r = 8`. -/
@[expose] def sig11 : ProxySig (ZMod 11) ℕ 11 :=
  sign g11 hm11 (deriveProxySk skP11 del11) del11 7 8

/-- Executable `decide` tests over `ZMod 7` and `ZMod 11`: completeness, `DecidableEq`, and
negative boundaries (altered warrant, wrong proxy secret, tampered delegation, `g = 0`). -/
example :
    verifyDelegation g7 hw7 pkO7 del7 = true ∧
      verifyProxySig g7 hw7 hm7 pkO7 pkP7 3 sig7 = true ∧
      deriveProxySk skP7 del7 • g7 = proxyPubKey hw7 pkO7 pkP7 del7 ∧
      del7 ≠ del7Alt ∧
      sig7 ≠ sig7Alt ∧
      verifyDelegation g7 hw7 pkO7 badDel7 = false ∧
      verifyProxySig g7 hw7 hm7 pkO7 pkP7 3 badSigDel7 = false ∧
      verifyProxySig g7 hw7 hm7 pkO7 pkP7 3 badSigWrongSk7 = false ∧
      verifyProxySig g7 hw7 hm7 pkO7 pkP7 3 badSigWarrant7 = false ∧
      verifyDelegation (0 : ZMod 7) hw7 0 (delegate (0 : ZMod 7) hw7 (skO7 + 1) 1 4) = true ∧
      verifyDelegation g11 hw11 pkO11 del11 = true ∧
      verifyProxySig g11 hw11 hm11 pkO11 pkP11 7 sig11 = true := by
  decide

section SecurityTests

local instance : Fact (Nat.Prime 7) := ⟨prime7⟩
local instance : Fact (Nat.Prime 11) := ⟨prime11⟩

/-- Kernel-checked `decide +kernel` check for concrete two-fork extraction over `ZMod 7`. -/
example :
    extractOriginalSk pkO7 (hw7 1 del7.commitK) (hw7 2 del7Alt.commitK) del7 del7Alt = skO7 ∧
      extractProxySk (proxyPubKey hw7 pkO7 pkP7 del7)
          (hm7 del7 3 sig7.commitR) (hm7 del7 4 sig7Alt.commitR) sig7 sig7Alt =
        deriveProxySk skP7 del7 ∧
      extractProxySignerSk (proxyPubKey hw7 pkO7 pkP7 del7)
          (hm7 del7 3 sig7.commitR) (hm7 del7 4 sig7Alt.commitR) sig7 sig7Alt = skP7 := by
  decide +kernel

/-- Theorem-level check of completeness, delegation and proxy-signature two-fork extraction, and
exact `PMF` special HVZK simulation over `ZMod 7` and `ZMod 11`. -/
theorem proxySig_completeness_extraction_and_zk :
    verifyDelegation g7 hw7 pkO7 del7 = true ∧
      verifyProxySig g7 hw7 hm7 pkO7 pkP7 3 sig7 = true ∧
      verifyDelegation g11 hw11 pkO11 del11 = true ∧
      verifyProxySig g11 hw11 hm11 pkO11 pkP11 7 sig11 = true ∧
      extractOriginalSk pkO7 (hw7 1 del7.commitK) (hw7 2 del7Alt.commitK) del7 del7Alt = skO7 ∧
      extractProxySk (proxyPubKey hw7 pkO7 pkP7 del7)
          (hm7 del7 3 sig7.commitR) (hm7 del7 4 sig7Alt.commitR) sig7 sig7Alt =
        deriveProxySk skP7 del7 ∧
      extractProxySignerSk (proxyPubKey hw7 pkO7 pkP7 del7)
          (hm7 del7 3 sig7.commitR) (hm7 del7 4 sig7Alt.commitR) sig7 sig7Alt = skP7 ∧
      extractOriginalSk (0 : ZMod 7) (hw7 1 0) (hw7 2 0)
          (delegate (0 : ZMod 7) hw7 skO7 1 4) (delegate (0 : ZMod 7) hw7 skO7 2 4) •
        (0 : ZMod 7) = 0 ∧
      simDelegation g7 1 pkO7 2 = delegateDist g7 skO7 1 2 ∧
      simProxySig g7 hw7 pkO7 pkP7 del7 5 = signDist g7 hw7 pkO7 skP7 del7 5 ∧
      simDelegation g11 2 pkO11 4 = delegateDist g11 skO11 2 4 ∧
      simProxySig g11 hw11 pkO11 pkP11 del11 6 = signDist g11 hw11 pkO11 skP11 del11 6 := by
  have hg7 : g7 ≠ 0 := by decide
  have hdel7 : verifyDelegation g7 hw7 pkO7 del7 = true :=
    verifyDelegation_delegate g7 hw7 rfl 1 4
  have hdel7Alt : verifyDelegation g7 hw7 pkO7 del7Alt = true :=
    verifyDelegation_delegate g7 hw7 rfl 2 4
  have hsig7 : verifyProxySig g7 hw7 hm7 pkO7 pkP7 3 sig7 = true :=
    verifyProxySig_sign g7 hw7 hm7 rfl hdel7 3 6
  have hsig7Alt : verifyProxySig g7 hw7 hm7 pkO7 pkP7 4 sig7Alt = true :=
    verifyProxySig_sign g7 hw7 hm7 rfl hdel7 4 6
  have hdel11 : verifyDelegation g11 hw11 pkO11 del11 = true :=
    verifyDelegation_delegate g11 hw11 rfl 2 5
  have hsig11 : verifyProxySig g11 hw11 hm11 pkO11 pkP11 7 sig11 = true :=
    verifyProxySig_sign g11 hw11 hm11 rfl hdel11 7 8
  have hkc : del7.commitK = del7Alt.commitK := rfl
  have hsdel : sig7.delegation = sig7Alt.delegation := rfl
  have hsr : sig7.commitR = sig7Alt.commitR := rfl
  have hexO := extractOriginalSk_of_delegation_fork hg7 rfl (by decide : hw7 1 del7.commitK ≠
    hw7 2 del7Alt.commitK) hkc hdel7 hdel7Alt
  have hexP := extractProxySk_of_sig_fork hg7 rfl (by decide : hm7 del7 3 sig7.commitR ≠
    hm7 del7 4 sig7Alt.commitR) hsdel hsr hsig7 hsig7Alt
  have hzero0 : verifyDelegationWith (0 : ZMod 7) 0 (hw7 1 0)
      (delegate (0 : ZMod 7) hw7 skO7 1 4) = true :=
    verifyDelegation_delegate (0 : ZMod 7) hw7 (smul_zero skO7).symm 1 4
  have hzero1 : verifyDelegationWith (0 : ZMod 7) 0 (hw7 2 0)
      (delegate (0 : ZMod 7) hw7 skO7 2 4) = true :=
    verifyDelegation_delegate (0 : ZMod 7) hw7 (smul_zero skO7).symm 2 4
  have hexZero := extractOriginalSk_smul_eq_pkO (by decide : hw7 1 0 ≠ hw7 2 0) rfl hzero0 hzero1
  exact ⟨hdel7, hsig7, hdel11, hsig11, hexO, hexP.left, hexP.right, hexZero,
    simDelegation_eq_delegateDist g7 1 rfl 2, simProxySig_eq_signDist g7 hw7 rfl hdel7 5,
    simDelegation_eq_delegateDist g11 2 rfl 4, simProxySig_eq_signDist g11 hw11 rfl hdel11 6⟩

end SecurityTests

end CslibFrontierTests.Crypto.ProxySignature
