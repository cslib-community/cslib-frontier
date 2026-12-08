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

Exercises `Cslib.Crypto.Protocols.ProxySignature` over `ZMod 7`: honest delegation and proxy
signing, `DecidableEq` on `Delegation` and `ProxySig`, two-fork extraction of `skO`, `skProxy`,
and `skP` (`decide +kernel`), cross-proxy hijacking rejection (`pkE7 ≠ pkP7`), tampered warrant
and wrong-key/delegation rejections, and the `g = 0` degeneracy boundary.
-/

public section

namespace CslibFrontierTests.Crypto.ProxySignature

open Cslib.Crypto.Protocols.ProxySignature

private theorem prime7 : Nat.Prime 7 := by norm_num

/-- Sample warrant hash `Hw : ℕ → ZMod 7 → ZMod 7 → ZMod 7` binding warrant, proxy public key, and
delegation commitment. -/
private def hw7 (w : ℕ) (pkP kPt : ZMod 7) : ZMod 7 := (w : ZMod 7) + 3 * pkP + 2 * kPt + 1

/-- Sample public message hash `Hm` over `ZMod 7`. -/
private def hm7 (w : ℕ) (commitK : ZMod 7) (m : ℕ) (rPt : ZMod 7) : ZMod 7 :=
  (w : ZMod 7) + commitK + (m : ZMod 7) + 3 * rPt + 2

private def g7 : ZMod 7 := 2

private def skO7 : ZMod 7 := 3

private def pkO7 : ZMod 7 := skO7 • g7

private def skP7 : ZMod 7 := 4

private def pkP7 : ZMod 7 := skP7 • g7

private def skE7 : ZMod 7 := 5

private def pkE7 : ZMod 7 := skE7 • g7

private def del7 : Delegation (ZMod 7) ℕ 7 := delegate g7 hw7 skO7 1 pkP7 4

private def del7Alt : Delegation (ZMod 7) ℕ 7 := delegate g7 hw7 skO7 2 pkP7 4

private def badDel7 : Delegation (ZMod 7) ℕ 7 := ⟨1, del7.commitK, del7.respSigma + 1⟩

private def sig7 : ProxySig (ZMod 7) ℕ 7 :=
  sign g7 hm7 (deriveProxySk skP7 del7) del7 3 6

private def sig7Alt : ProxySig (ZMod 7) ℕ 7 :=
  sign g7 hm7 (deriveProxySk skP7 del7) del7 4 6

private def badSigWrongSk7 : ProxySig (ZMod 7) ℕ 7 :=
  sign g7 hm7 (deriveProxySk (skP7 + 1) del7) del7 3 6

private def badSigDel7 : ProxySig (ZMod 7) ℕ 7 :=
  sign g7 hm7 (deriveProxySk skP7 badDel7) badDel7 3 6

private def badSigWarrant7 : ProxySig (ZMod 7) ℕ 7 :=
  ⟨3, del7.commitK, sig7.sigR, sig7.sigS⟩

private def hijackSig7 : ProxySig (ZMod 7) ℕ 7 :=
  sign g7 hm7 (deriveProxySk skE7 del7) del7 3 6

/-- Executable `decide` tests over `ZMod 7`: completeness, `DecidableEq`, cross-proxy hijacking
rejection (`pkE7 ≠ pkP7`), tampered warrant/key/delegation rejections, and `g = 0` degeneracy. -/
example :
    verifyDelegation g7 hw7 pkO7 pkP7 del7 = true ∧
      verifyProxySig g7 hw7 hm7 pkO7 pkP7 3 sig7 = true ∧
      deriveProxySk skP7 del7 • g7 = proxyPubKey hw7 pkO7 pkP7 del7.warrant del7.commitK ∧
      del7 ≠ del7Alt ∧
      sig7 ≠ sig7Alt ∧
      pkE7 ≠ pkP7 ∧
      hw7 1 pkE7 del7.commitK ≠ hw7 1 pkP7 del7.commitK ∧
      proxyPubKey hw7 pkO7 pkE7 del7.warrant del7.commitK ≠
        proxyPubKey hw7 pkO7 pkP7 del7.warrant del7.commitK ∧
      verifyDelegation g7 hw7 pkO7 pkE7 del7 = false ∧
      verifyProxySig g7 hw7 hm7 pkO7 pkE7 3 hijackSig7 = false ∧
      verifyDelegation g7 hw7 pkO7 pkP7 badDel7 = false ∧
      verifyProxySig g7 hw7 hm7 pkO7 pkP7 3 badSigDel7 = false ∧
      verifyProxySig g7 hw7 hm7 pkO7 pkP7 3 badSigWrongSk7 = false ∧
      verifyProxySig g7 hw7 hm7 pkO7 pkP7 3 badSigWarrant7 = false ∧
      verifyDelegation (0 : ZMod 7) hw7 0 0
        (delegate (0 : ZMod 7) hw7 (skO7 + 1) 1 0 4) = true := by
  decide

section ExtractionTests

local instance : Fact (Nat.Prime 7) := ⟨prime7⟩

/-- Kernel-checked `decide +kernel` check for concrete two-fork extraction over `ZMod 7`. -/
example :
    extractOriginalSk (hw7 1 pkP7 del7.commitK) (hw7 2 pkP7 del7Alt.commitK) del7 del7Alt =
        skO7 ∧
      extractProxySk (hm7 sig7.warrant sig7.commitK 3 sig7.sigR)
          (hm7 sig7Alt.warrant sig7Alt.commitK 4 sig7Alt.sigR) sig7 sig7Alt =
        deriveProxySk skP7 del7 ∧
      extractProxySignerSk del7.respSigma (hm7 sig7.warrant sig7.commitK 3 sig7.sigR)
          (hm7 sig7Alt.warrant sig7Alt.commitK 4 sig7Alt.sigR) sig7 sig7Alt = skP7 := by
  decide +kernel

end ExtractionTests

end CslibFrontierTests.Crypto.ProxySignature
