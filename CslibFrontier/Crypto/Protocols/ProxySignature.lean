/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear

/-!
# Warrant-based Schnorr proxy signatures

Formalizes partial-delegation-by-warrant Schnorr proxy signatures (Mambo, Usuda, and Okamoto,
IEICE Transactions 1996; Boldyreva, Palacio, and Warinschi, ACM CCS 2003) over an additive
`ZMod q`-module `G`, reusing `Cslib.Crypto.Protocols.SigmaProtocol.schnorr`, `linearExtract`, and
`linearSimulate` from `CslibFrontier/Crypto/Protocols/SigmaProtocol/Linear.lean`.

An original signer holding `(skO, pkO = skO • g)` delegates signing authority for a warrant `w : W`
to a proxy signer holding `(skP, pkP = skP • g)` via a Schnorr delegation tuple
`(warrant, commitK, respSigma)` satisfying `respSigma • g = commitK + Hw warrant commitK • pkO`.
The proxy signer derives `deriveProxySk skP del = del.respSigma + skP` for the derived proxy public
key `proxyPubKey Hw pkO pkP del = del.commitK + Hw del.warrant del.commitK • pkO + pkP`, and signs
messages with Schnorr under `proxyPubKey`.

## Main definitions

* `Cslib.Crypto.Protocols.ProxySignature.Delegation`,
  `Cslib.Crypto.Protocols.ProxySignature.ProxySig`: warrant-bound delegation and proxy signature
  structures.
* `Cslib.Crypto.Protocols.ProxySignature.delegate`,
  `Cslib.Crypto.Protocols.ProxySignature.deriveProxySk`,
  `Cslib.Crypto.Protocols.ProxySignature.proxyPubKey`,
  `Cslib.Crypto.Protocols.ProxySignature.sign`: delegation, proxy key derivation, and proxy
  signing.
* `Cslib.Crypto.Protocols.ProxySignature.verifyDelegationWith`,
  `Cslib.Crypto.Protocols.ProxySignature.verifyDelegation`,
  `Cslib.Crypto.Protocols.ProxySignature.verifyProxySigWith`,
  `Cslib.Crypto.Protocols.ProxySignature.verifyProxySig`: challenge-parameterized and
  hash-specialized verifiers delegating directly to `SigmaProtocol.schnorr`.
* `Cslib.Crypto.Protocols.ProxySignature.extractOriginalSk`,
  `Cslib.Crypto.Protocols.ProxySignature.extractProxySk`,
  `Cslib.Crypto.Protocols.ProxySignature.extractProxySignerSk`: two-fork witness extractors
  delegating to `SigmaProtocol.linearExtract`.
* `Cslib.Crypto.Protocols.ProxySignature.delegateDist`,
  `Cslib.Crypto.Protocols.ProxySignature.simDelegation`,
  `Cslib.Crypto.Protocols.ProxySignature.signDist`,
  `Cslib.Crypto.Protocols.ProxySignature.simProxySig`: honest transcript distributions and
  `SigmaProtocol.linearSimulate` transcript simulators for fixed challenges.

## Main results

* `Cslib.Crypto.Protocols.ProxySignature.verifyDelegationWith_iff`,
  `Cslib.Crypto.Protocols.ProxySignature.verifyProxySigWith_iff`: verification
  characterizations via `SigmaProtocol.schnorr`.
* `Cslib.Crypto.Protocols.ProxySignature.proxySk_smul_eq_proxyPubKey`,
  `Cslib.Crypto.Protocols.ProxySignature.verifyDelegation_delegate`,
  `Cslib.Crypto.Protocols.ProxySignature.verifyProxySig_sign`: proxy key consistency and honest
  delegation/signature completeness for any nonzero `q : ℕ` (`[NeZero q]`).
* `Cslib.Crypto.Protocols.ProxySignature.extractOriginalSk_smul_eq_pkO`,
  `Cslib.Crypto.Protocols.ProxySignature.extractOriginalSk_of_delegation_fork`: two-fork original
  secret-key extraction (`[Fact q.Prime]`).
* `Cslib.Crypto.Protocols.ProxySignature.extractProxySk_smul_eq_proxyPubKey`,
  `Cslib.Crypto.Protocols.ProxySignature.extractProxySignerSk_smul_eq_pkP`,
  `Cslib.Crypto.Protocols.ProxySignature.extractProxySk_of_sig_fork`: two-fork proxy-key
  extraction and strong identifiability isolating `skP` (`[Fact q.Prime]`).
* `Cslib.Crypto.Protocols.ProxySignature.simDelegation_eq_delegateDist`,
  `Cslib.Crypto.Protocols.ProxySignature.simProxySig_eq_signDist`: exact `PMF` special
  honest-verifier zero-knowledge transcript simulation via `SigmaProtocol.schnorr_specialHVZK`.

## Scope

Algebraic completeness, key consistency, two-fork special soundness for both delegation and proxy
signing (with strong identifiability of the proxy signer's secret key), and exact `PMF` special
HVZK transcript simulation for fixed challenges over an additive `ZMod q`-module `G`. Computational
discrete-logarithm security, adaptive ROM/EUF-CMA proxy-unforgeability games (requiring Fiat–Shamir
forking over hash queries `Hw`, `Hm`), warrant-semantics validation, and PPT encodings are out of
scope.

## References

* M. Mambo, K. Usuda, and E. Okamoto, *Proxy Signatures for Delegating Signing Operation*,
  IEICE Transactions on Fundamentals, 1996.
* A. Boldyreva, A. Palacio, and B. Warinschi, *Secure Proxy Signature Schemes for Delegation of
  Signing Rights*, ACM CCS 2003.
-/

public section

namespace Cslib.Crypto.Protocols.ProxySignature

open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability

/-- Warrant-bound delegation tuple `(warrant, commitK, respSigma)` from original signer to proxy
signer. -/
@[ext]
structure Delegation (G W : Type) (q : ℕ) where
  /-- Authorization warrant specifying permitted messages or scope. -/
  warrant : W
  /-- Ephemeral delegation commitment `commitK = k • g`. -/
  commitK : G
  /-- Delegation scalar `respSigma = k + Hw warrant commitK * skO`. -/
  respSigma : ZMod q

/-- Computable equality for `Delegation G W q` without redundant `[DecidableEq (ZMod q)]`. -/
instance instDecidableEqDelegation {G W : Type} {q : ℕ} [DecidableEq G] [DecidableEq W] :
    DecidableEq (Delegation G W q)
  | ⟨w₁, k₁, s₁⟩, ⟨w₂, k₂, s₂⟩ =>
    if hw : w₁ = w₂ then
      if hk : k₁ = k₂ then
        if hs : s₁ = s₂ then isTrue (by subst hw hk hs; rfl)
        else isFalse fun h => hs (congrArg Delegation.respSigma h)
      else isFalse fun h => hk (congrArg Delegation.commitK h)
    else isFalse fun h => hw (congrArg Delegation.warrant h)

/-- Proxy signature tuple `(delegation, commitR, respS)` under a warrant-derived proxy key. -/
@[ext]
structure ProxySig (G W : Type) (q : ℕ) where
  /-- Warrant-bound delegation authorizing the proxy signer. -/
  delegation : Delegation G W q
  /-- Ephemeral signing commitment `commitR = r • g`. -/
  commitR : G
  /-- Schnorr response `respS = r + Hm delegation m commitR * skProxy`. -/
  respS : ZMod q

/-- Computable equality for `ProxySig G W q` without redundant `[DecidableEq (ZMod q)]`. -/
instance instDecidableEqProxySig {G W : Type} {q : ℕ} [DecidableEq G] [DecidableEq W] :
    DecidableEq (ProxySig G W q)
  | ⟨d₁, r₁, s₁⟩, ⟨d₂, r₂, s₂⟩ =>
    if hd : d₁ = d₂ then
      if hr : r₁ = r₂ then
        if hs : s₁ = s₂ then isTrue (by subst hd hr hs; rfl)
        else isFalse fun h => hs (congrArg ProxySig.respS h)
      else isFalse fun h => hr (congrArg ProxySig.commitR h)
    else isFalse fun h => hd (congrArg ProxySig.delegation h)

section Operations

variable {q : ℕ} {G W M : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Create a Schnorr warrant delegation using original signer secret `skO` and nonce `k`. -/
@[expose] def delegate (g : G) (Hw : W → G → ZMod q) (skO : ZMod q) (w : W) (k : ZMod q) :
    Delegation G W q :=
  ⟨w, k • g, k + Hw w (k • g) * skO⟩

/-- Derive the proxy signing secret key `del.respSigma + skP` from a delegation and `skP`. -/
@[expose] def deriveProxySk (skP : ZMod q) (del : Delegation G W q) : ZMod q :=
  del.respSigma + skP

/-- Public verification key induced by a delegation `del` and proxy public key `pkP`. -/
@[expose] def proxyPubKey (Hw : W → G → ZMod q) (pkO pkP : G) (del : Delegation G W q) : G :=
  del.commitK + Hw del.warrant del.commitK • pkO + pkP

/-- Sign a message `m` under delegation `del` using derived proxy secret `skProxy` and nonce `r`.
-/
@[expose] def sign (g : G) (Hm : Delegation G W q → M → G → ZMod q) (skProxy : ZMod q)
    (del : Delegation G W q) (m : M) (r : ZMod q) : ProxySig G W q :=
  ⟨del, r • g, r + Hm del m (r • g) * skProxy⟩

variable [NeZero q] [DecidableEq G]

/-- Verify a delegation against explicit challenge `c` via `SigmaProtocol.schnorr`. -/
@[expose] noncomputable def verifyDelegationWith (g pkO : G) (c : ZMod q)
    (del : Delegation G W q) : Bool :=
  (schnorr (Function.Embedding.refl (ZMod q)) g).verify pkO del.commitK c del.respSigma

/-- Verify a warrant-hashed delegation `del` using hash function `Hw`. -/
@[expose] noncomputable def verifyDelegation (g : G) (Hw : W → G → ZMod q) (pkO : G)
    (del : Delegation G W q) : Bool :=
  verifyDelegationWith g pkO (Hw del.warrant del.commitK) del

/-- Verify a proxy signature against explicit signing challenge `e` via `SigmaProtocol.schnorr`. -/
@[expose] noncomputable def verifyProxySigWith (g : G) (Hw : W → G → ZMod q) (pkO pkP : G)
    (e : ZMod q) (sig : ProxySig G W q) : Bool :=
  verifyDelegation g Hw pkO sig.delegation &&
    (schnorr (Function.Embedding.refl (ZMod q)) g).verify
      (proxyPubKey Hw pkO pkP sig.delegation) sig.commitR e sig.respS

/-- Verify a proxy signature `sig` on message `m` using delegation hash `Hw` and message hash `Hm`.
-/
@[expose] noncomputable def verifyProxySig (g : G) (Hw : W → G → ZMod q)
    (Hm : Delegation G W q → M → G → ZMod q) (pkO pkP : G) (m : M) (sig : ProxySig G W q) :
    Bool :=
  verifyProxySigWith g Hw pkO pkP (Hm sig.delegation m sig.commitR) sig

end Operations

section Completeness

variable {q : ℕ} [NeZero q] {G W M : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]

/-- Characterization of `verifyDelegationWith` via `SigmaProtocol.schnorr`. -/
theorem verifyDelegationWith_iff (g pkO : G) (c : ZMod q) (del : Delegation G W q) :
    verifyDelegationWith g pkO c del = true ↔
      (schnorr (Function.Embedding.refl (ZMod q)) g).Accepts
        pkO del.commitK c del.respSigma := by
  rfl

/-- Characterization of `verifyProxySigWith` via delegation validity and `SigmaProtocol.schnorr`. -/
theorem verifyProxySigWith_iff (g : G) (Hw : W → G → ZMod q) (pkO pkP : G) (e : ZMod q)
    (sig : ProxySig G W q) :
    verifyProxySigWith g Hw pkO pkP e sig = true ↔
      verifyDelegation g Hw pkO sig.delegation = true ∧
        (schnorr (Function.Embedding.refl (ZMod q)) g).Accepts
          (proxyPubKey Hw pkO pkP sig.delegation) sig.commitR e sig.respS := by
  simp only [verifyProxySigWith, Bool.and_eq_true, Accepts]

/-- Any valid delegation makes `(deriveProxySk skP del) • g` equal `proxyPubKey Hw pkO pkP del`
whenever `pkP = skP • g`. -/
theorem proxySk_smul_eq_proxyPubKey {g : G} {Hw : W → G → ZMod q} {pkO pkP : G} {skP : ZMod q}
    (hpkP : pkP = skP • g) {del : Delegation G W q}
    (hdel : verifyDelegation g Hw pkO del = true) :
    deriveProxySk skP del • g = proxyPubKey Hw pkO pkP del := by
  simp only [verifyDelegation, verifyDelegationWith_iff, schnorr_accepts_iff] at hdel
  simp only [deriveProxySk, proxyPubKey, add_smul, hdel, hpkP, Function.Embedding.refl_apply]

/-- An honest delegation produced by `delegate` passes `verifyDelegation` for `[NeZero q]`. -/
theorem verifyDelegation_delegate (g : G) (Hw : W → G → ZMod q) {pkO : G} {skO : ZMod q}
    (hpkO : pkO = skO • g) (w : W) (k : ZMod q) :
    verifyDelegation g Hw pkO (delegate g Hw skO w k) = true := by
  simp only [verifyDelegation, verifyDelegationWith_iff, schnorr_accepts_iff]
  simp only [delegate, add_smul, mul_smul, Function.Embedding.refl_apply, hpkO]

/-- An honest proxy signature produced by `sign` with `deriveProxySk skP del` passes
`verifyProxySig` whenever `del` is valid and `pkP = skP • g`. -/
theorem verifyProxySig_sign (g : G) (Hw : W → G → ZMod q) (Hm : Delegation G W q → M → G → ZMod q)
    {pkO pkP : G} {skP : ZMod q} (hpkP : pkP = skP • g) {del : Delegation G W q}
    (hdel : verifyDelegation g Hw pkO del = true) (m : M) (r : ZMod q) :
    verifyProxySig g Hw Hm pkO pkP m (sign g Hm (deriveProxySk skP del) del m r) = true := by
  simp only [verifyProxySig, verifyProxySigWith_iff]
  refine ⟨hdel, schnorr_accepts_iff.mpr ?_⟩
  simp only [sign, add_smul, mul_smul, Function.Embedding.refl_apply,
    proxySk_smul_eq_proxyPubKey hpkP hdel]

end Completeness

section Extraction

variable {q : ℕ} [Fact q.Prime] {G W : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]

/-- Extract a candidate original signer secret from two delegations sharing `commitK`. -/
@[expose] def extractOriginalSk (pkO : G) (c₁ c₂ : ZMod q) (del₁ del₂ : Delegation G W q) :
    ZMod q :=
  linearExtract (Function.Embedding.refl (ZMod q))
    pkO del₁.commitK c₁ del₁.respSigma c₂ del₂.respSigma

/-- Extract a candidate derived proxy secret from two proxy signatures sharing `commitR`. -/
@[expose] def extractProxySk (pkProxy : G) (e₁ e₂ : ZMod q) (sig₁ sig₂ : ProxySig G W q) :
    ZMod q :=
  linearExtract (Function.Embedding.refl (ZMod q))
    pkProxy sig₁.commitR e₁ sig₁.respS e₂ sig₂.respS

/-- Isolate the proxy signer's own secret key `skP` by subtracting `sig₁.delegation.respSigma`
from the extracted proxy signing key (strong identifiability). -/
@[expose] def extractProxySignerSk (pkProxy : G) (e₁ e₂ : ZMod q)
    (sig₁ sig₂ : ProxySig G W q) : ZMod q :=
  extractProxySk pkProxy e₁ e₂ sig₁ sig₂ - sig₁.delegation.respSigma

/-- Two accepting delegations with the same `commitK` and distinct challenges extract a witness `w`
satisfying `w • g = pkO` via `SigmaProtocol.schnorr_specialSoundness`. -/
theorem extractOriginalSk_smul_eq_pkO {g pkO : G} {c₁ c₂ : ZMod q} {del₁ del₂ : Delegation G W q}
    (hc : c₁ ≠ c₂) (hk : del₁.commitK = del₂.commitK)
    (h₁ : verifyDelegationWith g pkO c₁ del₁ = true)
    (h₂ : verifyDelegationWith g pkO c₂ del₂ = true) :
    extractOriginalSk pkO c₁ c₂ del₁ del₂ • g = pkO := by
  rw [verifyDelegationWith_iff] at h₁ h₂
  rw [hk] at h₁
  simpa only [extractOriginalSk, hk] using
    schnorr_specialSoundness pkO del₂.commitK c₁ del₁.respSigma c₂ del₂.respSigma hc h₁ h₂

/-- When `g ≠ 0` and `pkO = skO • g`, a delegation fork recovers `skO` exactly. -/
theorem extractOriginalSk_of_delegation_fork {g pkO : G} {skO c₁ c₂ : ZMod q}
    (hg : g ≠ 0) (hpkO : pkO = skO • g) {del₁ del₂ : Delegation G W q}
    (hc : c₁ ≠ c₂) (hk : del₁.commitK = del₂.commitK)
    (h₁ : verifyDelegationWith g pkO c₁ del₁ = true)
    (h₂ : verifyDelegationWith g pkO c₂ del₂ = true) :
    extractOriginalSk pkO c₁ c₂ del₁ del₂ = skO := by
  exact smul_left_injective (ZMod q) hg
    ((extractOriginalSk_smul_eq_pkO hc hk h₁ h₂).trans hpkO)

/-- Two accepting proxy signatures sharing `delegation` and `commitR` with distinct challenges
extract `skProxy` satisfying `skProxy • g = proxyPubKey` via `schnorr_specialSoundness`. -/
theorem extractProxySk_smul_eq_proxyPubKey {g : G} {Hw : W → G → ZMod q} {pkO pkP : G}
    {e₁ e₂ : ZMod q} {sig₁ sig₂ : ProxySig G W q} (he : e₁ ≠ e₂)
    (hdel : sig₁.delegation = sig₂.delegation) (hr : sig₁.commitR = sig₂.commitR)
    (h₁ : verifyProxySigWith g Hw pkO pkP e₁ sig₁ = true)
    (h₂ : verifyProxySigWith g Hw pkO pkP e₂ sig₂ = true) :
    extractProxySk (proxyPubKey Hw pkO pkP sig₁.delegation) e₁ e₂ sig₁ sig₂ • g =
      proxyPubKey Hw pkO pkP sig₁.delegation := by
  rw [verifyProxySigWith_iff] at h₁ h₂
  have hs₁ : (schnorr (Function.Embedding.refl (ZMod q)) g).Accepts
      (proxyPubKey Hw pkO pkP sig₁.delegation) sig₂.commitR e₁ sig₁.respS := hr ▸ h₁.right
  have hs₂ : (schnorr (Function.Embedding.refl (ZMod q)) g).Accepts
      (proxyPubKey Hw pkO pkP sig₁.delegation) sig₂.commitR e₂ sig₂.respS := hdel ▸ h₂.right
  simpa only [extractProxySk, hr] using
    schnorr_specialSoundness (proxyPubKey Hw pkO pkP sig₁.delegation) sig₂.commitR
      e₁ sig₁.respS e₂ sig₂.respS he hs₁ hs₂

/-- Subtracting `sig₁.delegation.respSigma` from the extracted proxy key isolates a witness for
`pkP`, establishing strong identifiability even against a dishonest original signer. -/
theorem extractProxySignerSk_smul_eq_pkP {g : G} {Hw : W → G → ZMod q} {pkO pkP : G}
    {e₁ e₂ : ZMod q} {sig₁ sig₂ : ProxySig G W q} (he : e₁ ≠ e₂)
    (hdel : sig₁.delegation = sig₂.delegation) (hr : sig₁.commitR = sig₂.commitR)
    (h₁ : verifyProxySigWith g Hw pkO pkP e₁ sig₁ = true)
    (h₂ : verifyProxySigWith g Hw pkO pkP e₂ sig₂ = true) :
    extractProxySignerSk (proxyPubKey Hw pkO pkP sig₁.delegation) e₁ e₂ sig₁ sig₂ • g =
      pkP := by
  have hproxy := extractProxySk_smul_eq_proxyPubKey he hdel hr h₁ h₂
  rw [verifyProxySigWith_iff] at h₁
  have hdelVer := h₁.left
  simp only [verifyDelegation, verifyDelegationWith_iff, schnorr_accepts_iff] at hdelVer
  simp only [extractProxySignerSk, sub_smul]
  rw [hproxy, proxyPubKey, hdelVer]
  simp only [Function.Embedding.refl_apply, add_sub_cancel_left]

/-- When `g ≠ 0` and `pkP = skP • g`, a proxy-signature fork recovers both `deriveProxySk skP del`
and the proxy signer's secret `skP` exactly. -/
theorem extractProxySk_of_sig_fork {g : G} {Hw : W → G → ZMod q} {pkO pkP : G} {skP e₁ e₂ : ZMod q}
    (hg : g ≠ 0) (hpkP : pkP = skP • g) {sig₁ sig₂ : ProxySig G W q} (he : e₁ ≠ e₂)
    (hdel : sig₁.delegation = sig₂.delegation) (hr : sig₁.commitR = sig₂.commitR)
    (h₁ : verifyProxySigWith g Hw pkO pkP e₁ sig₁ = true)
    (h₂ : verifyProxySigWith g Hw pkO pkP e₂ sig₂ = true) :
    extractProxySk (proxyPubKey Hw pkO pkP sig₁.delegation) e₁ e₂ sig₁ sig₂ =
        deriveProxySk skP sig₁.delegation ∧
      extractProxySignerSk (proxyPubKey Hw pkO pkP sig₁.delegation) e₁ e₂ sig₁ sig₂ = skP := by
  have hskP : extractProxySignerSk (proxyPubKey Hw pkO pkP sig₁.delegation) e₁ e₂ sig₁ sig₂ =
      skP :=
    smul_left_injective (ZMod q) hg
      ((extractProxySignerSk_smul_eq_pkP he hdel hr h₁ h₂).trans hpkP)
  refine ⟨?_, hskP⟩
  rw [← hskP, extractProxySignerSk, deriveProxySk, add_comm, sub_add_cancel]

end Extraction

section ZeroKnowledge

variable {q : ℕ} [NeZero q] {G W : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]

/-- Honest delegation transcript distribution for fixed challenge `c : ZMod q`. -/
@[expose] noncomputable def delegateDist (g : G) (skO : ZMod q) (w : W) (c : ZMod q) :
    PMF (Delegation G W q) :=
  ((schnorr (Function.Embedding.refl (ZMod q)) g).transcript skO (skO • g) c).map
    fun ⟨t, z⟩ => ⟨w, t, z⟩

/-- Special HVZK delegation simulator using `SigmaProtocol.linearSimulate`. -/
@[expose] noncomputable def simDelegation (g : G) (w : W) (pkO : G) (c : ZMod q) :
    PMF (Delegation G W q) :=
  (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod q) G g) id
      (Function.Embedding.refl (ZMod q)) pkO c).map
    fun ⟨t, z⟩ => ⟨w, t, z⟩

/-- Honest proxy-signature transcript distribution for fixed challenge `e : ZMod q`. -/
@[expose] noncomputable def signDist (g : G) (Hw : W → G → ZMod q) (pkO : G) (skP : ZMod q)
    (del : Delegation G W q) (e : ZMod q) : PMF (ProxySig G W q) :=
  ((schnorr (Function.Embedding.refl (ZMod q)) g).transcript (deriveProxySk skP del)
      (proxyPubKey Hw pkO (skP • g) del) e).map
    fun ⟨t, z⟩ => ⟨del, t, z⟩

/-- Special honest-verifier zero-knowledge proxy-signature simulator using `linearSimulate`. -/
@[expose] noncomputable def simProxySig (g : G) (Hw : W → G → ZMod q) (pkO pkP : G)
    (del : Delegation G W q) (e : ZMod q) : PMF (ProxySig G W q) :=
  (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod q) G g) id
      (Function.Embedding.refl (ZMod q)) (proxyPubKey Hw pkO pkP del) e).map
    fun ⟨t, z⟩ => ⟨del, t, z⟩

/-- Simulated delegation transcripts match the honest distribution identically for every fixed
challenge `c : ZMod q`. -/
theorem simDelegation_eq_delegateDist (g : G) (w : W) {pkO : G} {skO : ZMod q}
    (hpkO : pkO = skO • g) (c : ZMod q) :
    simDelegation g w pkO c = delegateDist g skO w c := by
  subst hpkO
  rw [simDelegation, delegateDist,
    (schnorr_specialHVZK (ι := Function.Embedding.refl (ZMod q)) (g := g)).transcript_eq
      skO (skO • g) rfl c]

/-- Simulated proxy-signature transcripts match the honest distribution identically for every
valid delegation `del` and fixed signing challenge `e : ZMod q`. -/
theorem simProxySig_eq_signDist (g : G) (Hw : W → G → ZMod q) {pkO pkP : G} {skP : ZMod q}
    (hpkP : pkP = skP • g) {del : Delegation G W q}
    (hdel : verifyDelegation g Hw pkO del = true) (e : ZMod q) :
    simProxySig g Hw pkO pkP del e = signDist g Hw pkO skP del e := by
  subst hpkP
  rw [simProxySig, signDist,
    (schnorr_specialHVZK (ι := Function.Embedding.refl (ZMod q)) (g := g)).transcript_eq
      (deriveProxySk skP del) (proxyPubKey Hw pkO (skP • g) del)
      (proxySk_smul_eq_proxyPubKey rfl hdel) e]

end ZeroKnowledge

end Cslib.Crypto.Protocols.ProxySignature
