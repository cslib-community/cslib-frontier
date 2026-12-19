/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.KDF.KeySchedule
public import CslibFrontier.Crypto.Protocols.Handshake.TLS13PQHybrid.Spec
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Core
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Active 1-RTT TLS 1.3 PQ/T Hybrid Handshake: Dual-PRF Best-of-Both-Worlds Reductions

Formalizes the fixed-parameter active 1-RTT TLS 1.3 Post-Quantum / Traditional (PQ/T) hybrid
handshake combining a typed key-encapsulation mechanism `pqKEM : KEM PQPK PQSK PQCT PQSS`
(instantiable with FIPS 203 `MLKEMTransform` via `HybridCombiner.mlkemTransformKEM`) and an
ephemeral Diffie–Hellman share over an additive `ZMod q`-module `G`, feeding both shared secrets
directly into a Dual-PRF `extractHybrid` stage (modeling RFC 9954 / RFC 10024 `HKDF-Extract` on
`ss_PQ ‖ ss_T` or `ss_T ‖ ss_PQ`) followed by the standard multi-stage `TLS13KeySchedule`
(`TLS13Core`):

* **Exact honest agreement (`tls13Hybrid_honest_agreement`)** and concrete ML-KEM integration hook
  (`tls13Hybrid_mlkemTransform_honest_agreement` via `HybridCombiner.mlkemTransformKEM_correct`).
* **Dual-PRF best-of-both-worlds active forward secrecy**: even when the server's long-term
  signing key `sk` is revealed after the handshake completes, the adversary's real-vs-random
  advantage on `(cATS, sATS)` is bounded in `ℝ≥0` by **either**:
  - the **PQ leg** (`tls13Hybrid_fs_adv_le_pq`): 1-time EUF-CMA, CRHF, `pqKEM` IND-CPA, left-slot
    Dual-PRF `PRF.advantage (S.extractHybrid S.derivedEarly)`, `expand` PRF, and `extractZero`
    KDF — requiring **no** classical DDH assumption or group bijectivity; **or**
  - the **classical leg** (`tls13Hybrid_fs_adv_le_trad`): 1-time EUF-CMA, CRHF, classical DDH,
    right-slot Dual-PRF `KDF.dualPRFSecondAdv (S.extractHybrid S.derivedEarly)`, `expand` PRF, and
    `extractZero` KDF — requiring **no** PQ KEM security assumption;
  - yielding the combined best-of-both-worlds minimum bound (`tls13Hybrid_fs_adv_le_min`).
* **Dual-PRF best-of-both-worlds active transcript binding**: active MITM transcript disagreement
  probability is bounded via either the PQ leg (`tls13Hybrid_transcriptBinding_adv_le_pq`) or the
  classical leg (`tls13Hybrid_transcriptBinding_adv_le_trad`), plus `Finished` MAC unforgeability.

Direct strict-PPT and strict oracle-PPT efficiency certificates for every explicit reduction below
live in `CslibFrontier.Crypto.Protocols.Handshake.TLS13PQHybrid.Efficiency`; uniform asymptotic
best-of-both-worlds key indistinguishability lives in `Asymptotic`.

## Scope

Single-session 1-RTT server-authenticated PQ/T hybrid handshake core at fixed parameters (using
exact `$ᵗ ZMod q` exponents in the protocol experiment and parameterizing all reductions by an
explicit fair-coin exponent sampler `sampleExp` with `CloseTo` transfer `δ`), modeling `EE`,
`Cert`, `CV`, and `Fin` in plaintext without PSK/0-RTT, client certificates, or concurrent
multi-session server oracles.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.HybridClientHello`,
  `HybridServerHello`, `HybridServerFlight`, `HybridCVTranscript`, `HybridFinTranscript`,
  `HybridFullTranscript`, `HybridWireFormat`, `TLS13HybridScheme`: hybrid 1-RTT handshake records,
  framing, and protocol operations.
* `TLS13HybridScheme.HybridMitm`, `TLS13HybridScheme.HybridFSAdversary`,
  `TLS13HybridScheme.tls13HybridFSExperiment`,
  `TLS13HybridScheme.tls13HybridTranscriptBindingExperiment`: active MITM, forward-secrecy, and
  transcript-binding security experiments.
* Explicit reductions: `hybridToSigForger`, `hybridToCVCRHF`, `hybridToBindCRHF`, `hybridToPQKEM`,
  `hybridToDualPRFLeft`, `hybridToDDH`, `hybridToDualPRFRight`, `hybridToHsExpandPRF`,
  `hybridFSToMsExtractKDF`, `hybridFSToApExpandPRF`, `hybridBindToFkKDF`,
  `hybridBindToMACChoose`, `hybridBindToMACGuess`.

## Main results

* `TLS13HybridScheme.tls13Hybrid_honest_agreement`,
  `TLS13HybridScheme.tls13Hybrid_mlkemTransform_honest_agreement`: honest-run agreement and
  `MLKEMTransform` hook.
* `TLS13HybridScheme.tls13Hybrid_fs_adv_le_pq`, `TLS13HybridScheme.tls13Hybrid_fs_adv_le_trad`,
  `TLS13HybridScheme.tls13Hybrid_fs_adv_le_min`: active forward-secrecy bounds under PQ KEM +
  left Dual-PRF, classical DDH + right Dual-PRF, and their minimum.
* `TLS13HybridScheme.tls13Hybrid_transcriptBinding_adv_le_pq`,
  `TLS13HybridScheme.tls13Hybrid_transcriptBinding_adv_le_trad`,
  `TLS13HybridScheme.tls13Hybrid_transcriptBinding_adv_le_min`: active transcript-binding bounds.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 4.4, 8.1, 10.5, and 11.5.
* [R. Cramer, V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], Section 7.1.2.
* [NIST, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*][NISTFIPS203], Section 6.
* Background standards (primary-source section locators not verified in this file):
  RFC 8446 / RFC 9846 (`tls13bis`), RFC 9954 (`draft-ietf-tls-hybrid-design`), RFC 10024
  (`draft-ietf-tls-ecdhe-mlkem`), and Dowling–Fischlin–Günther–Stebila (J. Cryptology 2021).
-/

public section

namespace Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.Handshake
  Cslib.Crypto.Protocols.KEM.HybridCombiner Cslib.Probability
open scoped NNReal

/-! ### 1. Hybrid Handshake Messages, Wire Framing, and Scheme -/

/-- Hybrid TLS 1.3 `ClientHello`: client nonce, PQ KEM public key, and ephemeral DH share. -/
structure HybridClientHello (PQPK G R : Type) where
  /-- Client random nonce. -/
  clientRandom : R
  /-- Client ephemeral post-quantum KEM encapsulation key (`ek`). -/
  pqPK : PQPK
  /-- Client ephemeral traditional DH share `x • g`. -/
  tradShare : G
  deriving DecidableEq

/-- Hybrid TLS 1.3 `ServerHello`: server nonce, PQ KEM ciphertext, and ephemeral DH share. -/
structure HybridServerHello (PQCT G R : Type) where
  /-- Server random nonce. -/
  serverRandom : R
  /-- Server post-quantum KEM ciphertext (`ct`). -/
  pqCT : PQCT
  /-- Server ephemeral traditional DH share `y • g`. -/
  tradShare : G
  deriving DecidableEq

/-- Hybrid TLS 1.3 server flight (`SH, EE, Cert, CV, Fin`). -/
structure HybridServerFlight (PQCT G R Aux Sig K : Type) where
  /-- Hybrid server hello. -/
  sh : HybridServerHello PQCT G R
  /-- `EncryptedExtensions` payload. -/
  ee : Aux
  /-- Server `Certificate` payload. -/
  cert : Aux
  /-- Server `CertificateVerify` signature. -/
  certVerify : Sig
  /-- Server `Finished` MAC tag. -/
  finished : K
  deriving DecidableEq

/-- Pre-`CertificateVerify` hybrid transcript `(CH, SH, EE, Cert)`. -/
structure HybridCVTranscript (PQPK PQCT G R Aux : Type) where
  /-- Hybrid client hello. -/
  ch : HybridClientHello PQPK G R
  /-- Hybrid server hello. -/
  sh : HybridServerHello PQCT G R
  /-- Encrypted extensions. -/
  ee : Aux
  /-- Server certificate. -/
  cert : Aux
  deriving DecidableEq

/-- Pre-`Finished` hybrid transcript `(CH, SH, EE, Cert, CV)`. -/
structure HybridFinTranscript (PQPK PQCT G R Aux Sig : Type) where
  /-- Prefix hashed into `CertificateVerify`. -/
  cv : HybridCVTranscript PQPK PQCT G R Aux
  /-- Server `CertificateVerify` signature. -/
  certVerify : Sig
  deriving DecidableEq

/-- Full 1-RTT hybrid transcript `(CH, SH, EE, Cert, CV, Fin)`. -/
structure HybridFullTranscript (PQPK PQCT G R Aux Sig K : Type) where
  /-- Prefix hashed into `Finished`. -/
  fin : HybridFinTranscript PQPK PQCT G R Aux Sig
  /-- Server `Finished` MAC tag. -/
  finished : K
  deriving DecidableEq

/-- Injective, 24-bit-length-bounded wire serializers for hybrid TLS 1.3 handshake fields. -/
structure HybridWireFormat (PQPK PQCT G R Aux Sig K : Type) where
  /-- Serialize hybrid `ClientHello` body bytes. -/
  encodeCH : HybridClientHello PQPK G R → List Byte
  /-- Serialize hybrid `ServerHello` body bytes. -/
  encodeSH : HybridServerHello PQCT G R → List Byte
  /-- Serialize `EncryptedExtensions` / `Certificate` body bytes. -/
  encodeAux : Aux → List Byte
  /-- Serialize `CertificateVerify` body bytes. -/
  encodeSig : Sig → List Byte
  /-- Serialize `Finished` body bytes. -/
  encodeTag : K → List Byte
  /-- Injectivity of `encodeCH`. -/
  encodeCH_injective : Function.Injective encodeCH
  /-- Injectivity of `encodeSH`. -/
  encodeSH_injective : Function.Injective encodeSH
  /-- Injectivity of `encodeAux`. -/
  encodeAux_injective : Function.Injective encodeAux
  /-- Injectivity of `encodeSig`. -/
  encodeSig_injective : Function.Injective encodeSig
  /-- Injectivity of `encodeTag`. -/
  encodeTag_injective : Function.Injective encodeTag
  /-- 24-bit TLS handshake payload bound for `ClientHello`. -/
  encodeCH_lt : ∀ ch, (encodeCH ch).length < 256 ^ 3
  /-- 24-bit TLS handshake payload bound for `ServerHello`. -/
  encodeSH_lt : ∀ sh, (encodeSH sh).length < 256 ^ 3
  /-- 24-bit TLS handshake payload bound for `Aux`. -/
  encodeAux_lt : ∀ a, (encodeAux a).length < 256 ^ 3
  /-- 24-bit TLS handshake payload bound for `CertificateVerify`. -/
  encodeSig_lt : ∀ s, (encodeSig s).length < 256 ^ 3
  /-- 24-bit TLS handshake payload bound for `Finished`. -/
  encodeTag_lt : ∀ k, (encodeTag k).length < 256 ^ 3

namespace HybridWireFormat

variable {PQPK PQCT G R Aux Sig K : Type} (W : HybridWireFormat PQPK PQCT G R Aux Sig K)

/-- RFC 8446 framed bytes of `CH ‖ SH`. -/
@[expose] def encodeHsTranscript (ch : HybridClientHello PQPK G R)
    (sh : HybridServerHello PQCT G R) : List Byte :=
  frameHandshakeMessageBytes .clientHello (W.encodeCH ch) ++
    frameHandshakeMessageBytes .serverHello (W.encodeSH sh)

/-- RFC 8446 framed bytes of `CH ‖ SH ‖ EE ‖ Cert`. -/
@[expose] def encodeCVTranscript (t : HybridCVTranscript PQPK PQCT G R Aux) : List Byte :=
  W.encodeHsTranscript t.ch t.sh ++
    frameHandshakeMessageBytes .encryptedExtensions (W.encodeAux t.ee) ++
    frameHandshakeMessageBytes .certificate (W.encodeAux t.cert)

/-- RFC 8446 framed bytes of `CH ‖ SH ‖ EE ‖ Cert ‖ CV`. -/
@[expose] def encodeFinTranscript (t : HybridFinTranscript PQPK PQCT G R Aux Sig) : List Byte :=
  W.encodeCVTranscript t.cv ++
    frameHandshakeMessageBytes .certificateVerify (W.encodeSig t.certVerify)

/-- RFC 8446 framed bytes of `CH ‖ SH ‖ EE ‖ Cert ‖ CV ‖ Fin`. -/
@[expose] def encodeFullTranscript (t : HybridFullTranscript PQPK PQCT G R Aux Sig K) :
    List Byte :=
  W.encodeFinTranscript t.fin ++
    frameHandshakeMessageBytes .finished (W.encodeTag t.finished)

private theorem encodeCVTranscript_append_inj {t₁ t₂ : HybridCVTranscript PQPK PQCT G R Aux}
    {r₁ r₂ : List Byte}
    (heq : W.encodeCVTranscript t₁ ++ r₁ = W.encodeCVTranscript t₂ ++ r₂) :
    t₁ = t₂ ∧ r₁ = r₂ := by
  simp only [encodeCVTranscript, encodeHsTranscript, List.append_assoc] at heq
  obtain ⟨_, hch, hr₁⟩ :=
    frameHandshakeMessageBytes_append_inj (W.encodeCH_lt _) (W.encodeCH_lt _) heq
  obtain ⟨_, hsh, hr₂⟩ :=
    frameHandshakeMessageBytes_append_inj (W.encodeSH_lt _) (W.encodeSH_lt _) hr₁
  obtain ⟨_, hee, hr₃⟩ :=
    frameHandshakeMessageBytes_append_inj (W.encodeAux_lt _) (W.encodeAux_lt _) hr₂
  obtain ⟨_, hcert, hr₄⟩ :=
    frameHandshakeMessageBytes_append_inj (W.encodeAux_lt _) (W.encodeAux_lt _) hr₃
  cases t₁
  cases t₂
  simp only [HybridCVTranscript.mk.injEq]
  exact ⟨⟨W.encodeCH_injective hch, W.encodeSH_injective hsh, W.encodeAux_injective hee,
    W.encodeAux_injective hcert⟩, hr₄⟩

/-- Framed `CH ‖ SH ‖ EE ‖ Cert` serialization is injective. -/
theorem encodeCVTranscript_injective : Function.Injective W.encodeCVTranscript := fun _ _ h =>
  (W.encodeCVTranscript_append_inj (r₁ := []) (r₂ := []) (by simpa using h)).1

/-- Framed `CH ‖ SH ‖ EE ‖ Cert ‖ CV` serialization is injective. -/
theorem encodeFinTranscript_injective : Function.Injective W.encodeFinTranscript := by
  intro t₁ t₂ h
  obtain ⟨hcv, hr⟩ := W.encodeCVTranscript_append_inj (by simpa only [encodeFinTranscript] using h)
  have hr' : frameHandshakeMessageBytes .certificateVerify (W.encodeSig t₁.certVerify) ++ [] =
      frameHandshakeMessageBytes .certificateVerify (W.encodeSig t₂.certVerify) ++ [] := by
    simpa only [List.append_nil] using hr
  obtain ⟨_, hsig, _⟩ := frameHandshakeMessageBytes_append_inj (W.encodeSig_lt _)
    (W.encodeSig_lt _) hr'
  cases t₁
  cases t₂
  exact congrArg₂ HybridFinTranscript.mk hcv (W.encodeSig_injective hsig)

end HybridWireFormat

/-- Complete fixed-parameter specification of the TLS 1.3 1-RTT PQ/T hybrid handshake combining
a typed KEM `pqKEM` with ephemeral DH over `G` through a Dual-PRF `extractHybrid` stage. -/
structure TLS13HybridScheme (PQPK PQSK PQCT PQSS G : Type) (q : ℕ)
    (R Aux K D PK SK Sig : Type) where
  /-- Negotiated RFC 10024 hybrid named group identifier. -/
  group : HybridNamedGroup
  /-- Post-quantum key-encapsulation mechanism (`ML-KEM`). -/
  pqKEM : KEM PQPK PQSK PQCT PQSS
  /-- Classical prime-order group generator `g`. -/
  g : G
  /-- Constant `Early Secret = HKDF-Extract(0, 0)`. -/
  earlySecret : K
  /-- Constant empty-transcript hash `H("")`. -/
  emptyHash : D
  /-- Hybrid `HKDF-Extract` stage combining `salt`, `ssPQ`, and classical DH element `ssTrad`
  (modeling `HKDF-Extract(salt, combineSharedSecret group ssPQ ssTrad)`). -/
  extractHybrid : K → PQSS → G → K
  /-- `Master Secret` extraction `HKDF-Extract(dHS, 0)`. -/
  extractZero : K → K
  /-- Domain-separated `HKDF-Expand-Label` keyed by secret, `TLS13Label`, and transcript digest. -/
  expand : K → TLS13Label → D → K
  /-- Transcript hash function `H`. -/
  hash : List Byte → D
  /-- Injective byte encoding of digests fed to `roleCertVerifyInput .server`. -/
  digestBytes : D → List Byte
  /-- Injectivity of `digestBytes`. -/
  digestBytes_injective : Function.Injective digestBytes
  /-- `Finished` MAC (`HMAC(finished_key, thFin)`). -/
  mac : K → D → K
  /-- Server long-term signature key generator. -/
  sigKeyGen : ProbComp (PK × SK)
  /-- Server long-term signing algorithm. -/
  sigSign : SK → List Byte → ProbComp Sig
  /-- Server long-term signature verification algorithm. -/
  sigVerify : PK → List Byte → Sig → Bool
  /-- Honest server `EncryptedExtensions` payload. -/
  serverEE : Aux
  /-- Honest server `Certificate` payload. -/
  serverCert : Aux
  /-- Wire-framing serializers. -/
  wire : HybridWireFormat PQPK PQCT G R Aux Sig K

namespace TLS13HybridScheme

section Core

variable {PQPK PQSK PQCT PQSS G R Aux K D PK SK Sig : Type} {q : ℕ}
  [AddCommGroup G] [Module (ZMod q) G]
  (S : TLS13HybridScheme PQPK PQSK PQCT PQSS G q R Aux K D PK SK Sig)

/-- `Derived Early Secret = HKDF-Expand-Label(earlySecret, "derived", H(""))`. -/
@[expose] def derivedEarly : K :=
  S.expand S.earlySecret .derived S.emptyHash

/-- Transcript hash `H(CH ‖ SH)`. -/
@[expose] def hsHash (ch : HybridClientHello PQPK G R) (sh : HybridServerHello PQCT G R) : D :=
  S.hash (S.wire.encodeHsTranscript ch sh)

/-- Transcript hash `H(CH ‖ SH ‖ EE ‖ Cert)`. -/
@[expose] def cvHash (t : HybridCVTranscript PQPK PQCT G R Aux) : D :=
  S.hash (S.wire.encodeCVTranscript t)

/-- Domain-separated server `CertificateVerify` signing message (`roleCertVerifyInput .server`). -/
@[expose] def cvSignMsg (t : HybridCVTranscript PQPK PQCT G R Aux) : List Byte :=
  roleCertVerifyInput .server (S.digestBytes (S.cvHash t))

/-- Transcript hash `H(CH ‖ SH ‖ EE ‖ Cert ‖ CV)`. -/
@[expose] def finHash (t : HybridFinTranscript PQPK PQCT G R Aux Sig) : D :=
  S.hash (S.wire.encodeFinTranscript t)

/-- Transcript hash `H(CH ‖ SH ‖ EE ‖ Cert ‖ CV ‖ Fin)`. -/
@[expose] def apHash (t : HybridFullTranscript PQPK PQCT G R Aux Sig K) : D :=
  S.hash (S.wire.encodeFullTranscript t)

/-- Derive the full multi-stage `TLS13KeySchedule` from `(ssPQ, dh, thHs, thAp)`. -/
@[expose] def deriveKeySchedule (ssPQ : PQSS) (dh : G) (thHs thAp : D) : TLS13KeySchedule K :=
  let hs := S.extractHybrid S.derivedEarly ssPQ dh
  let cHTS := S.expand hs .cHsTraffic thHs
  let sHTS := S.expand hs .sHsTraffic thHs
  let fk := S.expand sHTS .finished S.emptyHash
  let dHS := S.expand hs .derived S.emptyHash
  let ms := S.extractZero dHS
  let cATS := S.expand ms .cApTraffic thAp
  let sATS := S.expand ms .sApTraffic thAp
  ⟨S.earlySecret, S.derivedEarly, hs, cHTS, sHTS, fk, dHS, ms, cATS, sATS⟩

/-- Honest hybrid client `ClientHello = ⟨rC, pqPK, x • g⟩`. -/
@[expose] def clientInit (rC : R) (pqPK : PQPK) (x : ZMod q) : HybridClientHello PQPK G R :=
  ⟨rC, pqPK, x • S.g⟩

/-- Honest hybrid server 1-RTT response: encapsulates under `ch.pqPK`, computes `y • ch.tradShare`,
signs `CertificateVerify`, computes `Finished`, and returns `(flight, transcript, keySchedule)`. -/
@[expose] def serverRespond (sk : SK) (rS : R) (y : ZMod q) (ch : HybridClientHello PQPK G R) :
    ProbComp (HybridServerFlight PQCT G R Aux Sig K ×
      HybridFullTranscript PQPK PQCT G R Aux Sig K × TLS13KeySchedule K) := do
  let enc ← S.pqKEM.encaps ch.pqPK
  let sh : HybridServerHello PQCT G R := ⟨rS, enc.1, y • S.g⟩
  let dh := y • ch.tradShare
  let thHs := S.hsHash ch sh
  let tCV : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
  let sig ← S.sigSign sk (S.cvSignMsg tCV)
  let tFin : HybridFinTranscript PQPK PQCT G R Aux Sig := ⟨tCV, sig⟩
  let hs := S.extractHybrid S.derivedEarly enc.2 dh
  let sHTS := S.expand hs .sHsTraffic thHs
  let fk := S.expand sHTS .finished S.emptyHash
  let fin := S.mac fk (S.finHash tFin)
  let tFull : HybridFullTranscript PQPK PQCT G R Aux Sig K := ⟨tFin, fin⟩
  let ks := S.deriveKeySchedule enc.2 dh thHs (S.apHash tFull)
  return (⟨sh, S.serverEE, S.serverCert, sig, fin⟩, tFull, ks)

/-- Honest hybrid client verification and key derivation upon receiving `flight`. Returns `none`
if PQ decapsulation, `CertificateVerify`, or `Finished` fails. -/
@[expose] def clientFinish [DecidableEq K] (pk : PK) (pqSK : PQSK) (x : ZMod q)
    (ch : HybridClientHello PQPK G R) (flight : HybridServerFlight PQCT G R Aux Sig K) :
    Option (HybridFullTranscript PQPK PQCT G R Aux Sig K × TLS13KeySchedule K) :=
  match S.pqKEM.decaps pqSK flight.sh.pqCT with
  | none => none
  | some ssPQ =>
    let tCV : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch, flight.sh, flight.ee, flight.cert⟩
    let tFin : HybridFinTranscript PQPK PQCT G R Aux Sig := ⟨tCV, flight.certVerify⟩
    let tFull : HybridFullTranscript PQPK PQCT G R Aux Sig K := ⟨tFin, flight.finished⟩
    let dh := x • flight.sh.tradShare
    let thHs := S.hsHash ch flight.sh
    let ks := S.deriveKeySchedule ssPQ dh thHs (S.apHash tFull)
    if S.sigVerify pk (S.cvSignMsg tCV) flight.certVerify &&
        decide (flight.finished = S.mac ks.serverFinishedKey (S.finHash tFin)) then
      some (tFull, ks)
    else
      none

/-- Signature verification completeness for `S`. -/
@[expose] def SigCorrect : Prop :=
  ∀ keys ∈ (ProbComp.eval S.sigKeyGen).support, ∀ msg,
    ∀ sig ∈ (ProbComp.eval (S.sigSign keys.2 msg)).support, S.sigVerify keys.1 msg sig = true

/-- Honest 1-RTT hybrid execution outcome. -/
structure HonestRunOutcome (PQPK PQCT G R Aux Sig K : Type) where
  /-- Server full transcript. -/
  serverTranscript : HybridFullTranscript PQPK PQCT G R Aux Sig K
  /-- Server multi-stage key schedule. -/
  serverKeys : TLS13KeySchedule K
  /-- Client acceptance output (`none` on verification failure). -/
  clientOutput : Option (HybridFullTranscript PQPK PQCT G R Aux Sig K × TLS13KeySchedule K)

/-- Complete honest 1-RTT PQ/T hybrid execution of `S`. -/
@[expose] noncomputable def honestRun [NeZero q] [Fintype R] [Nonempty R] [DecidableEq K] :
    ProbComp (HonestRunOutcome PQPK PQCT G R Aux Sig K) := do
  let (pk, sk) ← S.sigKeyGen
  let (pqPK, pqSK) ← S.pqKEM.keyGen
  let x ← $ᵗ ZMod q
  let y ← $ᵗ ZMod q
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC pqPK x
  let (flight, tS, ksS) ← S.serverRespond sk rS y ch
  return ⟨tS, ksS, S.clientFinish pk pqSK x ch flight⟩

/-- **Exact honest-run agreement (`tls13Hybrid_honest_agreement`)**: under signature and PQ KEM
completeness, every supported honest execution causes client and server to accept with identical
full transcript and `TLS13KeySchedule`. -/
theorem tls13Hybrid_honest_agreement [NeZero q] [Fintype R] [Nonempty R] [DecidableEq K]
    (hSig : S.SigCorrect) (hPQ : S.pqKEM.Correct) :
    ∀ out ∈ (ProbComp.eval S.honestRun).support,
      out.clientOutput = some (out.serverTranscript, out.serverKeys) := by
  intro out hout
  unfold honestRun at hout
  supp_cases hout with ⟨keys, hkeys, pqKeys, hpqKeys, x, y, rC, rS, sr, hsr, rfl⟩
  unfold serverRespond at hsr
  supp_cases hsr with ⟨enc, henc, sig, hsig, rfl⟩
  dsimp only [clientFinish, clientInit]
  have hdec : S.pqKEM.decaps pqKeys.2 enc.1 = some enc.2 := hPQ pqKeys hpqKeys enc henc
  have hdh : x • (y • S.g) = y • (x • S.g) := by rw [smul_smul, smul_smul, mul_comm]
  have hver : S.sigVerify keys.1 (S.cvSignMsg ⟨⟨rC, pqKeys.1, x • S.g⟩, ⟨rS, enc.1, y • S.g⟩,
      S.serverEE, S.serverCert⟩) sig = true := hSig keys hkeys _ sig hsig
  simp only [hdec, hdh, hver, deriveKeySchedule, Bool.true_and, decide_true, ↓reduceIte]

/-- **ML-KEM integration hook (`tls13Hybrid_mlkemTransform_honest_agreement`)**: instantiating
`S.pqKEM` with FIPS 203 `mlkemTransformKEM` yields exact honest-run agreement whenever the
underlying explicit-coin PKE decrypts every supported derived encryption. -/
theorem tls13Hybrid_mlkemTransform_honest_agreement
    {M Coins Hk Z : Type} [NeZero q] [Fintype R] [Nonempty R] [DecidableEq K] [DecidableEq PQCT]
    (pke : ExplicitCoinPKE PQPK PQSK M Coins PQCT)
    (sampleMsg : ProbComp M) (sampleSeed : ProbComp Z)
    (GMap : M × Hk → PQSS × Coins) (HMap : PQPK → Hk) (JMap : Z × PQCT → PQSS)
    (S' : TLS13HybridScheme PQPK (Protocols.MLKEMTransform.DecapsKey PQPK PQSK Hk Z) PQCT PQSS
      G q R Aux K D PK SK Sig)
    (hKem : S'.pqKEM = mlkemTransformKEM pke sampleMsg sampleSeed GMap HMap JMap)
    (hSig : S'.SigCorrect)
    (hpke : ∀ keys ∈ (ProbComp.eval pke.keyGen).support,
      ∀ m ∈ (ProbComp.eval sampleMsg).support,
        pke.dec keys.2 (pke.encDet keys.1 m (GMap (m, HMap keys.1)).2) = some m) :
    ∀ out ∈ (ProbComp.eval S'.honestRun).support,
      out.clientOutput = some (out.serverTranscript, out.serverKeys) :=
  S'.tls13Hybrid_honest_agreement hSig
    (hKem ▸ mlkemTransformKEM_correct pke sampleMsg sampleSeed GMap HMap JMap hpke)

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- **Deterministic hybrid transcript-binding dichotomy**: distinct accepting transcripts sharing
`serverHandshakeTrafficSecret` yield either a `S.hash` collision on distinct framed `T_fin` bytes
or a valid `Finished` MAC on a distinct digest. -/
theorem tls13Hybrid_transcriptBinding_dichotomy
    {tC tS : HybridFullTranscript PQPK PQCT G R Aux Sig K} {sHTS : K}
    (hfinC : tC.finished = S.mac (S.expand sHTS .finished S.emptyHash) (S.finHash tC.fin))
    (hfinS : tS.finished = S.mac (S.expand sHTS .finished S.emptyHash) (S.finHash tS.fin))
    (hne : tC ≠ tS) :
    (S.wire.encodeFinTranscript tC.fin ≠ S.wire.encodeFinTranscript tS.fin ∧
      S.hash (S.wire.encodeFinTranscript tC.fin) = S.hash (S.wire.encodeFinTranscript tS.fin)) ∨
    (S.finHash tC.fin ≠ S.finHash tS.fin ∧
      tC.finished = S.mac (S.expand sHTS .finished S.emptyHash) (S.finHash tC.fin)) := by
  have hfinNe : tC.fin ≠ tS.fin := by
    intro hEq
    apply hne
    cases tC
    cases tS
    dsimp only at hEq hfinC hfinS
    subst hEq
    rw [hfinC, hfinS]
  by_cases hHash : S.finHash tC.fin = S.finHash tS.fin
  · exact Or.inl ⟨fun he => hfinNe (S.wire.encodeFinTranscript_injective he), hHash⟩
  · exact Or.inr ⟨hHash, hfinC⟩

end Core

/-! ### 2. Active Adversaries, Experiments, and Explicit Dual-PRF Reductions -/

/-- Two-phase active MITM adversary against a 1-RTT PQ/T hybrid TLS 1.3 handshake. -/
structure HybridMitm (PQPK PQCT G R Aux Sig K PK St₁ St₂ : Type) where
  /-- Given server public key and honest `ClientHello`, deliver `CH'` to server and save `St₁`. -/
  phase1 : PK → HybridClientHello PQPK G R → ProbComp (HybridClientHello PQPK G R × St₁)
  /-- Given `St₁` and honest server flight, deliver candidate `flightC` to client and save `St₂`. -/
  phase2 : St₁ → HybridServerFlight PQCT G R Aux Sig K →
    ProbComp (HybridServerFlight PQCT G R Aux Sig K × St₂)

/-- Active forward-secrecy adversary extending `HybridMitm` with a post-handshake distinguisher
receiving the compromised long-term server signing key `sk` and optional challenge traffic keys. -/
structure HybridFSAdversary (PQPK PQCT G R Aux Sig K PK SK St₁ St₂ : Type)
    extends HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂ where
  /-- Post-handshake distinguisher receiving compromised `sk` and challenge `(cATS, sATS)`. -/
  phase3 : St₂ → SK → Option (K × K) → ProbComp Bool

/-- Post-handshake continuation context once `CH' = CH` and `T_cv_C = T_cv_S` match. -/
structure HybridMatchedInput (PQPK PQCT G R Aux Sig K SK St₂ : Type) where
  /-- Adversary state after `phase2`. -/
  state : St₂
  /-- Compromised server long-term signing key. -/
  sk : SK
  /-- Server full transcript. -/
  serverTranscript : HybridFullTranscript PQPK PQCT G R Aux Sig K
  /-- Client full transcript. -/
  clientTranscript : HybridFullTranscript PQPK PQCT G R Aux Sig K
  /-- Client `CertificateVerify` verification result. -/
  sigValid : Bool
  /-- Shared handshake `serverFinishedKey`. -/
  finishedKey : K
  /-- Shared `derivedHandshake` secret feeding `masterSecret`. -/
  derivedHandshake : K

/-- Saved state between the `choose` and `guess` stages of `oneTimeForgeExperiment` for
hybrid `Finished` MAC unforgeability. -/
structure HybridBindMACState (PQPK PQCT G R Sig St₁ : Type) where
  /-- Honest hybrid `ClientHello`. -/
  ch : HybridClientHello PQPK G R
  /-- Honest hybrid `ServerHello`. -/
  sh : HybridServerHello PQCT G R
  /-- Server `CertificateVerify` signature. -/
  sig : Sig
  /-- Adversary state from `phase1`. -/
  st₁ : St₁

section SecurityDefs

variable {PQPK PQSK PQCT PQSS G R Aux K D PK SK Sig St₁ St₂ : Type}
  {q : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [DecidableEq K]
  [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R]
  [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D]
  (S : TLS13HybridScheme PQPK PQSK PQCT PQSS G q R Aux K D PK SK Sig)

/-- Collision-finding experiment for `S.hash`. -/
@[expose] def hybridCollisionExperiment (finder : ProbComp (List Byte × List Byte)) :
    Experiment := do
  let pair ← finder
  return decide (pair.1 ≠ pair.2 ∧ S.hash pair.1 = S.hash pair.2)

/-- Active 1-RTT PQ/T Hybrid Forward Secrecy experiment (`ideal = false`: real application
traffic secrets; `ideal = true`: independent uniform keys). Reveals `sk` post-handshake. -/
@[expose] noncomputable def tls13HybridFSExperiment
    (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂) (ideal : Bool) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let (pqPK, pqSK) ← S.pqKEM.keyGen
  let x ← $ᵗ ZMod q
  let y ← $ᵗ ZMod q
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC pqPK x
  let (ch', st₁) ← A.phase1 pk ch
  let (flightS, _, _) ← S.serverRespond sk rS y ch'
  let (flightC, st₂) ← A.phase2 st₁ flightS
  match S.clientFinish pk pqSK x ch flightC with
  | none => A.phase3 st₂ sk none
  | some (_, ksC) =>
    if ideal then
      let kc ← $ᵗ K
      let ks ← $ᵗ K
      A.phase3 st₂ sk (some (kc, ks))
    else
      A.phase3 st₂ sk (some (ksC.clientAppTrafficSecret, ksC.serverAppTrafficSecret))

/-- Active hybrid transcript-binding break experiment: wins when the honest client accepts on a
full transcript distinct from the honest server's full transcript. -/
@[expose] noncomputable def tls13HybridTranscriptBindingExperiment
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let (pqPK, pqSK) ← S.pqKEM.keyGen
  let x ← $ᵗ ZMod q
  let y ← $ᵗ ZMod q
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC pqPK x
  let (ch', st₁) ← M.phase1 pk ch
  let (flightS, tS, _) ← S.serverRespond sk rS y ch'
  let (flightC, _) ← M.phase2 st₁ flightS
  match S.clientFinish pk pqSK x ch flightC with
  | none => return false
  | some (tC, _) => return decide (tC ≠ tS)

/-- Shared post-handshake continuation for Forward Secrecy (real application keys). -/
-- negative-witness: exempt (internal reduction continuation returning Experiment, not a game)
@[expose] def hybridFSCont (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂)
    (inp : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂) : Experiment :=
  if inp.sigValid &&
      decide (inp.clientTranscript.finished =
        S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)) then
    let ms := S.extractZero inp.derivedHandshake
    let thAp := S.apHash inp.clientTranscript
    A.phase3 inp.state inp.sk (some (S.expand ms .cApTraffic thAp, S.expand ms .sApTraffic thAp))
  else
    A.phase3 inp.state inp.sk none

/-- Shared post-handshake continuation for Forward Secrecy (ideal uniform application keys). -/
-- negative-witness: exempt (internal reduction continuation returning Experiment, not a game)
@[expose] noncomputable def hybridFSIdealCont
    (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂)
    (inp : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂) : Experiment :=
  if inp.sigValid &&
      decide (inp.clientTranscript.finished =
        S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)) then
    do
      let kc ← $ᵗ K
      let ks ← $ᵗ K
      A.phase3 inp.state inp.sk (some (kc, ks))
  else
    A.phase3 inp.state inp.sk none

/-- Shared post-handshake continuation for transcript-binding `Finished` MAC forgery. -/
-- negative-witness: exempt (internal reduction continuation returning Experiment, not a game)
@[expose] def hybridBindCont (inp : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂) :
    Experiment :=
  pure (inp.sigValid &&
    decide (S.finHash inp.clientTranscript.fin ≠ S.finHash inp.serverTranscript.fin) &&
    decide (inp.clientTranscript.finished =
      S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)))

/-- **1-time EUF-CMA signature reduction**: runs `M` against one signing oracle query using
exponent sampler `sampleExp`. -/
@[expose] noncomputable def hybridToSigForger (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) (pk : PK) :
    ProbOracleComp (fun _ : List Byte => Sig) (List Byte × Sig) := do
  let pqKeys ← ProbOracleComp.sample S.pqKEM.keyGen
  let x ← ProbOracleComp.sample sampleExp
  let y ← ProbOracleComp.sample sampleExp
  let rC ← ProbOracleComp.sample ($ᵗ R)
  let rS ← ProbOracleComp.sample ($ᵗ R)
  let ch := S.clientInit rC pqKeys.1 x
  let (ch', st₁) ← ProbOracleComp.sample (M.phase1 pk ch)
  let enc ← ProbOracleComp.sample (S.pqKEM.encaps ch'.pqPK)
  let sh : HybridServerHello PQCT G R := ⟨rS, enc.1, y • S.g⟩
  let tCV_S : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch', sh, S.serverEE, S.serverCert⟩
  let sig ← ProbOracleComp.query (S.cvSignMsg tCV_S)
  let tFin_S : HybridFinTranscript PQPK PQCT G R Aux Sig := ⟨tCV_S, sig⟩
  let hs := S.extractHybrid S.derivedEarly enc.2 (y • ch'.tradShare)
  let sHTS := S.expand hs .sHsTraffic (S.hsHash ch' sh)
  let fk := S.expand sHTS .finished S.emptyHash
  let fin := S.mac fk (S.finHash tFin_S)
  let (flightC, _) ← ProbOracleComp.sample
    (M.phase2 st₁ ⟨sh, S.serverEE, S.serverCert, sig, fin⟩)
  return (S.cvSignMsg ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩, flightC.certVerify)

/-- **CRHF collision finder for `T_cv`**: runs `M` with `sampleExp` and outputs
`(encodeCV T_cv_C, encodeCV T_cv_S)`. -/
@[expose] noncomputable def hybridToCVCRHF (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    ProbComp (List Byte × List Byte) := do
  let (pk, sk) ← S.sigKeyGen
  let pqKeys ← S.pqKEM.keyGen
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC pqKeys.1 x
  let (ch', st₁) ← M.phase1 pk ch
  let (flightS, tS, _) ← S.serverRespond sk rS y ch'
  let (flightC, _) ← M.phase2 st₁ flightS
  let tCV_C : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
  return (S.wire.encodeCVTranscript tCV_C, S.wire.encodeCVTranscript tS.fin.cv)

/-- **Unified CRHF collision finder for transcript binding**. -/
@[expose] noncomputable def hybridToBindCRHF (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    ProbComp (List Byte × List Byte) := do
  let (pk, sk) ← S.sigKeyGen
  let pqKeys ← S.pqKEM.keyGen
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC pqKeys.1 x
  let (ch', st₁) ← M.phase1 pk ch
  let (flightS, tS, _) ← S.serverRespond sk rS y ch'
  let (flightC, _) ← M.phase2 st₁ flightS
  let tCV_C : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
  let tFin_C : HybridFinTranscript PQPK PQCT G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
  if tCV_C ≠ tS.fin.cv then
    return (S.wire.encodeCVTranscript tCV_C, S.wire.encodeCVTranscript tS.fin.cv)
  else
    return (S.wire.encodeFinTranscript tFin_C, S.wire.encodeFinTranscript tS.fin)

/-- Common matched-transcript prefix parameterized by `(pqPK, pqCT, X, Y, fk, dHS)`. Returns
`none` whenever `ch' ≠ ch` or `tCV_C ≠ tCV_S`, and `some inp` otherwise. -/
@[expose] def hybridRunMatchedInput (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (pk : PK) (sk : SK) (rC rS : R) (pqPK : PQPK) (pqCT : PQCT) (X Y : G) (fk dHS : K) :
    ProbComp (Option (HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂)) := do
  let ch : HybridClientHello PQPK G R := ⟨rC, pqPK, X⟩
  let (ch', st₁) ← M.phase1 pk ch
  if ch' ≠ ch then
    return none
  else
    let sh : HybridServerHello PQCT G R := ⟨rS, pqCT, Y⟩
    let tCV_S : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
    let sig ← S.sigSign sk (S.cvSignMsg tCV_S)
    let tFin_S : HybridFinTranscript PQPK PQCT G R Aux Sig := ⟨tCV_S, sig⟩
    let fin := S.mac fk (S.finHash tFin_S)
    let tFull_S : HybridFullTranscript PQPK PQCT G R Aux Sig K := ⟨tFin_S, fin⟩
    let (flightC, st₂) ← M.phase2 st₁ ⟨sh, S.serverEE, S.serverCert, sig, fin⟩
    let tCV_C : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
    if tCV_C ≠ tCV_S then
      return none
    else
      let tFin_C : HybridFinTranscript PQPK PQCT G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
      let tFull_C : HybridFullTranscript PQPK PQCT G R Aux Sig K := ⟨tFin_C, flightC.finished⟩
      let sigOk := S.sigVerify pk (S.cvSignMsg tCV_C) flightC.certVerify
      return some ⟨st₂, sk, tFull_S, tFull_C, sigOk, fk, dHS⟩

/-- Common matched-transcript runner parameterized by `(pqPK, pqCT, X, Y, fk, dHS)` and `cont`. -/
@[expose] def hybridRunMatchedStage (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment)
    (pk : PK) (sk : SK) (rC rS : R) (pqPK : PQPK) (pqCT : PQCT) (X Y : G) (fk dHS : K) :
    Experiment := do
  match ← hybridRunMatchedInput S M pk sk rC rS pqPK pqCT X Y fk dHS with
  | none => return false
  | some inp => cont inp

/-- **PQ-leg KEM IND-CPA reduction (`hybridToPQKEM`)**: embeds a `KEM.Challenge PQPK PQCT PQSS`
into `(CH.pqPK, SH.pqCT, ssPQ)` while sampling classical DH scalars locally via `sampleExp`. -/
-- negative-witness: exempt (explicit KEM IND-CPA reduction adversary, not a security game)
@[expose] noncomputable def hybridToPQKEM (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment)
    (chal : KEM.Challenge PQPK PQCT PQSS) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let X := x • S.g
  let Y := y • S.g
  let hs := S.extractHybrid S.derivedEarly chal.key ((x * y) • S.g)
  let thHs := S.hsHash ⟨rC, chal.pk, X⟩ ⟨rS, chal.ct, Y⟩
  let sHTS := S.expand hs .sHsTraffic thHs
  hybridRunMatchedStage S M cont pk sk rC rS chal.pk chal.ct X Y
    (S.expand sHTS .finished S.emptyHash) (S.expand hs .derived S.emptyHash)

/-- **PQ-leg Left-Slot Dual-PRF reduction (`hybridToDualPRFLeft`)**: queries the left-keyed
`extractHybrid derivedEarly` oracle once at `ssTrad = (x * y) • S.g` while sampling `pqKEM`
public parameters locally. -/
@[expose] noncomputable def hybridToDualPRFLeft (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment) :
    ProbOracleComp (fun _ : G => K) Bool := do
  let (pk, sk) ← ProbOracleComp.sample S.sigKeyGen
  let pqKeys ← ProbOracleComp.sample S.pqKEM.keyGen
  let enc ← ProbOracleComp.sample (S.pqKEM.encaps pqKeys.1)
  let x ← ProbOracleComp.sample sampleExp
  let y ← ProbOracleComp.sample sampleExp
  let rC ← ProbOracleComp.sample ($ᵗ R)
  let rS ← ProbOracleComp.sample ($ᵗ R)
  let X := x • S.g
  let Y := y • S.g
  let hs ← ProbOracleComp.query ((x * y) • S.g)
  let thHs := S.hsHash ⟨rC, pqKeys.1, X⟩ ⟨rS, enc.1, Y⟩
  let sHTS := S.expand hs .sHsTraffic thHs
  ProbOracleComp.sample (hybridRunMatchedStage S M cont pk sk rC rS pqKeys.1 enc.1 X Y
    (S.expand sHTS .finished S.emptyHash) (S.expand hs .derived S.emptyHash))

/-- **Classical-leg DDH reduction (`hybridToDDH`)**: embeds `(X, Y, Z)` into classical shares and
DH secret while running `S.pqKEM.keyGen` and `S.pqKEM.encaps` locally. -/
-- negative-witness: exempt (explicit DDH reduction adversary, not a security game)
@[expose] noncomputable def hybridToDDH (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment)
    (X Y Z : G) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let pqKeys ← S.pqKEM.keyGen
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let enc ← S.pqKEM.encaps pqKeys.1
  let hs := S.extractHybrid S.derivedEarly enc.2 Z
  let thHs := S.hsHash ⟨rC, pqKeys.1, X⟩ ⟨rS, enc.1, Y⟩
  let sHTS := S.expand hs .sHsTraffic thHs
  hybridRunMatchedStage S M cont pk sk rC rS pqKeys.1 enc.1 X Y
    (S.expand sHTS .finished S.emptyHash) (S.expand hs .derived S.emptyHash)

/-- **Classical-leg Right-Slot Dual-PRF reduction (`hybridToDualPRFRight`)**: queries the
right-keyed `Function.swap (extractHybrid derivedEarly)` oracle once at `ssPQ = enc.2` while
sampling `x, y ← sampleExp`. -/
@[expose] noncomputable def hybridToDualPRFRight (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment) :
    ProbOracleComp (fun _ : PQSS => K) Bool := do
  let (pk, sk) ← ProbOracleComp.sample S.sigKeyGen
  let pqKeys ← ProbOracleComp.sample S.pqKEM.keyGen
  let enc ← ProbOracleComp.sample (S.pqKEM.encaps pqKeys.1)
  let x ← ProbOracleComp.sample sampleExp
  let y ← ProbOracleComp.sample sampleExp
  let rC ← ProbOracleComp.sample ($ᵗ R)
  let rS ← ProbOracleComp.sample ($ᵗ R)
  let X := x • S.g
  let Y := y • S.g
  let hs ← ProbOracleComp.query enc.2
  let thHs := S.hsHash ⟨rC, pqKeys.1, X⟩ ⟨rS, enc.1, Y⟩
  let sHTS := S.expand hs .sHsTraffic thHs
  ProbOracleComp.sample (hybridRunMatchedStage S M cont pk sk rC rS pqKeys.1 enc.1 X Y
    (S.expand sHTS .finished S.emptyHash) (S.expand hs .derived S.emptyHash))

/-- **HKDF-Expand (`handshakeSecret` stage) PRF reduction**: queries `expand` on the two distinct
labels `(.sHsTraffic, thHs)` and `(.derived, emptyHash)`. -/
@[expose] noncomputable def hybridToHsExpandPRF (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment) :
    ProbOracleComp (fun _ : TLS13Label × D => K) Bool := do
  let (pk, sk) ← ProbOracleComp.sample S.sigKeyGen
  let pqKeys ← ProbOracleComp.sample S.pqKEM.keyGen
  let enc ← ProbOracleComp.sample (S.pqKEM.encaps pqKeys.1)
  let x ← ProbOracleComp.sample sampleExp
  let y ← ProbOracleComp.sample sampleExp
  let rC ← ProbOracleComp.sample ($ᵗ R)
  let rS ← ProbOracleComp.sample ($ᵗ R)
  let X := x • S.g
  let Y := y • S.g
  let thHs := S.hsHash ⟨rC, pqKeys.1, X⟩ ⟨rS, enc.1, Y⟩
  let sHTS ← ProbOracleComp.query (TLS13Label.sHsTraffic, thHs)
  let dHS ← ProbOracleComp.query (TLS13Label.derived, S.emptyHash)
  ProbOracleComp.sample (hybridRunMatchedStage S M cont pk sk rC rS pqKeys.1 enc.1 X Y
    (S.expand sHTS .finished S.emptyHash) dHS)

/-- **HKDF-Extract (`masterSecret` stage) KDF reduction** for hybrid Forward Secrecy. -/
-- negative-witness: exempt (explicit KDF reduction adversary, not a security game)
@[expose] noncomputable def hybridFSToMsExtractKDF (sampleExp : ProbComp (ZMod q))
    (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂) (ms : K) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let pqKeys ← S.pqKEM.keyGen
  let enc ← S.pqKEM.encaps pqKeys.1
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let sHTS ← $ᵗ K
  hybridRunMatchedStage S A.toHybridMitm
    (fun inp =>
      if inp.sigValid &&
          decide (inp.clientTranscript.finished =
            S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)) then
        let thAp := S.apHash inp.clientTranscript
        A.phase3 inp.state inp.sk
          (some (S.expand ms .cApTraffic thAp, S.expand ms .sApTraffic thAp))
      else
        A.phase3 inp.state inp.sk none)
    pk sk rC rS pqKeys.1 enc.1 (x • S.g) (y • S.g)
    (S.expand sHTS .finished S.emptyHash) S.earlySecret

/-- **HKDF-Expand (`masterSecret` stage) PRF reduction** for hybrid Forward Secrecy. -/
@[expose] noncomputable def hybridFSToApExpandPRF (sampleExp : ProbComp (ZMod q))
    (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂) :
    ProbOracleComp (fun _ : TLS13Label × D => K) Bool := do
  let (pk, sk) ← ProbOracleComp.sample S.sigKeyGen
  let pqKeys ← ProbOracleComp.sample S.pqKEM.keyGen
  let enc ← ProbOracleComp.sample (S.pqKEM.encaps pqKeys.1)
  let x ← ProbOracleComp.sample sampleExp
  let y ← ProbOracleComp.sample sampleExp
  let rC ← ProbOracleComp.sample ($ᵗ R)
  let rS ← ProbOracleComp.sample ($ᵗ R)
  let sHTS ← ProbOracleComp.sample ($ᵗ K)
  let fk := S.expand sHTS .finished S.emptyHash
  match ← ProbOracleComp.sample (hybridRunMatchedInput S A.toHybridMitm pk sk rC rS
      pqKeys.1 enc.1 (x • S.g) (y • S.g) fk S.earlySecret) with
  | none => return false
  | some inp =>
    if inp.sigValid &&
        decide (inp.clientTranscript.finished =
          S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)) then
      let thAp := S.apHash inp.clientTranscript
      let kc ← ProbOracleComp.query (TLS13Label.cApTraffic, thAp)
      let ks ← ProbOracleComp.query (TLS13Label.sApTraffic, thAp)
      ProbOracleComp.sample (A.phase3 inp.state inp.sk (some (kc, ks)))
    else
      ProbOracleComp.sample (A.phase3 inp.state inp.sk none)

/-- **HKDF-Expand (`serverFinishedKey`) KDF reduction** for hybrid transcript binding. -/
-- negative-witness: exempt (explicit KDF reduction adversary, not a security game)
@[expose] noncomputable def hybridBindToFkKDF (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) (fk : K) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let pqKeys ← S.pqKEM.keyGen
  let enc ← S.pqKEM.encaps pqKeys.1
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  hybridRunMatchedStage S M (hybridBindCont S) pk sk rC rS pqKeys.1 enc.1
    (x • S.g) (y • S.g) fk S.earlySecret

/-- **One-time `Finished` MAC reduction (choose stage)** for hybrid transcript binding. -/
@[expose] noncomputable def hybridBindToMACChoose (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    ProbComp (D × HybridBindMACState PQPK PQCT G R Sig St₁) := do
  let (pk, sk) ← S.sigKeyGen
  let pqKeys ← S.pqKEM.keyGen
  let enc ← S.pqKEM.encaps pqKeys.1
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch : HybridClientHello PQPK G R := ⟨rC, pqKeys.1, x • S.g⟩
  let (_, st₁) ← M.phase1 pk ch
  let sh : HybridServerHello PQCT G R := ⟨rS, enc.1, y • S.g⟩
  let tCV_S : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
  let sig ← S.sigSign sk (S.cvSignMsg tCV_S)
  return (S.finHash ⟨tCV_S, sig⟩, ⟨ch, sh, sig, st₁⟩)

/-- **One-time `Finished` MAC reduction (guess stage)** for hybrid transcript binding. -/
@[expose] def hybridBindToMACGuess (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (st : HybridBindMACState PQPK PQCT G R Sig St₁) (fin : K) : ProbComp (D × K) := do
  let (flightC, _) ← M.phase2 st.st₁ ⟨st.sh, S.serverEE, S.serverCert, st.sig, fin⟩
  let tCV_C : HybridCVTranscript PQPK PQCT G R Aux := ⟨st.ch, flightC.sh, flightC.ee, flightC.cert⟩
  return (S.finHash ⟨tCV_C, flightC.certVerify⟩, flightC.finished)

end SecurityDefs

/-! ### 3. Modular Game-Hop Helpers and Headline Dual-PRF Reductions -/

section SecurityProofs

open scoped ENNReal

private theorem advantage_bind_split_bad {α : Type*} (μ : PMF α) (bad good : α → Bool)
    (f g : α → Game) (hagree : ∀ a, bad a = false → good a = false → f a = g a) :
    Game.advantage (μ.bind f) (μ.bind g) ≤
      Game.succProbability (μ.bind fun a => PMF.pure (bad a)) +
        Game.advantage (μ.bind fun a => if good a then f a else PMF.pure false)
          (μ.bind fun a => if good a then g a else PMF.pure false) := by
  let m : α → Game := fun a => if good a then f a else g a
  refine (Game.advantage_triangle (μ.bind f) (μ.bind m) (μ.bind g)).trans (add_le_add ?_ ?_)
  · exact Game.advantage_bind_le_succProbability_bind μ f m (fun a => PMF.pure (bad a)) fun a => by
      cases hg : good a
      · cases hb : bad a
        · simp [m, hg, hagree a hb hg]
        · simp only [m, hg, Bool.false_eq_true, ↓reduceIte, PMF.pure_apply_self]
          exact ⟨(PMF.coe_le_one _ _).trans le_add_self, (PMF.coe_le_one _ _).trans le_add_self⟩
      · simp [m, hg]
  · refine le_of_eq (by
      simpa only [one_mul] using Game.advantage_eq_mul_of_sub_eq (c := 1) <|
        Game.succProbability_bind_gap μ m g (fun a => if good a then f a else PMF.pure false)
          (fun a => if good a then g a else PMF.pure false) 1 fun a _ => by
            cases hg : good a <;> simp [m, hg])

/-- A single query to a finite ideal PRF returns one uniform draw from `R`. -/
private theorem eval_prfIdeal_one {Dom Out : Type} [Fintype Dom] [DecidableEq Dom]
    [Fintype Out] [Nonempty Out] (q₀ : Dom) (cont : Out → ProbComp Bool) :
    (PMF.uniformOfFintype (Dom → Out)).bind (fun f => ProbComp.eval (cont (f q₀))) =
      (PMF.uniformOfFintype Out).bind fun v => ProbComp.eval (cont v) := by
  have h := PRF.eval_idealExperiment_eq_runWith_memoize ((do
    let v ← ProbOracleComp.query q₀
    ProbOracleComp.sample (cont v)) : ProbOracleComp (fun _ : Dom => Out) Bool)
  simpa only [PRF.idealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_sample,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample,
    memoize, List.lookup, pmf_norm, show (fun x : Bool => x) = id from rfl, PMF.map_id] using h

/-- Two distinct queries to a finite ideal PRF return two independent uniform draws from `Out`. -/
private theorem eval_prfIdeal_two {Dom Out : Type} [Fintype Dom] [DecidableEq Dom]
    [Fintype Out] [Nonempty Out] (q₁ q₂ : Dom) (hne : q₁ ≠ q₂) (cont : Out → Out → ProbComp Bool) :
    (PMF.uniformOfFintype (Dom → Out)).bind (fun f => ProbComp.eval (cont (f q₁) (f q₂))) =
      (PMF.uniformOfFintype Out).bind fun v₁ =>
        (PMF.uniformOfFintype Out).bind fun v₂ => ProbComp.eval (cont v₁ v₂) := by
  have h := PRF.eval_idealExperiment_eq_runWith_memoize ((do
    let v₁ ← ProbOracleComp.query q₁
    let v₂ ← ProbOracleComp.query q₂
    ProbOracleComp.sample (cont v₁ v₂)) : ProbOracleComp (fun _ : Dom => Out) Bool)
  simpa only [PRF.idealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_sample,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample,
    memoize, List.lookup, beq_eq_false_iff_ne.mpr hne.symm, pmf_norm,
    show (fun x : Bool => x) = id from rfl, PMF.map_id] using h

private structure HybridPrefixOut (PQPK PQSK PQCT G : Type) (q : ℕ)
    (R Aux Sig K PK SK St₂ : Type) where
  pk : PK
  sk : SK
  pqPK : PQPK
  pqSK : PQSK
  x : ZMod q
  y : ZMod q
  rC : R
  rS : R
  ch : HybridClientHello PQPK G R
  tS : HybridFullTranscript PQPK PQCT G R Aux Sig K
  flightC : HybridServerFlight PQCT G R Aux Sig K
  st₂ : St₂

private def HybridPrefixOut.tCV_C {PQPK PQSK PQCT G R Aux Sig K PK SK St₂ : Type} {q : ℕ}
    (o : HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂) :
    HybridCVTranscript PQPK PQCT G R Aux :=
  ⟨o.ch, o.flightC.sh, o.flightC.ee, o.flightC.cert⟩

private def HybridPrefixOut.tFin_C {PQPK PQSK PQCT G R Aux Sig K PK SK St₂ : Type} {q : ℕ}
    (o : HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂) :
    HybridFinTranscript PQPK PQCT G R Aux Sig :=
  ⟨o.tCV_C, o.flightC.certVerify⟩

private def HybridPrefixOut.sigForged {PQPK PQSK PQCT PQSS G R Aux K D PK SK Sig St₂ : Type}
    {q : ℕ} (S : TLS13HybridScheme PQPK PQSK PQCT PQSS G q R Aux K D PK SK Sig)
    (o : HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂) : Bool :=
  S.sigVerify o.pk (S.cvSignMsg o.tCV_C) o.flightC.certVerify &&
    decide (S.cvSignMsg o.tCV_C ≠ S.cvSignMsg o.tS.fin.cv)

private def HybridPrefixOut.bindCollision {PQPK PQSK PQCT PQSS G R Aux K D PK SK Sig St₂ : Type}
    {q : ℕ} [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R]
    [DecidableEq Aux] [DecidableEq D]
    (S : TLS13HybridScheme PQPK PQSK PQCT PQSS G q R Aux K D PK SK Sig)
    (o : HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂) : Bool :=
  if o.tCV_C ≠ o.tS.fin.cv then
    decide (S.wire.encodeCVTranscript o.tCV_C ≠ S.wire.encodeCVTranscript o.tS.fin.cv ∧
      S.cvHash o.tCV_C = S.cvHash o.tS.fin.cv)
  else
    decide (S.wire.encodeFinTranscript o.tFin_C ≠ S.wire.encodeFinTranscript o.tS.fin ∧
      S.finHash o.tFin_C = S.finHash o.tS.fin)

variable {PQPK PQSK PQCT PQSS G R Aux K D PK SK Sig St₁ St₂ : Type}
  {q : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS]
  [Fintype G] [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype D] [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R]
  [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D] [Inhabited Sig]
  (S : TLS13HybridScheme PQPK PQSK PQCT PQSS G q R Aux K D PK SK Sig)

private noncomputable def hybridPrefix (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    ProbComp (HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂) := do
  let (pk, sk) ← S.sigKeyGen
  let (pqPK, pqSK) ← S.pqKEM.keyGen
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC pqPK x
  let (ch', st₁) ← M.phase1 pk ch
  let (flightS, tS, _) ← S.serverRespond sk rS y ch'
  let (flightC, st₂) ← M.phase2 st₁ flightS
  return ⟨pk, sk, pqPK, pqSK, x, y, rC, rS, ch, tS, flightC, st₂⟩

private noncomputable def hybridUniformHsStage (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let pqKeys ← S.pqKEM.keyGen
  let enc ← S.pqKEM.encaps pqKeys.1
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let sHTS ← $ᵗ K
  let dHS ← $ᵗ K
  hybridRunMatchedStage S M cont pk sk rC rS pqKeys.1 enc.1 (x • S.g) (y • S.g)
    (S.expand sHTS .finished S.emptyHash) dHS

omit [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype K] [Nonempty K]
  [DecidableEq K] [Fintype D] [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G]
  [DecidableEq R] [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D] [Inhabited Sig] in
private theorem closeTo_hybridPrefix (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    CloseTo (ProbComp.eval (hybridPrefix S ($ᵗ ZMod q) M))
      (ProbComp.eval (hybridPrefix S sampleExp M)) ((2 * δ : ℝ≥0) : ℝ≥0∞) := by
  simp only [hybridPrefix, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine CloseTo.bind_right _ fun _ _ => CloseTo.bind_right _ fun _ _ => ?_
  simpa only [two_mul, ENNReal.coe_add] using hExp.bind fun _ _ => hExp.bind_left _

omit [NeZero q] [AddCommGroup G] [Module (ZMod q) G] [Fintype PQSS] [Nonempty PQSS]
  [DecidableEq PQSS] [Fintype G] [Fintype R] [Nonempty R] [Fintype K] [Nonempty K]
  [DecidableEq K] [Fintype D] [DecidableEq Sig] [DecidableEq D] [Inhabited Sig] in
private theorem bind_hybridRunMatchedInput_congr {α : Type}
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) (pk : PK) (sk : SK) (rC rS : R)
    (pqPK : PQPK) (pqCT : PQCT) (X Y : G) (fk d₁ d₂ : K)
    (f₁ f₂ : Option (HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂) → PMF α)
    (hnone : f₁ none = f₂ none)
    (hsome : ∀ st₂ sk tS tC sigOk fk,
      f₁ (some ⟨st₂, sk, tS, tC, sigOk, fk, d₁⟩) = f₂ (some ⟨st₂, sk, tS, tC, sigOk, fk, d₂⟩)) :
    (ProbComp.eval (hybridRunMatchedInput S M pk sk rC rS pqPK pqCT X Y fk d₁)).bind f₁ =
      (ProbComp.eval (hybridRunMatchedInput S M pk sk rC rS pqPK pqCT X Y fk d₂)).bind f₂ := by
  simp only [hybridRunMatchedInput, ProbComp.eval_bind, pmf_norm]
  peel_binds p₁
  split_ifs
  · simpa only [ProbComp.eval_pure, PMF.pure_bind] using hnone
  · simp only [ProbComp.eval_bind, pmf_norm]
    peel_binds sig p₂
    split_ifs
    · simpa only [ProbComp.eval_pure, PMF.pure_bind] using hnone
    · simpa only [ProbComp.eval_pure, PMF.pure_bind] using hsome _ _ _ _ _ _

omit [NeZero q] [AddCommGroup G] [Module (ZMod q) G] [Fintype PQSS] [Nonempty PQSS]
  [DecidableEq PQSS] [Fintype G] [Fintype R] [Nonempty R] [Fintype K] [Nonempty K]
  [DecidableEq K] [Fintype D] [DecidableEq Sig] [DecidableEq D] [Inhabited Sig] in
private theorem eval_hybridRunMatchedStage_congr
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont₁ cont₂ : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment)
    (pk : PK) (sk : SK) (rC rS : R) (pqPK : PQPK) (pqCT : PQCT) (X Y : G) (fk d₁ d₂ : K)
    (hcont : ∀ st₂ sk tS tC sigOk fk,
      ProbComp.eval (cont₁ ⟨st₂, sk, tS, tC, sigOk, fk, d₁⟩) =
      ProbComp.eval (cont₂ ⟨st₂, sk, tS, tC, sigOk, fk, d₂⟩)) :
    ProbComp.eval (hybridRunMatchedStage S M cont₁ pk sk rC rS pqPK pqCT X Y fk d₁) =
      ProbComp.eval (hybridRunMatchedStage S M cont₂ pk sk rC rS pqPK pqCT X Y fk d₂) := by
  simp only [hybridRunMatchedStage, ProbComp.eval_bind]
  exact bind_hybridRunMatchedInput_congr S M pk sk rC rS pqPK pqCT X Y fk d₁ d₂ _ _ rfl hcont

omit [NeZero q] [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [DecidableEq K]
  [Fintype D] [DecidableEq Sig] [DecidableEq D] [Inhabited Sig] in
private theorem eval_hybridUniformHsStage_drop_dHS (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment)
    (hign : ∀ st₂ sk tS tC sigOk fk d,
      ProbComp.eval (cont ⟨st₂, sk, tS, tC, sigOk, fk, d⟩) =
      ProbComp.eval (cont ⟨st₂, sk, tS, tC, sigOk, fk, S.earlySecret⟩)) :
    ProbComp.eval (hybridUniformHsStage S sampleExp M cont) =
      ProbComp.eval (do
        let (pk, sk) ← S.sigKeyGen
        let pqKeys ← S.pqKEM.keyGen
        let enc ← S.pqKEM.encaps pqKeys.1
        let x ← sampleExp
        let y ← sampleExp
        let rC ← $ᵗ R
        let rS ← $ᵗ R
        let sHTS ← $ᵗ K
        hybridRunMatchedStage S M cont pk sk rC rS pqKeys.1 enc.1 (x • S.g) (y • S.g)
          (S.expand sHTS .finished S.emptyHash) S.earlySecret) := by
  simp only [hybridUniformHsStage, ProbComp.eval_bind, ProbComp.eval_uniform]
  peel_binds keys pqKeys enc x y rC rS sHTS
  exact (congrArg (PMF.bind (PMF.uniformOfFintype K)) (funext fun dHS =>
    eval_hybridRunMatchedStage_congr S M cont cont _ _ _ _ _ _ _ _ _ dHS S.earlySecret
      fun _ _ _ _ _ _ => hign _ _ _ _ _ _ dHS)).trans (PMF.bind_const _ _)

omit [NeZero q] [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype K]
  [Nonempty K] [DecidableEq K] [Fintype D] [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G]
  [DecidableEq R] [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D] in
private theorem eval_forgeExperiment_hybridToSigForger (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    ProbComp.eval (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
      (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (hybridToSigForger S sampleExp M)) =
    (ProbComp.eval (hybridPrefix S sampleExp M)).bind fun o => PMF.pure (o.sigForged S) := by
  simp only [forgeExperiment, hybridToSigForger, hybridPrefix, serverRespond,
    HybridPrefixOut.sigForged, HybridPrefixOut.tCV_C, ProbOracleComp.runLogWith,
    ProbOracleComp.eval_runState, ProbOracleComp.logOracle, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, Signer.oneTime_nil,
    Signer.ofSign_apply, freshMessage, List.nil_append, List.map_cons, List.map_nil,
    List.mem_singleton, pmf_norm]
  rfl

omit [NeZero q] [AddCommGroup G] [Module (ZMod q) G] [Fintype PQSS] [Nonempty PQSS]
  [DecidableEq PQSS] [Fintype G] [Fintype R] [Nonempty R] [Fintype K] [Nonempty K]
  [DecidableEq K] [Fintype D] [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G]
  [DecidableEq R] [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D] [Inhabited Sig] in
private theorem badCV_dichotomy {tCV_C tCV_S : HybridCVTranscript PQPK PQCT G R Aux}
    (hne : tCV_C ≠ tCV_S) :
    (S.wire.encodeCVTranscript tCV_C ≠ S.wire.encodeCVTranscript tCV_S ∧
      S.cvHash tCV_C = S.cvHash tCV_S) ∨
    S.cvSignMsg tCV_C ≠ S.cvSignMsg tCV_S := by
  by_cases hh : S.cvHash tCV_C = S.cvHash tCV_S
  · exact Or.inl ⟨fun he => hne (S.wire.encodeCVTranscript_injective he), hh⟩
  · exact Or.inr fun hm =>
      hh (S.digestBytes_injective (certVerifyInput_injective (by simpa [cvSignMsg] using hm)))

omit [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype K] [Nonempty K]
  [DecidableEq K] [Fintype D] [DecidableEq Sig] in
private theorem badCV_succProbability_le (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    Game.succProbability ((ProbComp.eval (hybridPrefix S ($ᵗ ZMod q) M)).bind fun o =>
      PMF.pure (S.sigVerify o.pk (S.cvSignMsg o.tCV_C) o.flightC.certVerify &&
        decide (o.tCV_C ≠ o.tS.fin.cv))) ≤
    Experiment.succProbability
      (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
        (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (hybridToSigForger S sampleExp M)) +
    Experiment.succProbability (hybridCollisionExperiment S (hybridToCVCRHF S sampleExp M)) +
    2 * δ := by
  have hcrhf : ProbComp.eval (hybridCollisionExperiment S (hybridToCVCRHF S sampleExp M)) =
      (ProbComp.eval (hybridPrefix S sampleExp M)).bind fun o =>
        PMF.pure (decide (S.wire.encodeCVTranscript o.tCV_C ≠
          S.wire.encodeCVTranscript o.tS.fin.cv ∧ S.cvHash o.tCV_C = S.cvHash o.tS.fin.cv)) := by
    simp only [hybridCollisionExperiment, hybridToCVCRHF, hybridPrefix, HybridPrefixOut.tCV_C,
      TLS13HybridScheme.cvHash, pmf_norm]
    rfl
  refine (Game.succProbability_le_add_of_advantage_le
    (Game.advantage_bind_le_of_closeTo (closeTo_hybridPrefix S sampleExp hExp M) _)).trans
    (add_le_add ?_ le_rfl)
  rw [Experiment.succProbability, Experiment.succProbability,
    eval_forgeExperiment_hybridToSigForger, hcrhf]
  refine Game.succProbability_bind_pure_le_add _ fun o _ h => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases S.badCV_dichotomy h.2 with hcol | hmsg
  · exact Or.inr (decide_eq_true hcol)
  · exact Or.inl (by simp [HybridPrefixOut.sigForged, h.1, hmsg])

omit [NeZero q] [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [DecidableEq K]
  [DecidableEq Sig] [Inhabited Sig] in
/-- Shared Expand-PRF hop: from a uniform `handshakeSecret` (expressed via `PRF.realExperiment`
on `hybridToHsExpandPRF`) to independent uniform `(sHTS, dHS)` in `hybridUniformHsStage`. -/
private theorem eval_hsExpandIdeal_eq_uniformHs (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment) :
    ProbComp.eval (PRF.idealExperiment (hybridToHsExpandPRF S sampleExp M cont)) =
      ProbComp.eval (hybridUniformHsStage S sampleExp M cont) := by
  simp only [PRF.idealExperiment, hybridToHsExpandPRF, hybridUniformHsStage, ProbComp.eval_bind,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
    ProbComp.eval_pure, ProbComp.eval_uniform, pmf_norm]
  pmf_swap with pk pqKeys enc x y rC rS
  exact eval_prfIdeal_two _ _ (by rintro ⟨⟩) fun sHTS dHS =>
    hybridRunMatchedStage S M cont pk.1 pk.2 rC rS pqKeys.1 enc.1 (x • S.g) (y • S.g)
      (S.expand sHTS .finished S.emptyHash) dHS

private theorem eval_prfIdeal_one_after_four {Dom Out A B : Type} [Fintype Dom] [DecidableEq Dom]
    [Fintype Out] [Nonempty Out] (μA : PMF A) (μB : PMF B)
    (qFn : A → A → B → B → Dom) (body : A → A → B → B → Out → ProbComp Bool) :
    (PMF.uniformOfFintype (Dom → Out)).bind (fun f =>
      μA.bind fun a₁ => μA.bind fun a₂ => μB.bind fun b₁ => μB.bind fun b₂ =>
        ProbComp.eval (body a₁ a₂ b₁ b₂ (f (qFn a₁ a₂ b₁ b₂)))) =
    (PMF.uniformOfFintype Out).bind (fun v =>
      μA.bind fun a₁ => μA.bind fun a₂ => μB.bind fun b₁ => μB.bind fun b₂ =>
        ProbComp.eval (body a₁ a₂ b₁ b₂ v)) := by
  rw [PMF.bind_comm (PMF.uniformOfFintype (Dom → Out)), PMF.bind_comm (PMF.uniformOfFintype Out)]
  peel_binds a₁
  rw [PMF.bind_comm (PMF.uniformOfFintype (Dom → Out)), PMF.bind_comm (PMF.uniformOfFintype Out)]
  peel_binds a₂
  rw [PMF.bind_comm (PMF.uniformOfFintype (Dom → Out)), PMF.bind_comm (PMF.uniformOfFintype Out)]
  peel_binds b₁
  rw [PMF.bind_comm (PMF.uniformOfFintype (Dom → Out)), PMF.bind_comm (PMF.uniformOfFintype Out)]
  peel_binds b₂
  exact eval_prfIdeal_one (qFn a₁ a₂ b₁ b₂) (body a₁ a₂ b₁ b₂)

omit [DecidableEq PQSS] [DecidableEq K] [DecidableEq Sig] [Inhabited Sig] in
/-- **PQ-leg matched-stage transition**: moves `ddhRealExperiment q S.g (hybridToDDH S M cont)` to
`hybridUniformHsStage` via `2 * δ` exponent transfer + PQ KEM IND-CPA + Left-Slot Dual-PRF +
`expand` PRF, with **no DDH or group bijectivity hypothesis**. -/
private theorem matchedReal_to_uniformHs_pq_adv_le
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment) :
    Game.advantage
      (ProbComp.eval (ddhRealExperiment q S.g (hybridToDDH S M cont)))
      (ProbComp.eval (hybridUniformHsStage S sampleExp M cont)) ≤
    Experiment.advantage
      (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp M cont) false)
      (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp M cont) true) +
    PRF.advantage (S.extractHybrid S.derivedEarly) (hybridToDualPRFLeft S sampleExp M cont) +
    PRF.advantage (fun k p => S.expand k p.1 p.2) (hybridToHsExpandPRF S sampleExp M cont) +
    2 * δ := by
  have hHop0 : Game.advantage
      (ProbComp.eval (ddhRealExperiment q S.g (hybridToDDH S M cont)))
      (ProbComp.eval (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp M cont) false)) ≤
      2 * δ := by
    have hL : ProbComp.eval (ddhRealExperiment q S.g (hybridToDDH S M cont)) =
        (PMF.uniformOfFintype (ZMod q)).bind fun x =>
          (PMF.uniformOfFintype (ZMod q)).bind fun y =>
            ProbComp.eval (hybridToDDH S M cont (x • S.g) (y • S.g) ((x * y) • S.g)) := by
      simp only [ddhRealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
    have hR : ProbComp.eval (S.pqKEM.cpaExperiment ($ᵗ PQSS)
          (hybridToPQKEM S sampleExp M cont) false) =
        (ProbComp.eval sampleExp).bind fun x => (ProbComp.eval sampleExp).bind fun y =>
          ProbComp.eval (hybridToDDH S M cont (x • S.g) (y • S.g) ((x * y) • S.g)) := by
      simp only [KEM.cpaExperiment, hybridToPQKEM, hybridToDDH, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
      pmf_swap
    rw [hL, hR]
    exact Game.closeTo_iff_advantage_le.mp <| by
      simpa only [two_mul, ENNReal.coe_add] using hExp.bind fun _ _ => hExp.bind_left _
  have hHop1 : ProbComp.eval (S.pqKEM.cpaExperiment ($ᵗ PQSS)
        (hybridToPQKEM S sampleExp M cont) true) =
      ProbComp.eval (PRF.realExperiment (S.extractHybrid S.derivedEarly)
        (hybridToDualPRFLeft S sampleExp M cont)) := by
    simp only [KEM.cpaExperiment, hybridToPQKEM, PRF.realExperiment, hybridToDualPRFLeft,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbOracleComp.run_query, ProbComp.eval_pure, pmf_norm]
    pmf_swap
  have hHop2 : ProbComp.eval (PRF.idealExperiment (hybridToDualPRFLeft S sampleExp M cont)) =
      ProbComp.eval (PRF.realExperiment (fun k p => S.expand k p.1 p.2)
        (hybridToHsExpandPRF S sampleExp M cont)) := by
    simp only [PRF.idealExperiment, hybridToDualPRFLeft, PRF.realExperiment, hybridToHsExpandPRF,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbOracleComp.run_query, ProbComp.eval_pure, pmf_norm]
    pmf_swap with keys pqKeys enc
    exact eval_prfIdeal_one_after_four sampleExp.eval (PMF.uniformOfFintype R)
      (fun x y _ _ => (x * y) • S.g) fun x y rC rS hs =>
        S.hybridRunMatchedStage M cont keys.1 keys.2 rC rS pqKeys.1 enc.1 (x • S.g) (y • S.g)
          (S.expand (S.expand hs .sHsTraffic
            (S.hsHash ⟨rC, pqKeys.1, x • S.g⟩ ⟨rS, enc.1, y • S.g⟩)) .finished S.emptyHash)
          (S.expand hs .derived S.emptyHash)
  rw [← eval_hsExpandIdeal_eq_uniformHs]
  game_trans [
    ProbComp.eval (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp M cont) false),
    ProbComp.eval (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp M cont) true),
    ProbComp.eval (PRF.idealExperiment (hybridToDualPRFLeft S sampleExp M cont))]
    using [hHop0, le_rfl, (by rw [hHop1]), (by rw [hHop2])]

omit [Nonempty PQSS] [DecidableEq K] [DecidableEq Sig] [Inhabited Sig] in
/-- **Classical-leg matched-stage transition**: moves `ddhRealExperiment q S.g (hybridToDDH S M
cont)` to `hybridUniformHsStage` via DDH + `2 * δ` exponent transfer + Right-Slot Dual-PRF
(`KDF.dualPRFSecondAdv`) + `expand` PRF, with **no PQ KEM security assumption**. -/
private theorem matchedReal_to_uniformHs_trad_adv_le
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment) :
    Game.advantage
      (ProbComp.eval (ddhRealExperiment q S.g (hybridToDDH S M cont)))
      (ProbComp.eval (hybridUniformHsStage S sampleExp M cont)) ≤
    ddhAdvantage q S.g (hybridToDDH S M cont) +
    KDF.dualPRFSecondAdv (S.extractHybrid S.derivedEarly)
      (hybridToDualPRFRight S sampleExp M cont) +
    PRF.advantage (fun k p => S.expand k p.1 p.2) (hybridToHsExpandPRF S sampleExp M cont) +
    2 * δ := by
  have hHop1 : Game.advantage (ProbComp.eval (ddhRandomExperiment q S.g (hybridToDDH S M cont)))
      (ProbComp.eval (PRF.realExperiment (Function.swap (S.extractHybrid S.derivedEarly))
        (hybridToDualPRFRight S sampleExp M cont))) ≤ 2 * δ := by
    have hL : ProbComp.eval (ddhRandomExperiment q S.g (hybridToDDH S M cont)) =
        (PMF.uniformOfFintype (ZMod q)).bind fun x =>
          (PMF.uniformOfFintype (ZMod q)).bind fun y =>
            (PMF.uniformOfFintype G).bind fun z =>
              ProbComp.eval (hybridToDDH S M cont (x • S.g) (y • S.g) z) := by
      simp only [ddhRandomExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
      peel_binds x y
      exact uniformOfFintype_bind_smul hg fun z =>
        ProbComp.eval (hybridToDDH S M cont (x • S.g) (y • S.g) z)
    have hR : ProbComp.eval (PRF.realExperiment (Function.swap (S.extractHybrid S.derivedEarly))
          (hybridToDualPRFRight S sampleExp M cont)) =
        (ProbComp.eval sampleExp).bind fun x => (ProbComp.eval sampleExp).bind fun y =>
          (PMF.uniformOfFintype G).bind fun z =>
            ProbComp.eval (hybridToDDH S M cont (x • S.g) (y • S.g) z) := by
      simp only [PRF.realExperiment, hybridToDualPRFRight, hybridToDDH, Function.swap,
        ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.run_bind,
        ProbOracleComp.run_sample, ProbOracleComp.run_query, pmf_norm]
      pmf_swap
    rw [hL, hR]
    exact Game.closeTo_iff_advantage_le.mp <| by
      simpa only [two_mul, ENNReal.coe_add] using hExp.bind fun _ _ => hExp.bind_left _
  have hHop2 : ProbComp.eval (PRF.idealExperiment (hybridToDualPRFRight S sampleExp M cont)) =
      ProbComp.eval (PRF.realExperiment (fun k p => S.expand k p.1 p.2)
        (hybridToHsExpandPRF S sampleExp M cont)) := by
    simp only [PRF.idealExperiment, hybridToDualPRFRight, PRF.realExperiment, hybridToHsExpandPRF,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbOracleComp.run_query, ProbComp.eval_pure, pmf_norm]
    pmf_swap with keys pqKeys enc
    exact eval_prfIdeal_one_after_four sampleExp.eval (PMF.uniformOfFintype R)
      (fun _ _ _ _ => enc.2) fun x y rC rS hs =>
        S.hybridRunMatchedStage M cont keys.1 keys.2 rC rS pqKeys.1 enc.1 (x • S.g) (y • S.g)
          (S.expand (S.expand hs .sHsTraffic
            (S.hsHash ⟨rC, pqKeys.1, x • S.g⟩ ⟨rS, enc.1, y • S.g⟩)) .finished S.emptyHash)
          (S.expand hs .derived S.emptyHash)
  rw [← eval_hsExpandIdeal_eq_uniformHs]
  game_trans [
    ProbComp.eval (ddhRandomExperiment q S.g (hybridToDDH S M cont)),
    ProbComp.eval (PRF.realExperiment (Function.swap (S.extractHybrid S.derivedEarly))
      (hybridToDualPRFRight S sampleExp M cont)),
    ProbComp.eval (PRF.idealExperiment (hybridToDualPRFRight S sampleExp M cont))]
    using [le_rfl, hHop1, le_rfl, (by rw [hHop2])]
  exact le_of_eq (by
    simp only [ddhAdvantage, Experiment.advantage, KDF.dualPRFSecondAdv, PRF.advantage]; ac_rfl)

omit [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype K] [Nonempty K]
  [DecidableEq K] [Fintype D] [DecidableEq Sig] [DecidableEq D] [Inhabited Sig] in
private theorem matchedPrefix_eq_ddhReal
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment)
    (body : HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂ → Game)
    (hmatch : ∀ pk sk pqPK pqSK pqCT ssPQ (x y : ZMod q) (rC rS : R) (sig : Sig)
      (cvC : Sig) (finC : K) (st₂ : St₂),
      (pqPK, pqSK) ∈ (ProbComp.eval S.pqKEM.keyGen).support →
      (pqCT, ssPQ) ∈ (ProbComp.eval (S.pqKEM.encaps pqPK)).support →
      let ch : HybridClientHello PQPK G R := ⟨rC, pqPK, x • S.g⟩
      let sh : HybridServerHello PQCT G R := ⟨rS, pqCT, y • S.g⟩
      let hs := S.extractHybrid S.derivedEarly ssPQ ((x * y) • S.g)
      let sHTS := S.expand hs .sHsTraffic (S.hsHash ch sh)
      let dHS := S.expand hs .derived S.emptyHash
      let fk := S.expand sHTS .finished S.emptyHash
      let tCV : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
      let tFinS : HybridFinTranscript PQPK PQCT G R Aux Sig := ⟨tCV, sig⟩
      let tS : HybridFullTranscript PQPK PQCT G R Aux Sig K := ⟨tFinS, S.mac fk (S.finHash tFinS)⟩
      let tC : HybridFullTranscript PQPK PQCT G R Aux Sig K := ⟨⟨tCV, cvC⟩, finC⟩
      let flC : HybridServerFlight PQCT G R Aux Sig K := ⟨sh, S.serverEE, S.serverCert, cvC, finC⟩
      body ⟨pk, sk, pqPK, pqSK, x, y, rC, rS, ch, tS, flC, st₂⟩ =
        ProbComp.eval (cont ⟨st₂, sk, tS, tC, S.sigVerify pk (S.cvSignMsg tCV) cvC, fk, dHS⟩)) :
    (ProbComp.eval (hybridPrefix S ($ᵗ ZMod q) M)).bind (fun o =>
      if decide (o.tCV_C = o.tS.fin.cv) then body o else PMF.pure false) =
    ProbComp.eval (ddhRealExperiment q S.g (hybridToDDH S M cont)) := by
  simp only [hybridPrefix, serverRespond, ddhRealExperiment, hybridToDDH, hybridRunMatchedStage,
    hybridRunMatchedInput, HybridPrefixOut.tCV_C, clientInit, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
  have hSwapXY (f : (PK × SK) → (PQPK × PQSK) → ZMod q → ZMod q → PMF Bool) :
      (ProbComp.eval S.sigKeyGen).bind (fun keys =>
        (ProbComp.eval S.pqKEM.keyGen).bind fun pqKeys =>
          (PMF.uniformOfFintype (ZMod q)).bind fun x =>
            (PMF.uniformOfFintype (ZMod q)).bind fun y => f keys pqKeys x y) =
      (PMF.uniformOfFintype (ZMod q)).bind (fun x =>
        (PMF.uniformOfFintype (ZMod q)).bind fun y =>
          (ProbComp.eval S.sigKeyGen).bind fun keys =>
            (ProbComp.eval S.pqKEM.keyGen).bind fun pqKeys => f keys pqKeys x y) := by
    pmf_swap
  rw [hSwapXY]
  refine PMF.bind_congr_on_support _ _ _ fun x _ =>
    PMF.bind_congr_on_support _ _ _ fun y _ =>
    PMF.bind_congr_on_support _ _ _ fun keys _ =>
    PMF.bind_congr_on_support _ _ _ fun pqKeys hpqKeys =>
    PMF.bind_congr_on_support _ _ _ fun rC _ =>
    PMF.bind_congr_on_support _ _ _ fun rS _ => ?_
  rw [PMF.bind_comm (ProbComp.eval (S.pqKEM.encaps pqKeys.1))]
  refine PMF.bind_congr_on_support _ _ _ fun p₁ _ => ?_
  rcases p₁ with ⟨ch', st₁⟩
  by_cases hch : ch' = ⟨rC, pqKeys.1, x • S.g⟩
  · subst hch
    have hdh : y • (x • S.g) = (x * y) • S.g := by rw [smul_smul, mul_comm]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, hdh, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun enc henc => ?_
    peel_binds sig p₂
    rcases p₂ with ⟨⟨shC, eeC, certC, cvC, finC⟩, st₂⟩
    by_cases hcv : (⟨⟨rC, pqKeys.1, x • S.g⟩, shC, eeC, certC⟩ :
        HybridCVTranscript PQPK PQCT G R Aux) =
        ⟨⟨rC, pqKeys.1, x • S.g⟩, ⟨rS, enc.1, y • S.g⟩, S.serverEE, S.serverCert⟩
    · simp only [HybridCVTranscript.mk.injEq] at hcv
      obtain ⟨_, rfl, rfl, rfl⟩ := hcv
      simp only [decide_true, ↓reduceIte, not_true_eq_false, ProbComp.eval_pure, PMF.pure_bind]
      exact hmatch keys.1 keys.2 pqKeys.1 pqKeys.2 enc.1 enc.2 x y rC rS sig cvC finC st₂
        hpqKeys henc
    · simp [hcv, ProbComp.eval_pure, pmf_norm]
  · simp only [ne_eq, hch, not_false_eq_true, ↓reduceIte, ProbComp.eval_pure, pmf_norm,
      PMF.bind_const]
    have hcvNe (enc : PQCT × PQSS) (p₂ : HybridServerFlight PQCT G R Aux Sig K × St₂) :
        (⟨⟨rC, pqKeys.1, x • S.g⟩, p₂.1.sh, p₂.1.ee, p₂.1.cert⟩ :
          HybridCVTranscript PQPK PQCT G R Aux) ≠
          ⟨ch', ⟨rS, enc.1, y • S.g⟩, S.serverEE, S.serverCert⟩ :=
      fun he => hch (congrArg HybridCVTranscript.ch he).symm
    simp [hcvNe]

omit [NeZero q] [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype R]
  [Nonempty R] [Fintype K] [Nonempty K] [Fintype D] [DecidableEq PQPK] [DecidableEq PQCT]
  [DecidableEq G] [DecidableEq R] [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D]
  [Inhabited Sig] in
private theorem clientFinish_on_matched (hPQ : S.pqKEM.Correct)
    {pqPK : PQPK} {pqSK : PQSK} {pqCT : PQCT} {ssPQ : PQSS}
    (hpqKeys : (pqPK, pqSK) ∈ (ProbComp.eval S.pqKEM.keyGen).support)
    (henc : (pqCT, ssPQ) ∈ (ProbComp.eval (S.pqKEM.encaps pqPK)).support)
    (pk : PK) (x y : ZMod q) (rC rS : R) (cvC : Sig) (finC : K) :
    let ch : HybridClientHello PQPK G R := ⟨rC, pqPK, x • S.g⟩
    let sh : HybridServerHello PQCT G R := ⟨rS, pqCT, y • S.g⟩
    let hs := S.extractHybrid S.derivedEarly ssPQ ((x * y) • S.g)
    let sHTS := S.expand hs .sHsTraffic (S.hsHash ch sh)
    let fk := S.expand sHTS .finished S.emptyHash
    let tCV : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
    let tFin : HybridFinTranscript PQPK PQCT G R Aux Sig := ⟨tCV, cvC⟩
    let tFull : HybridFullTranscript PQPK PQCT G R Aux Sig K := ⟨tFin, finC⟩
    S.clientFinish pk pqSK x ch ⟨sh, S.serverEE, S.serverCert, cvC, finC⟩ =
      if S.sigVerify pk (S.cvSignMsg tCV) cvC && decide (finC = S.mac fk (S.finHash tFin)) then
        some (tFull, S.deriveKeySchedule ssPQ ((x * y) • S.g) (S.hsHash ch sh) (S.apHash tFull))
      else none := by
  have hdec : S.pqKEM.decaps pqSK pqCT = some ssPQ := hPQ (pqPK, pqSK) hpqKeys (pqCT, ssPQ) henc
  have hdhC : x • (y • S.g) = (x * y) • S.g := by rw [smul_smul]
  simp only [clientFinish, deriveKeySchedule, hdec, hdhC]

omit [NeZero q] [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype R]
  [Nonempty R] [Fintype D] [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R]
  [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D] [Inhabited Sig] in
private noncomputable def hybridFSFinish
    (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂) (ideal : Bool)
    (o : HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂) : Game :=
  ProbComp.eval <| match S.clientFinish o.pk o.pqSK o.x o.ch o.flightC with
    | none => A.phase3 o.st₂ o.sk none
    | some (_, ksC) => if ideal then $ᵗ K >>= fun kc => $ᵗ K >>= fun ks =>
        A.phase3 o.st₂ o.sk (some (kc, ks))
      else A.phase3 o.st₂ o.sk (some (ksC.clientAppTrafficSecret, ksC.serverAppTrafficSecret))

omit [NeZero q] [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [DecidableEq Sig]
  [Inhabited Sig] in
private theorem hybridFS_masterStage_adv_le (sampleExp : ProbComp (ZMod q))
    (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂) :
    Game.advantage
      (ProbComp.eval (hybridUniformHsStage S sampleExp A.toHybridMitm (hybridFSCont S A)))
      (ProbComp.eval (hybridUniformHsStage S sampleExp A.toHybridMitm (hybridFSIdealCont S A))) ≤
    KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.extractZero
      (PMF.uniformOfFintype K) (fun _ k => ProbComp.eval (hybridFSToMsExtractKDF S sampleExp A k)) +
    PRF.advantage (fun k p => S.expand k p.1 p.2) (hybridFSToApExpandPRF S sampleExp A) := by
  have h1 : ProbComp.eval (hybridUniformHsStage S sampleExp A.toHybridMitm (hybridFSCont S A)) =
      KeyDerivation.realOutput (PMF.uniformOfFintype K) (fun _ => ()) S.extractZero
        (fun _ ms => ProbComp.eval (hybridFSToMsExtractKDF S sampleExp A ms)) := by
    simp only [hybridUniformHsStage, KeyDerivation.realOutput, hybridFSToMsExtractKDF,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    pmf_hoist (occ := 2) (PMF.uniformOfFintype K)
    peel_binds dHS _ _ _ _ _ _ _ _
    exact eval_hybridRunMatchedStage_congr S _ _ _ _ _ _ _ _ _ _ _ _ dHS _
      fun _ _ _ _ _ _ => rfl
  have h2 : KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ())
        (PMF.uniformOfFintype K)
        (fun _ ms => ProbComp.eval (hybridFSToMsExtractKDF S sampleExp A ms)) =
      ProbComp.eval (PRF.realExperiment (fun k p => S.expand k p.1 p.2)
        (hybridFSToApExpandPRF S sampleExp A)) := by
    simp only [KeyDerivation.idealOutput, PMF.bind_const, hybridFSToMsExtractKDF,
      hybridRunMatchedStage, PRF.realExperiment, hybridFSToApExpandPRF, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_sample, pmf_norm]
    pmf_swap with ms keys pqKeys enc x y rC rS sHTS
    peel_binds mOpt
    cases mOpt <;> dsimp only
    · simp [ProbOracleComp.run_pure, pmf_norm]
    · split_ifs <;> simp [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        ProbOracleComp.run_query, pmf_norm]
  have h3 : ProbComp.eval (PRF.idealExperiment (hybridFSToApExpandPRF S sampleExp A)) =
      ProbComp.eval (hybridUniformHsStage S sampleExp A.toHybridMitm (hybridFSIdealCont S A)) := by
    rw [eval_hybridUniformHsStage_drop_dHS S sampleExp _ _ fun _ _ _ _ _ _ _ => rfl]
    simp only [PRF.idealExperiment, hybridFSToApExpandPRF, hybridRunMatchedStage, hybridFSIdealCont,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform, pmf_norm]
    pmf_swap with keys pqKeys enc x y rC rS sHTS
    rw [PMF.bind_comm]
    peel_binds mOpt
    cases mOpt <;> dsimp only
    · simp [ProbOracleComp.run_pure, pmf_norm, PMF.bind_const]
    · split_ifs <;> simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query,
        ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, pmf_norm]
      · exact eval_prfIdeal_two _ _ (by rintro ⟨⟩) fun c s => A.phase3 _ _ (some (c, s))
      · exact PMF.bind_const _ _
  rw [h1, ← h3]
  game_trans [KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ())
      (PMF.uniformOfFintype K)
      (fun _ ms => ProbComp.eval (hybridFSToMsExtractKDF S sampleExp A ms))]
    using [le_rfl, (by rw [h2])]
  exact le_of_eq (by simp only [KeyDerivation.advantage, PRF.advantage])

omit [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [DecidableEq Sig] in
private theorem hybridFS_reduce_to_matched (hPQ : S.pqKEM.Correct)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂)
    {bReal bIdeal : ℝ≥0}
    (hRealHop : Game.advantage
      (ProbComp.eval (ddhRealExperiment q S.g (hybridToDDH S A.toHybridMitm (hybridFSCont S A))))
      (ProbComp.eval (hybridUniformHsStage S sampleExp A.toHybridMitm (hybridFSCont S A))) ≤ bReal)
    (hIdealHop : Game.advantage
      (ProbComp.eval (ddhRealExperiment q S.g
        (hybridToDDH S A.toHybridMitm (hybridFSIdealCont S A))))
      (ProbComp.eval (hybridUniformHsStage S sampleExp A.toHybridMitm (hybridFSIdealCont S A))) ≤
      bIdeal) :
    Experiment.advantage (tls13HybridFSExperiment S A false) (tls13HybridFSExperiment S A true) ≤
      Experiment.succProbability
        (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
          (fun pk _ m σ => S.sigVerify pk m σ) freshMessage
          (hybridToSigForger S sampleExp A.toHybridMitm)) +
      Experiment.succProbability
        (hybridCollisionExperiment S (hybridToCVCRHF S sampleExp A.toHybridMitm)) +
      2 * δ + bReal +
      (KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.extractZero
         (PMF.uniformOfFintype K)
         (fun _ k => ProbComp.eval (hybridFSToMsExtractKDF S sampleExp A k)) +
       PRF.advantage (fun k p => S.expand k p.1 p.2) (hybridFSToApExpandPRF S sampleExp A)) +
      bIdeal := by
  have hMatched (ideal : Bool) := matchedPrefix_eq_ddhReal S A.toHybridMitm
    (if ideal then hybridFSIdealCont S A else hybridFSCont S A) (hybridFSFinish S A ideal)
    fun pk sk pqPK pqSK pqCT ssPQ x y rC rS sig cvC finC st₂ hpq henc => by
      cases ideal <;> simp only [hybridFSFinish, hybridFSCont, hybridFSIdealCont,
        Bool.false_eq_true, ↓reduceIte, clientFinish_on_matched S hPQ hpq henc] <;> split_ifs <;>
        simp [deriveKeySchedule]
  have hEq (ideal : Bool) : ProbComp.eval (tls13HybridFSExperiment S A ideal) =
      (ProbComp.eval (hybridPrefix S ($ᵗ ZMod q) A.toHybridMitm)).bind
        (hybridFSFinish S A ideal) := by
    simp only [tls13HybridFSExperiment, hybridPrefix, hybridFSFinish, ProbComp.eval_bind,
      ProbComp.eval_pure, pmf_norm]
  rw [Experiment.advantage, hEq false, hEq true]
  refine (advantage_bind_split_bad _
    (bad := fun o => S.sigVerify o.pk (S.cvSignMsg o.tCV_C) o.flightC.certVerify &&
      decide (o.tCV_C ≠ o.tS.fin.cv)) (good := fun o => decide (o.tCV_C = o.tS.fin.cv)) _ _
    fun o hbad hgood => by
      rw [decide_eq_true (of_decide_eq_false hgood), Bool.and_true, HybridPrefixOut.tCV_C] at hbad
      dsimp only [hybridFSFinish, clientFinish]
      cases S.pqKEM.decaps o.pqSK o.flightC.sh.pqCT <;> simp [hbad]).trans ?_
  simp only [hMatched, Bool.false_eq_true, ↓reduceIte]
  have hChain : Game.advantage
      (ProbComp.eval (ddhRealExperiment q S.g (hybridToDDH S A.toHybridMitm (hybridFSCont S A))))
      (ProbComp.eval (ddhRealExperiment q S.g
        (hybridToDDH S A.toHybridMitm (hybridFSIdealCont S A)))) ≤
      bReal + (KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.extractZero
         (PMF.uniformOfFintype K)
         (fun _ k => ProbComp.eval (hybridFSToMsExtractKDF S sampleExp A k)) +
       PRF.advantage (fun k p => S.expand k p.1 p.2) (hybridFSToApExpandPRF S sampleExp A)) +
      bIdeal := by
    game_trans [
      ProbComp.eval (hybridUniformHsStage S sampleExp A.toHybridMitm (hybridFSCont S A)),
      ProbComp.eval (hybridUniformHsStage S sampleExp A.toHybridMitm (hybridFSIdealCont S A))]
      using [hRealHop, hybridFS_masterStage_adv_le S sampleExp A,
        (Game.advantage_comm _ _ ▸ hIdealHop)]
  refine (add_le_add (badCV_succProbability_le S sampleExp hExp A.toHybridMitm) hChain).trans_eq ?_
  ac_rfl

omit [DecidableEq PQSS] [DecidableEq Sig] in
/-- **PQ-Leg Active Forward-Secrecy Bound (`tls13Hybrid_fs_adv_le_pq`)**: active 1-RTT forward
secrecy under **PQ KEM IND-CPA + Left-Slot Dual-PRF** (plus 1-time Sig, CRHF, Expand PRF, and
Master-Secret KDF), with **zero classical DDH assumption** and no group-bijectivity requirement. -/
theorem tls13Hybrid_fs_adv_le_pq
    (hPQ : S.pqKEM.Correct) (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂) :
    Experiment.advantage (tls13HybridFSExperiment S A false) (tls13HybridFSExperiment S A true) ≤
      Experiment.succProbability
        (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
          (fun pk _ m σ => S.sigVerify pk m σ) freshMessage
          (hybridToSigForger S sampleExp A.toHybridMitm)) +
      Experiment.succProbability
        (hybridCollisionExperiment S (hybridToCVCRHF S sampleExp A.toHybridMitm)) +
      (Experiment.advantage
         (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp A.toHybridMitm
           (hybridFSCont S A)) false)
         (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp A.toHybridMitm
           (hybridFSCont S A)) true) +
       PRF.advantage (S.extractHybrid S.derivedEarly)
         (hybridToDualPRFLeft S sampleExp A.toHybridMitm (hybridFSCont S A)) +
       PRF.advantage (fun k p => S.expand k p.1 p.2)
         (hybridToHsExpandPRF S sampleExp A.toHybridMitm (hybridFSCont S A))) +
      (KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.extractZero
         (PMF.uniformOfFintype K)
         (fun _ k => ProbComp.eval (hybridFSToMsExtractKDF S sampleExp A k)) +
       PRF.advantage (fun k p => S.expand k p.1 p.2) (hybridFSToApExpandPRF S sampleExp A)) +
      (Experiment.advantage
         (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp A.toHybridMitm
           (hybridFSIdealCont S A)) false)
         (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp A.toHybridMitm
           (hybridFSIdealCont S A)) true) +
       PRF.advantage (S.extractHybrid S.derivedEarly)
         (hybridToDualPRFLeft S sampleExp A.toHybridMitm (hybridFSIdealCont S A)) +
       PRF.advantage (fun k p => S.expand k p.1 p.2)
         (hybridToHsExpandPRF S sampleExp A.toHybridMitm (hybridFSIdealCont S A))) +
      6 * δ := by
  refine (hybridFS_reduce_to_matched S hPQ sampleExp hExp A
    (matchedReal_to_uniformHs_pq_adv_le S sampleExp hExp A.toHybridMitm (hybridFSCont S A))
    (matchedReal_to_uniformHs_pq_adv_le S sampleExp hExp A.toHybridMitm (hybridFSIdealCont S A))
    ).trans_eq ?_
  ring

omit [Nonempty PQSS] [DecidableEq Sig] in
/-- **Classical-Leg Active Forward-Secrecy Bound (`tls13Hybrid_fs_adv_le_trad`)**: active 1-RTT
forward secrecy under **Classical DDH + Right-Slot Dual-PRF (`KDF.dualPRFSecondAdv`)** (plus
1-time Sig, CRHF, Expand PRF, and Master-Secret KDF), with **zero PQ KEM security assumption**. -/
theorem tls13Hybrid_fs_adv_le_trad
    (hPQ : S.pqKEM.Correct) (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂) :
    Experiment.advantage (tls13HybridFSExperiment S A false) (tls13HybridFSExperiment S A true) ≤
      Experiment.succProbability
        (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
          (fun pk _ m σ => S.sigVerify pk m σ) freshMessage
          (hybridToSigForger S sampleExp A.toHybridMitm)) +
      Experiment.succProbability
        (hybridCollisionExperiment S (hybridToCVCRHF S sampleExp A.toHybridMitm)) +
      (ddhAdvantage q S.g (hybridToDDH S A.toHybridMitm (hybridFSCont S A)) +
       KDF.dualPRFSecondAdv (S.extractHybrid S.derivedEarly)
         (hybridToDualPRFRight S sampleExp A.toHybridMitm (hybridFSCont S A)) +
       PRF.advantage (fun k p => S.expand k p.1 p.2)
         (hybridToHsExpandPRF S sampleExp A.toHybridMitm (hybridFSCont S A))) +
      (KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.extractZero
         (PMF.uniformOfFintype K)
         (fun _ k => ProbComp.eval (hybridFSToMsExtractKDF S sampleExp A k)) +
       PRF.advantage (fun k p => S.expand k p.1 p.2) (hybridFSToApExpandPRF S sampleExp A)) +
      (ddhAdvantage q S.g (hybridToDDH S A.toHybridMitm (hybridFSIdealCont S A)) +
       KDF.dualPRFSecondAdv (S.extractHybrid S.derivedEarly)
         (hybridToDualPRFRight S sampleExp A.toHybridMitm (hybridFSIdealCont S A)) +
       PRF.advantage (fun k p => S.expand k p.1 p.2)
         (hybridToHsExpandPRF S sampleExp A.toHybridMitm (hybridFSIdealCont S A))) +
      6 * δ := by
  refine (hybridFS_reduce_to_matched S hPQ sampleExp hExp A
    (matchedReal_to_uniformHs_trad_adv_le S hg sampleExp hExp A.toHybridMitm (hybridFSCont S A))
    (matchedReal_to_uniformHs_trad_adv_le S hg sampleExp hExp A.toHybridMitm
      (hybridFSIdealCont S A))).trans_eq ?_
  ring

omit [DecidableEq Sig] in
/-- **Best-of-Both-Worlds Active Forward-Secrecy Minimum Bound (`tls13Hybrid_fs_adv_le_min`)**:
forward-secrecy advantage is at most the minimum of the PQ-leg bound and the classical-leg bound.
-/
theorem tls13Hybrid_fs_adv_le_min
    (hPQ : S.pqKEM.Correct) (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂) :
    Experiment.advantage (tls13HybridFSExperiment S A false) (tls13HybridFSExperiment S A true) ≤
      min
        (Experiment.succProbability
          (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
            (fun pk _ m σ => S.sigVerify pk m σ) freshMessage
            (hybridToSigForger S sampleExp A.toHybridMitm)) +
        Experiment.succProbability
          (hybridCollisionExperiment S (hybridToCVCRHF S sampleExp A.toHybridMitm)) +
        (Experiment.advantage
           (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp A.toHybridMitm
             (hybridFSCont S A)) false)
           (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp A.toHybridMitm
             (hybridFSCont S A)) true) +
         PRF.advantage (S.extractHybrid S.derivedEarly)
           (hybridToDualPRFLeft S sampleExp A.toHybridMitm (hybridFSCont S A)) +
         PRF.advantage (fun k p => S.expand k p.1 p.2)
           (hybridToHsExpandPRF S sampleExp A.toHybridMitm (hybridFSCont S A))) +
        (KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.extractZero
           (PMF.uniformOfFintype K)
           (fun _ k => ProbComp.eval (hybridFSToMsExtractKDF S sampleExp A k)) +
         PRF.advantage (fun k p => S.expand k p.1 p.2) (hybridFSToApExpandPRF S sampleExp A)) +
        (Experiment.advantage
           (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp A.toHybridMitm
             (hybridFSIdealCont S A)) false)
           (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp A.toHybridMitm
             (hybridFSIdealCont S A)) true) +
         PRF.advantage (S.extractHybrid S.derivedEarly)
           (hybridToDualPRFLeft S sampleExp A.toHybridMitm (hybridFSIdealCont S A)) +
         PRF.advantage (fun k p => S.expand k p.1 p.2)
           (hybridToHsExpandPRF S sampleExp A.toHybridMitm (hybridFSIdealCont S A))) +
        6 * δ)
        (Experiment.succProbability
          (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
            (fun pk _ m σ => S.sigVerify pk m σ) freshMessage
            (hybridToSigForger S sampleExp A.toHybridMitm)) +
        Experiment.succProbability
          (hybridCollisionExperiment S (hybridToCVCRHF S sampleExp A.toHybridMitm)) +
        (ddhAdvantage q S.g (hybridToDDH S A.toHybridMitm (hybridFSCont S A)) +
         KDF.dualPRFSecondAdv (S.extractHybrid S.derivedEarly)
           (hybridToDualPRFRight S sampleExp A.toHybridMitm (hybridFSCont S A)) +
         PRF.advantage (fun k p => S.expand k p.1 p.2)
           (hybridToHsExpandPRF S sampleExp A.toHybridMitm (hybridFSCont S A))) +
        (KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.extractZero
           (PMF.uniformOfFintype K)
           (fun _ k => ProbComp.eval (hybridFSToMsExtractKDF S sampleExp A k)) +
         PRF.advantage (fun k p => S.expand k p.1 p.2) (hybridFSToApExpandPRF S sampleExp A)) +
        (ddhAdvantage q S.g (hybridToDDH S A.toHybridMitm (hybridFSIdealCont S A)) +
         KDF.dualPRFSecondAdv (S.extractHybrid S.derivedEarly)
           (hybridToDualPRFRight S sampleExp A.toHybridMitm (hybridFSIdealCont S A)) +
         PRF.advantage (fun k p => S.expand k p.1 p.2)
           (hybridToHsExpandPRF S sampleExp A.toHybridMitm (hybridFSIdealCont S A))) +
        6 * δ) :=
  le_min (S.tls13Hybrid_fs_adv_le_pq hPQ sampleExp hExp A)
    (S.tls13Hybrid_fs_adv_le_trad hPQ hg sampleExp hExp A)

omit [NeZero q] [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype D]
  [DecidableEq Sig] [Inhabited Sig] in
private theorem hybridBind_fkIdeal_le_macForge (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    Game.succProbability (KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ())
      (PMF.uniformOfFintype K) (fun _ fk => ProbComp.eval (hybridBindToFkKDF S sampleExp M fk))) ≤
    Experiment.succProbability
      (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
        (fun fk d tag => decide (tag = S.mac fk d))
        (hybridBindToMACChoose S sampleExp M) (hybridBindToMACGuess S M)) := by
  simp only [Experiment.succProbability, KeyDerivation.idealOutput, PMF.bind_const,
    hybridBindToFkKDF, hybridRunMatchedStage, hybridRunMatchedInput, hybridBindCont,
    oneTimeForgeExperiment, hybridBindToMACChoose, hybridBindToMACGuess, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
  repeat refine Game.succProbability_bind_mono_on_support _ fun _ _ => ?_
  split_ifs
  · simp [Game.succProbability, ProbComp.eval_pure]
  · simp only [ProbComp.eval_bind, pmf_norm]
    repeat refine Game.succProbability_bind_mono_on_support _ fun _ _ => ?_
    split_ifs
    · simp [Game.succProbability, ProbComp.eval_pure]
    · simp only [Game.succProbability, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_apply,
        freshPair, List.mem_singleton, Prod.mk.injEq, Bool.true_eq, Bool.and_eq_true,
        decide_eq_true_eq]
      split_ifs <;> simp_all

omit [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype K] [Nonempty K]
  [Fintype D] in
private theorem hybridBind_pointSplit (hPQ : S.pqKEM.Correct) (sampleExp : ProbComp (ZMod q))
    {δ : ℝ≥0} (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    Experiment.succProbability (tls13HybridTranscriptBindingExperiment S M) ≤
    (Experiment.succProbability
      (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
        (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (hybridToSigForger S sampleExp M)) +
     Experiment.succProbability (hybridCollisionExperiment S (hybridToBindCRHF S sampleExp M)) +
     2 * δ) +
    Experiment.succProbability
      (ddhRealExperiment q S.g (hybridToDDH S M (hybridBindCont S))) := by
  have hBindEq : ProbComp.eval (tls13HybridTranscriptBindingExperiment S M) =
      (ProbComp.eval (hybridPrefix S ($ᵗ ZMod q) M)).bind fun o =>
        PMF.pure (match S.clientFinish o.pk o.pqSK o.x o.ch o.flightC with
          | none => false | some (tC, _) => decide (tC ≠ o.tS)) := by
    simp only [tls13HybridTranscriptBindingExperiment, hybridPrefix, ProbComp.eval_bind,
      ProbComp.eval_pure, pmf_norm]
    peel_binds _ _ _ _ _ _ _ _ _
    cases S.clientFinish _ _ _ _ _ <;> simp [pmf_norm]
  have hCRHFEq : ProbComp.eval (hybridCollisionExperiment S (hybridToBindCRHF S sampleExp M)) =
      (ProbComp.eval (hybridPrefix S sampleExp M)).bind fun o => PMF.pure (o.bindCollision S) := by
    simp only [hybridCollisionExperiment, hybridToBindCRHF, hybridPrefix, clientInit,
      HybridPrefixOut.bindCollision, HybridPrefixOut.tCV_C, HybridPrefixOut.tFin_C,
      TLS13HybridScheme.cvHash, TLS13HybridScheme.finHash, pmf_norm]
    peel_binds k pqK x y rC rS p₁ sr p₂
    rcases sr with ⟨flS, tS, ksS⟩
    by_cases h : (⟨⟨rC, pqK.1, x • S.g⟩, p₂.1.sh, p₂.1.ee, p₂.1.cert⟩ :
        HybridCVTranscript PQPK PQCT G R Aux) = tS.fin.cv <;>
      simp only [h, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, ProbComp.eval_pure,
        pmf_norm]
    exact congrArg PMF.pure (by grind)
  have hMatchedBindEq := matchedPrefix_eq_ddhReal S M (hybridBindCont S)
    (fun o => PMF.pure (match S.clientFinish o.pk o.pqSK o.x o.ch o.flightC with
      | none => false | some _ => decide (S.finHash o.tFin_C ≠ S.finHash o.tS.fin)))
    fun pk sk pqPK pqSK pqCT ssPQ x y rC rS sig cvC finC st₂ hpq henc => by
      simp only [hybridBindCont, HybridPrefixOut.tFin_C, HybridPrefixOut.tCV_C,
        clientFinish_on_matched S hPQ hpq henc, ProbComp.eval_pure]
      cases S.sigVerify pk _ cvC <;> cases decide (finC = S.mac _ _) <;>
        simp only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
          Bool.false_eq_true, ↓reduceIte]
      exact congrArg PMF.pure (by grind)
  simp only [Experiment.succProbability, hBindEq, eval_forgeExperiment_hybridToSigForger, hCRHFEq,
    ← hMatchedBindEq, ← apply_ite PMF.pure]
  let g12 (o : HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂) :=
    o.sigForged S || o.bindCollision S
  refine (Game.succProbability_bind_pure_le_add _ (g₁ := g12) ?_).trans
    (add_le_add ((Game.succProbability_le_add_of_advantage_le
      (Game.advantage_bind_le_of_closeTo (closeTo_hybridPrefix S sampleExp hExp M)
        fun o => PMF.pure (g12 o))).trans
      (add_le_add (Game.succProbability_bind_pure_le_add _ (f := g12) fun _ _ h =>
        (Bool.or_eq_true _ _).mp h) le_rfl)) le_rfl)
  intro o ho htrue
  unfold hybridPrefix at ho
  supp_cases ho with ⟨keys, _, pqKeys, hpqKeys, x, y, rC, rS, ⟨ch', st₁⟩, _, sr, hsr,
    ⟨⟨shC, eeC, certC, cvC, finC⟩, st₂⟩, _, rfl⟩
  unfold serverRespond at hsr
  supp_cases hsr with ⟨enc, henc, sig, _, rfl⟩
  dsimp only [HybridPrefixOut.tCV_C, HybridPrefixOut.tFin_C, clientFinish] at htrue ⊢
  cases hdec : S.pqKEM.decaps pqKeys.2 shC.pqCT with
  | none => simp [hdec] at htrue
  | some ssPQ =>
    simp only [hdec] at htrue ⊢
    split_ifs at htrue with hok
    obtain ⟨hsig, hfinC⟩ := Bool.and_eq_true _ _ |>.mp hok
    by_cases hcv : (⟨S.clientInit rC pqKeys.1 x, shC, eeC, certC⟩ :
        HybridCVTranscript PQPK PQCT G R Aux) =
        ⟨ch', ⟨rS, enc.1, y • S.g⟩, S.serverEE, S.serverCert⟩
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := HybridCVTranscript.mk.inj hcv
      have hss : ssPQ = enc.2 :=
        Option.some.inj (hdec.symm.trans (hPQ pqKeys hpqKeys enc henc))
      subst hss
      rcases S.tls13Hybrid_transcriptBinding_dichotomy
          (by simpa only [deriveKeySchedule, clientInit, smul_smul, mul_comm x y] using
            of_decide_eq_true hfinC)
          rfl (of_decide_eq_true htrue) with hcol | ⟨hh, _⟩
      · exact Or.inl (by simp [g12, HybridPrefixOut.bindCollision, HybridPrefixOut.tCV_C,
          HybridPrefixOut.tFin_C, hcol.1, hcol.2, TLS13HybridScheme.finHash])
      · exact Or.inr (by simp [hok, hh])
    · rcases S.badCV_dichotomy hcv with hcol | hmsg
      · exact Or.inl (by simp [g12, HybridPrefixOut.bindCollision, HybridPrefixOut.tCV_C,
          hcv, hcol])
      · exact Or.inl (by simp [g12, HybridPrefixOut.sigForged, HybridPrefixOut.tCV_C, hsig, hmsg])

omit [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype D] in
private theorem hybridBind_reduce_to_matched (hPQ : S.pqKEM.Correct)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) {bMatch : ℝ≥0}
    (hHop : Game.advantage
      (ProbComp.eval (ddhRealExperiment q S.g (hybridToDDH S M (hybridBindCont S))))
      (ProbComp.eval (hybridUniformHsStage S sampleExp M (hybridBindCont S))) ≤ bMatch) :
    Experiment.succProbability (tls13HybridTranscriptBindingExperiment S M) ≤
      Experiment.succProbability
        (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
          (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (hybridToSigForger S sampleExp M)) +
      Experiment.succProbability (hybridCollisionExperiment S (hybridToBindCRHF S sampleExp M)) +
      2 * δ + bMatch +
      KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
        (fun sHTS => S.expand sHTS .finished S.emptyHash) (PMF.uniformOfFintype K)
        (fun _ fk => ProbComp.eval (hybridBindToFkKDF S sampleExp M fk)) +
      Experiment.succProbability
        (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
          (fun fk d tag => decide (tag = S.mac fk d))
          (hybridBindToMACChoose S sampleExp M) (hybridBindToMACGuess S M)) := by
  let gFkReal := KeyDerivation.realOutput (PMF.uniformOfFintype K) (fun _ => ())
    (fun sHTS => S.expand sHTS .finished S.emptyHash)
    (fun _ fk => ProbComp.eval (hybridBindToFkKDF S sampleExp M fk))
  let gFkIdeal := KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ())
    (PMF.uniformOfFintype K) (fun _ fk => ProbComp.eval (hybridBindToFkKDF S sampleExp M fk))
  have hFkReal : ProbComp.eval (hybridUniformHsStage S sampleExp M (hybridBindCont S)) =
      gFkReal := by
    rw [eval_hybridUniformHsStage_drop_dHS S sampleExp M _ fun _ _ _ _ _ _ _ => rfl]
    simp only [gFkReal, KeyDerivation.realOutput, hybridBindToFkKDF, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    pmf_swap
  have hTail : Experiment.succProbability
      (ddhRealExperiment q S.g (hybridToDDH S M (hybridBindCont S))) ≤
      bMatch + KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
        (fun sHTS => S.expand sHTS .finished S.emptyHash) (PMF.uniformOfFintype K)
        (fun _ fk => ProbComp.eval (hybridBindToFkKDF S sampleExp M fk)) +
      Experiment.succProbability
        (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
          (fun fk d tag => decide (tag = S.mac fk d))
          (hybridBindToMACChoose S sampleExp M) (hybridBindToMACGuess S M)) := by
    have hAdv : Game.advantage
        (ProbComp.eval (ddhRealExperiment q S.g (hybridToDDH S M (hybridBindCont S))))
        gFkIdeal ≤
        bMatch + KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
          (fun sHTS => S.expand sHTS .finished S.emptyHash) (PMF.uniformOfFintype K)
          (fun _ fk => ProbComp.eval (hybridBindToFkKDF S sampleExp M fk)) := by
      game_trans [gFkReal] using [hFkReal ▸ hHop, le_rfl]
      exact le_of_eq (by simp only [gFkReal, gFkIdeal, KeyDerivation.advantage])
    refine (Game.succProbability_le_add_of_advantage_le hAdv).trans ?_
    exact (add_le_add (hybridBind_fkIdeal_le_macForge S sampleExp M) le_rfl).trans_eq (by ac_rfl)
  refine (hybridBind_pointSplit S hPQ sampleExp hExp M).trans
    ((add_le_add le_rfl hTail).trans_eq ?_)
  ring

omit [DecidableEq PQSS] in
/-- **PQ-Leg Active Transcript-Binding Bound (`tls13Hybrid_transcriptBinding_adv_le_pq`)**:
active MITM transcript disagreement probability bounded via PQ KEM IND-CPA + Left-Slot Dual-PRF
(plus 1-time Sig, CRHF, Expand PRF, `finished_key` KDF, and 1-time `Finished` MAC). -/
theorem tls13Hybrid_transcriptBinding_adv_le_pq
    (hPQ : S.pqKEM.Correct) (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    Experiment.succProbability (tls13HybridTranscriptBindingExperiment S M) ≤
      Experiment.succProbability
        (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
          (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (hybridToSigForger S sampleExp M)) +
      Experiment.succProbability (hybridCollisionExperiment S (hybridToBindCRHF S sampleExp M)) +
      Experiment.advantage
        (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp M (hybridBindCont S)) false)
        (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp M (hybridBindCont S)) true) +
      PRF.advantage (S.extractHybrid S.derivedEarly)
        (hybridToDualPRFLeft S sampleExp M (hybridBindCont S)) +
      PRF.advantage (fun k p => S.expand k p.1 p.2)
        (hybridToHsExpandPRF S sampleExp M (hybridBindCont S)) +
      KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
        (fun sHTS => S.expand sHTS .finished S.emptyHash) (PMF.uniformOfFintype K)
        (fun _ fk => ProbComp.eval (hybridBindToFkKDF S sampleExp M fk)) +
      Experiment.succProbability
        (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
          (fun fk d tag => decide (tag = S.mac fk d))
          (hybridBindToMACChoose S sampleExp M) (hybridBindToMACGuess S M)) +
      4 * δ := by
  refine (hybridBind_reduce_to_matched S hPQ sampleExp hExp M
    (matchedReal_to_uniformHs_pq_adv_le S sampleExp hExp M (hybridBindCont S))).trans_eq ?_
  ring

omit [Nonempty PQSS] in
/-- **Classical-Leg Active Transcript-Binding Bound (`tls13Hybrid_transcriptBinding_adv_le_trad`)**:
active MITM transcript disagreement probability bounded via Classical DDH + Right-Slot Dual-PRF
(plus 1-time Sig, CRHF, Expand PRF, `finished_key` KDF, and 1-time `Finished` MAC). -/
theorem tls13Hybrid_transcriptBinding_adv_le_trad
    (hPQ : S.pqKEM.Correct) (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    Experiment.succProbability (tls13HybridTranscriptBindingExperiment S M) ≤
      Experiment.succProbability
        (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
          (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (hybridToSigForger S sampleExp M)) +
      Experiment.succProbability (hybridCollisionExperiment S (hybridToBindCRHF S sampleExp M)) +
      ddhAdvantage q S.g (hybridToDDH S M (hybridBindCont S)) +
      KDF.dualPRFSecondAdv (S.extractHybrid S.derivedEarly)
        (hybridToDualPRFRight S sampleExp M (hybridBindCont S)) +
      PRF.advantage (fun k p => S.expand k p.1 p.2)
        (hybridToHsExpandPRF S sampleExp M (hybridBindCont S)) +
      KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
        (fun sHTS => S.expand sHTS .finished S.emptyHash) (PMF.uniformOfFintype K)
        (fun _ fk => ProbComp.eval (hybridBindToFkKDF S sampleExp M fk)) +
      Experiment.succProbability
        (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
          (fun fk d tag => decide (tag = S.mac fk d))
          (hybridBindToMACChoose S sampleExp M) (hybridBindToMACGuess S M)) +
      4 * δ := by
  refine (hybridBind_reduce_to_matched S hPQ sampleExp hExp M
    (matchedReal_to_uniformHs_trad_adv_le S hg sampleExp hExp M (hybridBindCont S))).trans_eq ?_
  ring

/-- **Best-of-Both-Worlds Active Transcript-Binding Minimum Bound**: minimum of the PQ-leg and
classical-leg transcript-binding bounds. -/
theorem tls13Hybrid_transcriptBinding_adv_le_min
    (hPQ : S.pqKEM.Correct) (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    Experiment.succProbability (tls13HybridTranscriptBindingExperiment S M) ≤
      min
        (Experiment.succProbability
          (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
            (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (hybridToSigForger S sampleExp M)) +
        Experiment.succProbability (hybridCollisionExperiment S (hybridToBindCRHF S sampleExp M)) +
        Experiment.advantage
          (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp M (hybridBindCont S)) false)
          (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp M (hybridBindCont S)) true) +
        PRF.advantage (S.extractHybrid S.derivedEarly)
          (hybridToDualPRFLeft S sampleExp M (hybridBindCont S)) +
        PRF.advantage (fun k p => S.expand k p.1 p.2)
          (hybridToHsExpandPRF S sampleExp M (hybridBindCont S)) +
        KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
          (fun sHTS => S.expand sHTS .finished S.emptyHash) (PMF.uniformOfFintype K)
          (fun _ fk => ProbComp.eval (hybridBindToFkKDF S sampleExp M fk)) +
        Experiment.succProbability
          (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
            (fun fk d tag => decide (tag = S.mac fk d))
            (hybridBindToMACChoose S sampleExp M) (hybridBindToMACGuess S M)) +
        4 * δ)
        (Experiment.succProbability
          (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
            (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (hybridToSigForger S sampleExp M)) +
        Experiment.succProbability (hybridCollisionExperiment S (hybridToBindCRHF S sampleExp M)) +
        ddhAdvantage q S.g (hybridToDDH S M (hybridBindCont S)) +
        KDF.dualPRFSecondAdv (S.extractHybrid S.derivedEarly)
          (hybridToDualPRFRight S sampleExp M (hybridBindCont S)) +
        PRF.advantage (fun k p => S.expand k p.1 p.2)
          (hybridToHsExpandPRF S sampleExp M (hybridBindCont S)) +
        KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
          (fun sHTS => S.expand sHTS .finished S.emptyHash) (PMF.uniformOfFintype K)
          (fun _ fk => ProbComp.eval (hybridBindToFkKDF S sampleExp M fk)) +
        Experiment.succProbability
          (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
            (fun fk d tag => decide (tag = S.mac fk d))
            (hybridBindToMACChoose S sampleExp M) (hybridBindToMACGuess S M)) +
        4 * δ) :=
  le_min (S.tls13Hybrid_transcriptBinding_adv_le_pq hPQ sampleExp hExp M)
    (S.tls13Hybrid_transcriptBinding_adv_le_trad hPQ hg sampleExp hExp M)

end SecurityProofs

end TLS13HybridScheme

end Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid
