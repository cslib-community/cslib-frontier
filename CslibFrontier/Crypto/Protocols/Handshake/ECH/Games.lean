/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Protocols.HPKE.BaseSecurity
public import CslibFrontier.Crypto.Protocols.Handshake.TLS13Core
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Languages.Probabilistic.Oracle.Norm

/-!
# TLS Encrypted Client Hello (ECH, RFC 9849): Security Games and Defensive Counterexamples

This module defines the canonical `ProbComp` / `OracleComp` / `Experiment` security games for TLS
Encrypted Client Hello (RFC 9849, March 2026) and proves three minimal, machine-checked defensive
counterexample theorems showing what breaks when critical RFC 9849 checks are omitted:

1. **SNI privacy / backend indistinguishability (`echSniPrivacyExperiment`):** active two-stage
   CCA game in which an on-path adversary queries a client-facing server's ECH trial-decryption
   oracle (fixed to `echInfo = "tls ech\0" || ECHConfig`, RFC 9849 §7.1), chooses two candidate
   padded `EncodedClientHelloInner` targets `(inner₀, inner₁)` plus authenticated outer header
   `outerAAD`, receives `(enc*, ct*)` sealing `if bit then inner₁ else inner₀`, and continues
   querying the trial-decryption oracle on all tuples except `(enc*, outerAAD, ct*)`.
2. **GREASE indistinguishability (`echGreaseExperiment`):** real ECH outer payload `(enc, ct)`
   (RFC 9849 §6.1) versus GREASE ECH outer payload `(enc_grease, rand_payload)` (RFC 9849 §6.2.1)
   under an explicit `(inner, outerAAD)` admissibility predicate `valid` (required when
   instantiating `HPKESuiteParams.toWordAEAD`, which falls back to `[]` on non-byte-aligned
   inputs), together with the companion one-time AEAD ciphertext-pseudorandomness
   (`aeadIndDollarExperiment`) and KEM encapsulation-distribution (`kemEncDistExperiment`) games.
   Model boundaries: `outerAAD` is chosen before `E.encaps`; `config_id`, cipher suite, and
   `ServerHello` are omitted.
3. **Active-downgrade detection (`echDowngradeExperiment`, `echRejectDowngradeExperiment`):**
   active MitM games modeling standalone `accept_confirmation` verification over RFC 8446 framed
   `ClientHelloInner || zeroed(ServerHello)` transcripts (RFC 9849 §§6.1.4, 7.2), both with an
   honest backend confirmation query (`shC ≠ shS`) and under ECH rejection / stripping (zero
   honest backend queries, omitting `(enc, ct)`). Neither game models `ech_required`,
   `retry_configs`, or TLS 1.3 `Finished` verification.
4. **Paired defensive missing-check models and counterexample theorems:**
   * `echClientPostSHStep` and `echStrippedFallbackExperiment`: models the post-`ServerHello`
     confirmation and fallback state transition (RFC 9849 §6.1.4), contrasting a strict
     `ech_required` client (`echStrippedFallback_strict_eq_zero`, probability `0`) and a blind
     confirmation gate (`echStrippedFallback_uncheckedGate_eq_zero`, inner-vs-outer transcript
     `Finished` abort, probability `0`) against a permissive outer-fallback client
     (`echStrippedFallback_permissive_eq_one`, silent fallback to `ClientHelloOuter` with
     probability `1` when tags mismatch).
   * `missing_transcript_binding_downgrade_tamper`: omitting `transcript_ech_conf` from
     `accept_confirmation` lets an active MitM transplant a genuine 8-byte confirmation tag onto a
     tampered `ServerHello` (`shC ≠ shS`) with exact success probability `1`.
   * `missing_padding_sni_distinguisher`: omitting RFC 9849 §6.1.3 equal-length padding lets a
     zero-query passive observer distinguish distinct-length backend SNIs with exact advantage `1`.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.ECH.ECHSniChoice`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ECHSniQuery`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ECHSniAdv`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echOpenFn`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echPhase1Oracle`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echPhase2Oracle`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echEqualLengthValid`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echSniPrivacyExperiment`: active ECH SNI privacy /
  backend indistinguishability game.
* `Cslib.Crypto.Protocols.Handshake.ECH.ECHGreaseChoice`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ECHGreaseAdv`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echByteAlignedValid`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echGreaseExperiment`,
  `Cslib.Crypto.Protocols.Handshake.ECH.AEADIndDollarAdv`,
  `Cslib.Crypto.Protocols.Handshake.ECH.aeadIndDollarExperiment`,
  `Cslib.Crypto.Protocols.Handshake.ECH.kemEncDistExperiment`: GREASE ECH indistinguishability
  and companion component games.
* `Cslib.Crypto.Protocols.Handshake.ECH.ECHAcceptConfScheme`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ECHServerHello`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ECHDowngradeMitm`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ECHRejectMitm`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echTranscriptCollisionExperiment`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echDowngradeExperiment`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echRejectDowngradeExperiment`: `accept_confirmation`
  active-downgrade detection games.
* `Cslib.Crypto.Protocols.Handshake.ECH.ECHPostSHOutcome`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ECHClientPolicy`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echClientPostSHStep`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echStrippedFallbackExperiment`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echUnboundDowngradeExperiment`,
  `Cslib.Crypto.Protocols.Handshake.ECH.replayConfTamperMitm`,
  `Cslib.Crypto.Protocols.Handshake.ECH.unpaddedLengthDistinguisher`: post-`ServerHello` fallback
  state transition and minimal broken-check experiments / counterexample adversaries.

## Main results

* `Cslib.Crypto.Protocols.Handshake.ECH.ECHAcceptConfScheme.clientVerifyConf_backendConfirm`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ECHAcceptConfScheme.clientVerifyConf_eq_false_of_ne`:
  honest backend `accept_confirmation` always passes client verification, and mismatched tags are
  rejected.
* `Cslib.Crypto.Protocols.Handshake.ECH.echStrippedFallback_strict_eq_zero`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echStrippedFallback_uncheckedGate_eq_zero`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echStrippedFallback_permissive_eq_one`: post-`ServerHello`
  fallback contrast separating strict `ech_required` aborts and unchecked-gate transcript
  mismatches from permissive silent fallback to `ClientHelloOuter`.
* `Cslib.Crypto.Protocols.Handshake.ECH.missing_transcript_binding_downgrade_tamper`: exact
  probability-`1` `ServerHello` tampering downgrade when `transcript_ech_conf` binding is omitted.
* `Cslib.Crypto.Protocols.Handshake.ECH.missing_padding_sni_distinguisher`: exact advantage-`1`
  SNI distinguisher when RFC 9849 §6.1.3 equal-length padding is omitted.

## References

* E. Rescorla, K. Oku, N. Sullivan, and C. A. Wood, *TLS Encrypted Client Hello*, IETF RFC 9849,
  March 2026, Sections 5.2, 6.1, 6.1.3, 6.1.4, 6.2.1, 7.1, 7.2, 10.1, 10.9, 10.10.4, 10.11, and
  10.12.3.
-/

public section

namespace Cslib.Crypto.Protocols.Handshake.ECH

open Cslib Cslib.BitString Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.HPKE
open Cslib.Crypto.Protocols.Handshake
open scoped NNReal

/-! ### 1. ECH SNI Privacy / Backend Indistinguishability Game (RFC 9849 §§6.1, 7.1, 10.1) -/

/-- Phase-1 challenge output of an ECH SNI-privacy / backend-indistinguishability adversary. -/
structure ECHSniChoice where
  /-- First candidate padded `EncodedClientHelloInner` (`bit = false`). -/
  inner₀ : List Bool
  /-- Second candidate padded `EncodedClientHelloInner` (`bit = true`). -/
  inner₁ : List Bool
  /-- Authenticated `ClientHelloOuter` header metadata (`aad`). -/
  outerAAD : List Bool
  /-- Saved adversary state passed from Phase 1 to Phase 2. -/
  state : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `ECHSniChoice`. -/
enc_structure encECHSniChoice : ECHSniChoice where
  inner₀ : encBits, inner₁ : encBits, outerAAD : encBits, state : encBits

/-- Trial-decryption query `(enc, outerAAD, ct)` submitted to the ECH client-facing server oracle
(the HPKE `info = "tls ech\0" || ECHConfig` is fixed by the server's `ECHConfig`, RFC 9849 §7.1).
-/
structure ECHSniQuery where
  /-- Encapsulated HPKE ephemeral key `enc`. -/
  enc : List Bool
  /-- Authenticated `ClientHelloOuter` header metadata (`aad`). -/
  outerAAD : List Bool
  /-- Encrypted `EncodedClientHelloInner` payload `ct`. -/
  ct : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding and total decoder of `ECHSniQuery`. -/
dec_structure encECHSniQuery decECHSniQuery : ECHSniQuery where
  enc : Decoder.bits, outerAAD : Decoder.bits, ct : Decoder.bits

/-- Two-stage adaptive CCA adversary for ECH SNI privacy / backend indistinguishability. -/
structure ECHSniAdv where
  /-- Phase 1: given the server's ECH public key `pk`, query trial decryption and choose two
  candidate inner `ClientHello`s plus shared outer metadata. -/
  choose : List Bool → FunctionOracleComp Unit ECHSniChoice
  /-- Phase 2: given `(state, enc*, ct*)`, query trial decryption (excluding the challenge) and
  guess which backend target was encrypted. -/
  guess : List Bool → List Bool → List Bool → FunctionOracleComp Unit Bool

/-- Standard RFC 9849 §6.1.3 equal-length admissibility predicate on padded inner `ClientHello`s. -/
@[expose] def echEqualLengthValid (m₀ m₁ : List Bool) : Bool :=
  decide (m₀.length = m₁.length)

/-- Word-level ECH client-facing server decryption on an unpacked `ECHSniQuery` under fixed
`echInfo = "tls ech\0" || ECHConfig`. -/
@[expose] def echOpenFn
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfo sk : List Bool) (q : ECHSniQuery) : Option (List Bool) :=
  hpkeBaseOpenFn E ks aead sk ⟨q.enc, echInfo, q.outerAAD, q.ct⟩

/-- Stateless Phase-1 trial-decryption oracle for ECH SNI privacy. -/
@[expose] def echPhase1Oracle
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfo sk : List Bool) (req : Unit × List Bool) : List Bool :=
  encSilentOption encBits (echOpenFn E ks aead echInfo sk (decECHSniQuery.decode req.2))

/-- Stateless Phase-2 trial-decryption oracle for ECH SNI privacy, rejecting the exact challenge
triple `(enc*, outerAAD*, ct*)`. -/
@[expose] def echPhase2Oracle
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfo sk encStar aadStar ctStar : List Bool) (req : Unit × List Bool) : List Bool :=
  let q := decECHSniQuery.decode req.2
  if q == ⟨encStar, aadStar, ctStar⟩ then []
  else encSilentOption encBits (echOpenFn E ks aead echInfo sk q)

/-- **ECH SNI privacy / backend indistinguishability experiment (RFC 9849 §§6.1, 7.1, 10.1):**
samples `(pk, sk) ← E.keyGen`, runs Phase 1 of `A` against the server's ECH trial-decryption oracle
under fixed `echInfo`, checks `validInner choice.inner₀ choice.inner₁`, seals the challenge inner
`ClientHello` using single-shot Base-mode HPKE, and runs Phase 2 of `A` against the punctured
trial-decryption oracle.

Model boundaries: single-shot HPKE `SealBase` binds `choice.outerAAD` chosen prior to `E.encaps`
(whereas RFC 9849 §6.1.1 includes `enc` inside the serialized `ClientHelloOuterAAD`); `ServerHello`
and `accept_confirmation` are omitted; and instantiating `ks` with
`HPKESuiteParams.toWordKeySchedule` passes `bitsToBytesISO echInfo` (appending a `0x80` sentinel
byte to byte-aligned `echInfo`, tracked in `#18314`). `enc` remains authenticated via the KEM
context and the Phase-2 exclusion tuple `(enc*, outerAAD*, ct*)`. -/
@[expose] noncomputable def echSniPrivacyExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfo : List Bool) (validInner : List Bool → List Bool → Bool)
    (A : ECHSniAdv) (bit : Bool) : Experiment := do
  let keys ← E.keyGen
  let choice ← (A.choose keys.1).run fun req =>
    pure (echPhase1Oracle E ks aead echInfo keys.2 req)
  if validInner choice.inner₀ choice.inner₁ then
    let encOut ← E.encaps keys.1
    let kn := ks encOut.2 echInfo
    let ctStar := aead.encrypt kn.1 (if bit then choice.inner₁ else choice.inner₀)
      choice.outerAAD kn.2
    (A.guess choice.state encOut.1 ctStar).run fun req =>
      pure (echPhase2Oracle E ks aead echInfo keys.2 encOut.1 choice.outerAAD ctStar req)
  else
    return false

/-! ### 2. GREASE ECH Indistinguishability Game (RFC 9849 §§6.2.1, 10.10.4) -/

/-- Phase-1 output of a GREASE ECH distinguisher choosing an inner `ClientHello` and outer AAD. -/
structure ECHGreaseChoice where
  /-- Padded `EncodedClientHelloInner` bit string. -/
  inner : List Bool
  /-- Authenticated `ClientHelloOuter` header metadata (`aad`). -/
  outerAAD : List Bool
  /-- Saved adversary state passed to the distinguishing phase. -/
  state : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `ECHGreaseChoice`. -/
enc_structure encECHGreaseChoice : ECHGreaseChoice where
  inner : encBits, outerAAD : encBits, state : encBits

/-- Two-stage passive distinguisher between real ECH and GREASE ECH outer payloads. -/
structure ECHGreaseAdv where
  /-- Phase 1: given `pk`, choose `(inner, outerAAD, state)`. -/
  choose : List Bool → ProbComp ECHGreaseChoice
  /-- Phase 2: given `(state, enc, payload)`, output a distinguishing bit. -/
  guess : List Bool → List Bool → List Bool → ProbComp Bool

/-- Byte-alignment admissibility predicate on `(inner, outerAAD)` for word-level AEAD games
instantiated with `HPKESuiteParams.toWordAEAD` (whose `encrypt` returns `[]` on non-byte-aligned
inputs). -/
@[expose] def echByteAlignedValid (inner outerAAD : List Bool) : Bool :=
  decide (inner.length % 8 = 0 ∧ outerAAD.length % 8 = 0)

/-- **GREASE ECH indistinguishability experiment (RFC 9849 §§6.2.1, 10.10.4):**
checks `valid choice.inner choice.outerAAD` (returning `false` in both worlds when invalid); when
admissible, world `grease = false` outputs a real HPKE-encrypted ECH `(enc, ct)` for
`choice.inner`, and world `grease = true` outputs a GREASE ECH pair `(enc_grease, rand_payload)`
drawn from `sampleGreaseEnc` and `BitString.sampleList (ctLen choice.inner.length)`.

Model boundaries: `choice.outerAAD` is chosen before `E.encaps` (unlike RFC 9849 §6.1.1, which
embeds `enc` into `ClientHelloOuterAAD`); `config_id`, cipher suite, and `ServerHello` are
omitted; and instantiating `ks` with `HPKESuiteParams.toWordKeySchedule` appends a `0x80` sentinel
byte via `bitsToBytesISO` (`#18314`). -/
@[expose] noncomputable def echGreaseExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfo : List Bool) (sampleGreaseEnc : ProbComp (List Bool)) (ctLen : ℕ → ℕ)
    (valid : List Bool → List Bool → Bool)
    (A : ECHGreaseAdv) (grease : Bool) : Experiment := do
  let keys ← E.keyGen
  let choice ← A.choose keys.1
  if valid choice.inner choice.outerAAD then
    if grease then
      let encG ← sampleGreaseEnc
      let payG ← BitString.sampleList (ctLen choice.inner.length)
      A.guess choice.state encG payG
    else
      let encOut ← E.encaps keys.1
      let kn := ks encOut.2 echInfo
      let ct := aead.encrypt kn.1 choice.inner choice.outerAAD kn.2
      A.guess choice.state encOut.1 ct
  else
    return false

/-- Two-stage adversary for one-time nonce-based AEAD ciphertext pseudorandomness (`IND$-CPA`). -/
structure AEADIndDollarAdv where
  /-- Phase 1: choose `(inner, outerAAD, state)`. -/
  choose : ProbComp ECHGreaseChoice
  /-- Phase 2: given `(state, ct)`, distinguish real encryption from a uniform ciphertext string. -/
  guess : List Bool → List Bool → ProbComp Bool

/-- **One-time nonce-based AEAD `IND$-CPA` benchmark game (not a reduction):** checks
`valid choice.inner choice.outerAAD` (returning `false` in both worlds when invalid); when
admissible, world `false` encrypts `choice.inner` under `(k, n) ← sampleKN`, and world `true`
draws a uniform bit string of length `ctLen choice.inner.length`. -/
@[expose] noncomputable def aeadIndDollarExperiment
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKN : ProbComp (List Bool × List Bool)) (ctLen : ℕ → ℕ)
    (valid : List Bool → List Bool → Bool)
    (A : AEADIndDollarAdv) (ideal : Bool) : Experiment := do
  let choice ← A.choose
  if valid choice.inner choice.outerAAD then
    if ideal then
      let ctRand ← BitString.sampleList (ctLen choice.inner.length)
      A.guess choice.state ctRand
    else
      let kn ← sampleKN
      let ct := aead.encrypt kn.1 choice.inner choice.outerAAD kn.2
      A.guess choice.state ct
  else
    return false

/-- **KEM encapsulation-distribution benchmark game (not a reduction):** distinguishes a real
encapsulation `enc ← Prod.fst <$> E.encaps pk` (`ideal = false`) from a GREASE encapsulation
`encG ← sampleGreaseEnc` (`ideal = true`), given the recipient public key `pk`. -/
@[expose] noncomputable def kemEncDistExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleGreaseEnc : ProbComp (List Bool))
    (D : List Bool → List Bool → ProbComp Bool) (ideal : Bool) : Experiment := do
  let keys ← E.keyGen
  let enc ← if ideal then sampleGreaseEnc else Prod.fst <$> E.encaps keys.1
  D keys.1 enc

/-! ### 3. `accept_confirmation` Active-Downgrade Detection Games (RFC 9849 §§6.1.4, 7.2) -/

/-- `ServerHello` view split into the zeroed-tail prefix body (including the first 24 bytes of
`ServerHello.random` and all handshake fields) and the final 8-byte `ServerHello.random` tail
carrying `accept_confirmation` (RFC 9849 §7.2). -/
structure ECHServerHello (SHPre Tag : Type) where
  /-- Zeroed-tail `ServerHello` body prefix (first 24 random bytes + negotiated parameters). -/
  prefixBody : SHPre
  /-- Final 8 bytes of `ServerHello.random` carrying `accept_confirmation`. -/
  tailTag : Tag
  deriving DecidableEq, Repr

/-- Fixed-parameter `accept_confirmation` scheme (RFC 9849 §§6.1.4, 7.2) stacking directly on
RFC 8446 handshake message framing (`frameHandshakeMessageBytes`) from `TLS13Core`. -/
structure ECHAcceptConfScheme (R Inner SHPre K D Tag : Type) where
  /-- Handshake transcript hash `H`. -/
  hash : List Byte → D
  /-- `HKDF-Extract(0, ClientHelloInner.random)`. -/
  extract : R → K
  /-- `HKDF-Expand-Label(prk, "ech accept confirmation", transcript_ech_conf, 8)`. -/
  expandConf : K → D → Tag
  /-- Serialize `ClientHelloInner` body bytes (embedding `ClientHelloInner.random`). -/
  encodeInner : R → Inner → List Byte
  /-- Serialize zeroed-tail `ServerHello` body bytes. -/
  encodeZeroedSH : SHPre → List Byte
  /-- RFC 8446 24-bit payload length bound for `ClientHelloInner`. -/
  encodeInner_lt : ∀ r i, (encodeInner r i).length < 256 ^ 3
  /-- RFC 8446 24-bit payload length bound for zeroed-tail `ServerHello`. -/
  encodeZeroedSH_lt : ∀ s, (encodeZeroedSH s).length < 256 ^ 3
  /-- Injectivity of zeroed-tail `ServerHello` body serialization. -/
  encodeZeroedSH_injective : Function.Injective encodeZeroedSH

namespace ECHAcceptConfScheme

variable {R Inner SHPre K D Tag : Type} (S : ECHAcceptConfScheme R Inner SHPre K D Tag)

/-- RFC 8446 framed byte transcript `ClientHelloInner || zeroed(ServerHello)` hashed to form
`transcript_ech_conf` (RFC 9849 §7.2). -/
@[expose] def transcriptBytes (r : R) (inner : Inner) (shPre : SHPre) : List Byte :=
  frameHandshakeMessageBytes .clientHello (S.encodeInner r inner) ++
    frameHandshakeMessageBytes .serverHello (S.encodeZeroedSH shPre)

/-- `transcript_ech_conf = H(ClientHelloInner || zeroed(ServerHello))` (RFC 9849 §7.2). -/
@[expose] def transcriptHash (r : R) (inner : Inner) (shPre : SHPre) : D :=
  S.hash (S.transcriptBytes r inner shPre)

/-- `transcriptBytes` is injective in the zeroed-tail `ServerHello` prefix `shPre` (via
`TLS13Core.frameHandshakeMessageBytes_append_inj`). -/
theorem transcriptBytes_injective_shPre (r : R) (inner : Inner) {s₁ s₂ : SHPre}
    (h : S.transcriptBytes r inner s₁ = S.transcriptBytes r inner s₂) : s₁ = s₂ := by
  obtain ⟨_, _, h1⟩ := frameHandshakeMessageBytes_append_inj (S.encodeInner_lt r inner)
    (S.encodeInner_lt r inner) h
  obtain ⟨_, h2, _⟩ := frameHandshakeMessageBytes_append_inj (r₁ := []) (r₂ := [])
    (S.encodeZeroedSH_lt s₁) (S.encodeZeroedSH_lt s₂) (by simpa only [List.append_nil] using h1)
  exact S.encodeZeroedSH_injective h2

/-- Honest backend `accept_confirmation` generation (RFC 9849 §7.2): computes the 8-byte tag from
`ClientHelloInner.random` and `transcript_ech_conf` and places it in `ServerHello.random[24..32]`.
-/
@[expose] def backendConfirm (r : R) (inner : Inner) (shPre : SHPre) :
    ECHServerHello SHPre Tag :=
  ⟨shPre, S.expandConf (S.extract r) (S.transcriptHash r inner shPre)⟩

/-- Honest client `accept_confirmation` verification (RFC 9849 §6.1.4). -/
@[expose] def clientVerifyConf [DecidableEq Tag] (r : R) (inner : Inner)
    (sh : ECHServerHello SHPre Tag) : Bool :=
  decide (sh.tailTag = S.expandConf (S.extract r) (S.transcriptHash r inner sh.prefixBody))

/-- Every honestly confirmed `ServerHello` passes client `accept_confirmation` verification. -/
@[simp, scoped grind =] theorem clientVerifyConf_backendConfirm [DecidableEq Tag]
    (r : R) (inner : Inner) (shPre : SHPre) :
    S.clientVerifyConf r inner (S.backendConfirm r inner shPre) = true := by
  simp [clientVerifyConf, backendConfirm]

/-- Honest client `accept_confirmation` verification rejects any `ServerHello` whose tail tag
differs from the expected confirmation value. -/
theorem clientVerifyConf_eq_false_of_ne [DecidableEq Tag]
    (r : R) (inner : Inner) (sh : ECHServerHello SHPre Tag)
    (hne : sh.tailTag ≠ S.expandConf (S.extract r) (S.transcriptHash r inner sh.prefixBody)) :
    S.clientVerifyConf r inner sh = false := by
  simp [clientVerifyConf, hne]

end ECHAcceptConfScheme

/-- Two-phase active MitM adversary against ECH `accept_confirmation` downgrade detection:
receives one genuine backend `ServerHello` carrying `accept_confirmation` for `shPreS` and tries to
deliver a distinct `ServerHello` `shC ≠ shS` that the client still accepts as ECH-confirmed. -/
structure ECHDowngradeMitm (Inner SHPre Tag St : Type) where
  /-- Phase 1: choose inner context metadata, backend `ServerHello` prefix, and saved state. -/
  phase1 : ProbComp (Inner × SHPre × St)
  /-- Phase 2: given saved state and honest backend `shS`, deliver candidate `shC` to client. -/
  phase2 : St → ECHServerHello SHPre Tag → ProbComp (ECHServerHello SHPre Tag)

/-- Zero-backend-query active MitM adversary attempting to forge ECH acceptance when ECH was
stripped or rejected by the client-facing server. -/
structure ECHRejectMitm (Inner SHPre Tag : Type) where
  /-- Produce candidate inner metadata and forged `ServerHello` without a backend confirmation. -/
  forge : ProbComp (Inner × ECHServerHello SHPre Tag)

/-- Transcript-hash collision-finding experiment for `S.hash`. -/
@[expose] def echTranscriptCollisionExperiment {R Inner SHPre K D Tag : Type}
    (S : ECHAcceptConfScheme R Inner SHPre K D Tag) [DecidableEq D]
    (finder : ProbComp (List Byte × List Byte)) : Experiment := do
  let pair ← finder
  return decide (pair.1 ≠ pair.2 ∧ S.hash pair.1 = S.hash pair.2)

/-- **Active-downgrade tampering detection experiment (RFC 9849 §§6.1.4, 7.2, 10.1):**
samples fresh `r ←$ R` (`ClientHelloInner.random`), runs `M.phase1`, lets the honest backend
produce `shS := S.backendConfirm r inner shPreS`, runs `M.phase2`, and succeeds iff `M` delivers a
modified `shC ≠ shS` that still passes `S.clientVerifyConf r inner shC`. -/
@[expose] noncomputable def echDowngradeExperiment {R Inner SHPre K D Tag St : Type}
    [Fintype R] [Nonempty R] [DecidableEq SHPre] [DecidableEq Tag]
    (S : ECHAcceptConfScheme R Inner SHPre K D Tag)
    (M : ECHDowngradeMitm Inner SHPre Tag St) : Experiment := do
  let r ← $ᵗ R
  let (inner, shPreS, st) ← M.phase1
  let shS := S.backendConfirm r inner shPreS
  let shC ← M.phase2 st shS
  return decide (shC ≠ shS) && S.clientVerifyConf r inner shC

/-- **Rejected-ECH `accept_confirmation` forgery experiment:**
samples fresh `r ←$ R` without issuing any honest backend confirmation, runs `M.forge`, and
succeeds iff `M` forges a tag accepted by `S.clientVerifyConf r inner shC`.

Model boundary: omits `(enc, ct)` from `ClientHelloOuter` and models only standalone
`accept_confirmation` verification (not `ech_required`, `retry_configs`, or TLS 1.3 `Finished`).
-/
@[expose] noncomputable def echRejectDowngradeExperiment {R Inner SHPre K D Tag : Type}
    [Fintype R] [Nonempty R] [DecidableEq Tag]
    (S : ECHAcceptConfScheme R Inner SHPre K D Tag)
    (M : ECHRejectMitm Inner SHPre Tag) : Experiment := do
  let r ← $ᵗ R
  let (inner, shC) ← M.forge
  return S.clientVerifyConf r inner shC

/-! ### 4. Post-`ServerHello` Fallback Model and Defensive Counterexamples -/

/-- Post-`ServerHello` handshake outcome in the RFC 9849 Section 6.1.4 confirmation and fallback
state machine: continuing on `ClientHelloInner`, falling back silently to `ClientHelloOuter`, or
aborting (via `ech_required` or a TLS 1.3 `Finished` transcript mismatch). -/
inductive ECHPostSHOutcome where
  /-- Both client and server proceed on `ClientHelloInner`. -/
  | confirmedInner
  /-- Both client and server proceed on `ClientHelloOuter` (silent fallback). -/
  | outerFallback
  /-- Handshake terminates via `ech_required` or inner-vs-outer transcript/`Finished` mismatch. -/
  | abort
  deriving DecidableEq, Repr

/-- Client post-`ServerHello` ECH confirmation and fallback policy: `verifyConf` is the standalone
confirmation check and `requireEch` controls whether a rejected confirmation aborts (`ech_required`)
instead of falling back to `ClientHelloOuter`. -/
structure ECHClientPolicy (R Inner SHPre Tag : Type) where
  /-- Standalone `accept_confirmation` verifier run on `(r, inner, sh)`. -/
  verifyConf : R → Inner → ECHServerHello SHPre Tag → Bool
  /-- Whether unconfirmed `ServerHello` triggers an `ech_required` abort (`true`) or allows outer
  fallback (`false`). -/
  requireEch : Bool

/-- RFC 9849 Section 6.1.4 post-`ServerHello` client transition against a peer that negotiated
`ClientHelloInner` (`serverUsedInner = true`) or `ClientHelloOuter` (`serverUsedInner = false`):
if `policy.verifyConf` accepts, the client proceeds on `ClientHelloInner` (so an outer-only peer
causes a TLS 1.3 `Finished` transcript mismatch `.abort`, not a silent outer fallback); if
`policy.verifyConf` rejects, `policy.requireEch` forces `.abort`, whereas `requireEch = false`
completes `.outerFallback` against an outer-only peer. -/
@[expose] def echClientPostSHStep {R Inner SHPre Tag : Type}
    (policy : ECHClientPolicy R Inner SHPre Tag)
    (r : R) (inner : Inner) (sh : ECHServerHello SHPre Tag)
    (serverUsedInner : Bool) : ECHPostSHOutcome :=
  if policy.verifyConf r inner sh then
    if serverUsedInner then .confirmedInner else .abort
  else if policy.requireEch then
    .abort
  else if !serverUsedInner then
    .outerFallback
  else
    .abort

/-- **Stripped-ECH silent outer-fallback experiment (RFC 9849 Section 6.1.4):** samples fresh
`r ←$ R`, runs `M.forge` against an outer-only peer (`serverUsedInner = false`), and succeeds iff
the client completes `.outerFallback` (silent fallback to `ClientHelloOuter`). -/
@[expose] noncomputable def echStrippedFallbackExperiment {R Inner SHPre Tag : Type}
    [Fintype R] [Nonempty R]
    (policy : ECHClientPolicy R Inner SHPre Tag)
    (M : ECHRejectMitm Inner SHPre Tag) : Experiment := do
  let r ← $ᵗ R
  let (inner, shC) ← M.forge
  return decide (echClientPostSHStep policy r inner shC false = .outerFallback)

/-- A strict client (`requireEch = true`) with any `verifyConf` never completes silent outer
fallback when ECH is stripped: every outer-only `ServerHello` aborts (either via `ech_required` or
via an inner-vs-outer `Finished` mismatch). -/
theorem echStrippedFallback_strict_eq_zero {R Inner SHPre Tag : Type}
    [Fintype R] [Nonempty R]
    (verifyConf : R → Inner → ECHServerHello SHPre Tag → Bool)
    (M : ECHRejectMitm Inner SHPre Tag) :
    Experiment.succProbability
      (echStrippedFallbackExperiment (R := R) ⟨verifyConf, true⟩ M) = 0 := by
  have hstep : ∀ r inner sh,
      echClientPostSHStep ⟨verifyConf, true⟩ r inner sh false = .abort := fun r inner sh => by
    simp [echClientPostSHStep]
  simp [Experiment.succProbability, echStrippedFallbackExperiment, hstep, Game.succProbability]

/-- Replacing `clientVerifyConf` with the blind constant-`true` gate (`fun _ _ _ => true`) makes
every `ServerHello` pass the standalone confirmation gate, which against an outer-only peer causes
an inner-vs-outer TLS 1.3 `Finished` mismatch (`.abort`), yielding `0` silent outer fallback. -/
theorem echStrippedFallback_uncheckedGate_eq_zero {R Inner SHPre Tag : Type}
    [Fintype R] [Nonempty R] (requireEch : Bool)
    (M : ECHRejectMitm Inner SHPre Tag) :
    Experiment.succProbability
      (echStrippedFallbackExperiment (R := R) ⟨fun _ _ _ => true, requireEch⟩ M) = 0 := by
  simp [Experiment.succProbability, echStrippedFallbackExperiment, echClientPostSHStep,
    Game.succProbability]

/-- **Defensive Counterexample 1 (Permissive outer fallback without `ech_required`):**
when an ECH client checks honest `S.clientVerifyConf` but sets `requireEch = false`, any
deterministic stripped-ECH MitM delivering `fallbackSH` whose tail tag never collides with
`S.expandConf (S.extract r) (S.transcriptHash r inner fallbackSH.prefixBody)` forces silent
completion on `ClientHelloOuter` with exact probability `1` (whereas `requireEch = true` has
probability `0` by `echStrippedFallback_strict_eq_zero`). -/
theorem echStrippedFallback_permissive_eq_one {R Inner SHPre K D Tag : Type}
    [Fintype R] [Nonempty R] [DecidableEq Tag]
    (S : ECHAcceptConfScheme R Inner SHPre K D Tag)
    (inner : Inner) (fallbackSH : ECHServerHello SHPre Tag)
    (hne : ∀ r : R,
      fallbackSH.tailTag ≠
        S.expandConf (S.extract r) (S.transcriptHash r inner fallbackSH.prefixBody)) :
    Experiment.succProbability
      (echStrippedFallbackExperiment (R := R) ⟨S.clientVerifyConf, false⟩
        ⟨pure (inner, fallbackSH)⟩) = 1 := by
  have hstep : ∀ r : R,
      echClientPostSHStep ⟨S.clientVerifyConf, false⟩ r inner fallbackSH false =
        .outerFallback := fun r => by
    simp [echClientPostSHStep, S.clientVerifyConf_eq_false_of_ne r inner fallbackSH (hne r)]
  simp [Experiment.succProbability, echStrippedFallbackExperiment, hstep, Game.succProbability]

/-- Broken-derivation variant of `echDowngradeExperiment` that **omits** `transcript_ech_conf`
binding from `accept_confirmation` (computing `tag = expandUnbound (extract r)` from
`ClientHelloInner.random` alone without hashing `zeroed(ServerHello)`). -/
@[expose] noncomputable def echUnboundDowngradeExperiment {R Inner SHPre K Tag St : Type}
    [Fintype R] [Nonempty R] [DecidableEq SHPre] [DecidableEq Tag]
    (extract : R → K) (expandUnbound : K → Tag)
    (M : ECHDowngradeMitm Inner SHPre Tag St) : Experiment := do
  let r ← $ᵗ R
  let (_, shPreS, st) ← M.phase1
  let tag := expandUnbound (extract r)
  let shS : ECHServerHello SHPre Tag := ⟨shPreS, tag⟩
  let shC ← M.phase2 st shS
  return decide (shC ≠ shS) && decide (shC.tailTag = tag)

/-- Minimal deterministic active MitM adversary that forwards an honest ECH handshake for `shPre₀`,
copies the genuine 8-byte confirmation tag `shS.tailTag` onto a distinct tampered `ServerHello`
prefix `shPre₁ ≠ shPre₀`, and delivers `⟨shPre₁, shS.tailTag⟩` to the client. -/
@[expose] def replayConfTamperMitm {Inner SHPre Tag : Type}
    (inner : Inner) (shPre₀ shPre₁ : SHPre) : ECHDowngradeMitm Inner SHPre Tag Unit where
  phase1 := pure (inner, shPre₀, ())
  phase2 _ shS := pure ⟨shPre₁, shS.tailTag⟩

/-- **Defensive Counterexample 2 — Omitted inner-transcript binding in `accept_confirmation`:**
if `accept_confirmation` depends only on `ClientHelloInner.random` and omits `transcript_ech_conf`,
then for any two distinct `ServerHello` prefixes `shPre₀ ≠ shPre₁`, `replayConfTamperMitm`
transplants the honest backend's confirmation tag onto the tampered `ServerHello` and wins with
exact probability `1`. -/
theorem missing_transcript_binding_downgrade_tamper {R Inner SHPre K Tag : Type}
    [Fintype R] [Nonempty R] [DecidableEq SHPre] [DecidableEq Tag]
    (extract : R → K) (expandUnbound : K → Tag)
    (inner : Inner) {shPre₀ shPre₁ : SHPre} (hne : shPre₀ ≠ shPre₁) :
    Experiment.succProbability
      (echUnboundDowngradeExperiment (R := R) extract expandUnbound
        (replayConfTamperMitm inner shPre₀ shPre₁)) = 1 := by
  simp [Experiment.succProbability, echUnboundDowngradeExperiment, replayConfTamperMitm,
    Game.succProbability, hne.symm]

/-- Minimal zero-query passive distinguisher for unpadded ECH: chooses two candidate inner
`ClientHello`s of distinct lengths `(inner₀, inner₁)` and outputs
`decide (ctStar.length = inner₁.length + overhead)`. -/
@[expose] def unpaddedLengthDistinguisher (inner₀ inner₁ outerAAD : List Bool) (overhead : ℕ) :
    ECHSniAdv where
  choose _ := pure ⟨inner₀, inner₁, outerAAD, []⟩
  guess _ _ ctStar := pure (decide (ctStar.length = inner₁.length + overhead))

/-- **Defensive Counterexample 3 — Omitted RFC 9849 §6.1.3 equal-length padding:**
when ECH omits equal-length inner padding (`validInner := fun _ _ => true`) and uses any
length-consistent AEAD (`|encrypt k pt aad n| = |pt| + overhead`), two candidate backend
`ClientHelloInner`s of distinct lengths (`inner₀.length ≠ inner₁.length`) are distinguished by the
zero-query passive observer `unpaddedLengthDistinguisher` with exact advantage `1`. -/
theorem missing_padding_sni_distinguisher
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfo inner₀ inner₁ outerAAD : List Bool) (overhead : ℕ)
    (hLen : ∀ k pt aad n, (aead.encrypt k pt aad n).length = pt.length + overhead)
    (hne : inner₀.length ≠ inner₁.length) :
    Experiment.advantage
      (echSniPrivacyExperiment E ks aead echInfo (fun _ _ => true)
        (unpaddedLengthDistinguisher inner₀ inner₁ outerAAD overhead) false)
      (echSniPrivacyExperiment E ks aead echInfo (fun _ _ => true)
        (unpaddedLengthDistinguisher inner₀ inner₁ outerAAD overhead) true) = 1 := by
  have heval (b : Bool) :
      ProbComp.eval (echSniPrivacyExperiment E ks aead echInfo (fun _ _ => true)
        (unpaddedLengthDistinguisher inner₀ inner₁ outerAAD overhead) b) = PMF.pure b := by
    cases b <;>
      simp only [echSniPrivacyExperiment, unpaddedLengthDistinguisher, ProbOracleComp.run_pure,
        pure_bind, ↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind, ProbComp.eval_pure, hLen,
        Nat.add_right_cancel_iff, decide_eq_false hne, decide_true, PMF.bind_const]
  rw [Experiment.advantage, heval false, heval true, Game.advantage_comm, Game.advantage_pure_false]
  simp [Game.succProbability]

end Cslib.Crypto.Protocols.Handshake.ECH
