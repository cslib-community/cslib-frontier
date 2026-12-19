/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Computational.KeyDerivation
public import CslibFrontier.Crypto.Game.Forgery
public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import Mathlib.Data.FinEnum
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Tactic.PMFSwap

/-!
# RFC 8446 TLS 1.3 1-RTT Handshake Core

Formalization of the RFC 8446 (Rescorla, 2018) TLS 1.3 1-RTT ephemeral Diffie–Hellman handshake
core over an additive `ZMod q`-module `G`, following Dowling–Fischlin–Günther–Stebila
(*A Cryptographic Analysis of the TLS 1.3 Handshake Protocol*, J. Cryptology 34(4):37, 2021):

* **RFC 8446 framing (`frameHandshakeMessage`, `certVerifyInput`)**: 1-byte `HandshakeType` +
  3-byte big-endian `i2osp 3` length-prefixed framing and RFC 8446 §4.4.3 `CertificateVerify`
  prefix, with prefix-free injectivity proofs.
* **Key schedule & honest agreement (`TLS13KeySchedule`, `tls13_honest_agreement`,
  `tls13_matching_conversation_key_eq`)**: full multi-stage secret derivation bound to
  `H(CH || SH)`, `H(CH || SH || EE || Cert)`, `H(CH || SH || EE || Cert || CV)`, and
  `H(CH || SH || EE || Cert || CV || Fin)`.
* **Forward secrecy (`tls13_forwardSecrecy_adv_le`)**: active single-session forward secrecy in
  `ℝ≥0` under post-handshake server signing-key reveal, reducing to 1-time EUF-CMA, CRHF, DDH,
  HKDF-Extract KDF, and HKDF-Expand PRF.
* **Transcript binding (`tls13_transcriptBinding_dichotomy`, `tls13_transcriptBinding_of_crhf`)**:
  active MITM reduction to CRHF, 1-time EUF-CMA, DDH, KDF/PRF, and 1-time `Finished` MAC forgery.

## Scope

Single-session 1-RTT server-authenticated ephemeral-DH handshake core at fixed parameters (exact
`$ᵗ ZMod q` draws matching `ddhAdvantage`), without PSK/0-RTT, client certificates, key updates, or
multi-session concurrent server oracle queries. Strict-PPT efficiency certificates for every
reduction live in `CslibFrontier.Crypto.Protocols.Handshake.HandshakeEfficiency`.

## References

* E. Rescorla, *The Transport Layer Security (TLS) Protocol Version 1.3*, RFC 8446, 2018, §§4, 7.1.
* B. Dowling, M. Fischlin, F. Günther, D. Stebila, *A Cryptographic Analysis of the TLS 1.3
  Handshake Protocol*, J. Cryptology 34(4):37, 2021.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], §§4.4, 8.10.1.
-/

public section

namespace Cslib.Crypto.Protocols.Handshake

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### 1. RFC 8446 wire framing and domain separation -/

/-- Convert an ASCII string into its list of unsigned bytes (low 8 bits of each code point). -/
@[expose] def asciiBytes (s : String) : List Byte :=
  s.toList.map fun c => ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩

/-- Handshake message type tags of RFC 8446 §4 (`HandshakeType`). -/
inductive TLS13HandshakeType where
  /-- `client_hello(1)`. -/
  | clientHello
  /-- `server_hello(2)`. -/
  | serverHello
  /-- `encrypted_extensions(8)`. -/
  | encryptedExtensions
  /-- `certificate(11)`. -/
  | certificate
  /-- `certificate_verify(15)`. -/
  | certificateVerify
  /-- `finished(20)`. -/
  | finished
  deriving DecidableEq, Repr

/-- Wire byte for each RFC 8446 §4 `HandshakeType`. -/
@[expose] def TLS13HandshakeType.toByte : TLS13HandshakeType → Byte
  | .clientHello => 0x01
  | .serverHello => 0x02
  | .encryptedExtensions => 0x08
  | .certificate => 0x0b
  | .certificateVerify => 0x0f
  | .finished => 0x14

/-- Distinct RFC 8446 handshake types have distinct wire tag bytes. -/
theorem TLS13HandshakeType.toByte_injective : Function.Injective TLS13HandshakeType.toByte := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

/-- Frame a handshake message payload with its 1-byte `HandshakeType` and 3-byte big-endian
length (`uint24`, RFC 8446 §4), returning `none` when `256 ^ 3 ≤ body.length`. -/
@[expose] def frameHandshakeMessage (ty : TLS13HandshakeType) (body : List Byte) :
    Option (List Byte) :=
  (i2osp 3 body.length).map fun lenBytes => ty.toByte :: (lenBytes ++ body)

/-- Prefix-free injectivity of RFC 8446 `Handshake` framing: equal concatenations recover the
type, payload, and remaining suffix. -/
theorem frameHandshakeMessage_append_inj {ty₁ ty₂ : TLS13HandshakeType}
    {b₁ b₂ f₁ f₂ r₁ r₂ : List Byte}
    (h₁ : frameHandshakeMessage ty₁ b₁ = some f₁)
    (h₂ : frameHandshakeMessage ty₂ b₂ = some f₂)
    (heq : f₁ ++ r₁ = f₂ ++ r₂) : ty₁ = ty₂ ∧ b₁ = b₂ ∧ r₁ = r₂ := by
  obtain ⟨len₁, hlen₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨len₂, hlen₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
  simp only [List.cons_append, List.cons.injEq] at heq
  obtain ⟨hty, hrest⟩ := heq
  have hty' : ty₁ = ty₂ := TLS13HandshakeType.toByte_injective hty
  rw [List.append_assoc, List.append_assoc] at hrest
  have hlenEq : len₁.length = len₂.length := by
    rw [i2osp_length hlen₁, i2osp_length hlen₂]
  obtain ⟨hbytes, htail⟩ := List.append_inj hrest hlenEq
  have hblen : b₁.length = b₂.length := i2osp_injective hlen₁ (hbytes ▸ hlen₂)
  obtain ⟨hb, hr⟩ := List.append_inj htail hblen
  exact ⟨hty', hb, hr⟩

/-- Total wrapper around `frameHandshakeMessage` returning `[]` only for bodies of length
`≥ 256 ^ 3`. -/
@[expose] def frameHandshakeMessageBytes (ty : TLS13HandshakeType) (body : List Byte) :
    List Byte :=
  (frameHandshakeMessage ty body).getD []

/-- On payloads shorter than `256 ^ 3`, `frameHandshakeMessageBytes` is prefix-free injective. -/
theorem frameHandshakeMessageBytes_append_inj {ty₁ ty₂ : TLS13HandshakeType}
    {b₁ b₂ r₁ r₂ : List Byte} (hb₁ : b₁.length < 256 ^ 3) (hb₂ : b₂.length < 256 ^ 3)
    (heq : frameHandshakeMessageBytes ty₁ b₁ ++ r₁ = frameHandshakeMessageBytes ty₂ b₂ ++ r₂) :
    ty₁ = ty₂ ∧ b₁ = b₂ ∧ r₁ = r₂ := by
  obtain ⟨len₁, hlen₁⟩ := Option.isSome_iff_exists.mp (i2osp_isSome_iff.mpr hb₁)
  obtain ⟨len₂, hlen₂⟩ := Option.isSome_iff_exists.mp (i2osp_isSome_iff.mpr hb₂)
  have hf₁ : frameHandshakeMessage ty₁ b₁ = some (ty₁.toByte :: (len₁ ++ b₁)) := by
    simp only [frameHandshakeMessage, hlen₁, Option.map_some]
  have hf₂ : frameHandshakeMessage ty₂ b₂ = some (ty₂.toByte :: (len₂ ++ b₂)) := by
    simp only [frameHandshakeMessage, hlen₂, Option.map_some]
  rw [frameHandshakeMessageBytes, frameHandshakeMessageBytes, hf₁, hf₂,
    Option.getD_some, Option.getD_some] at heq
  exact frameHandshakeMessage_append_inj hf₁ hf₂ heq

/-- Exact RFC 8446 §4.4.3 server `CertificateVerify` signing content: 64 ASCII spaces (`0x20`),
`"TLS 1.3, server CertificateVerify"`, a single `0x00` separator byte, and `transcriptHash`. -/
@[expose] def certVerifyInput (transcriptHash : List Byte) : List Byte :=
  List.replicate 64 (0x20 : Byte) ++
    asciiBytes "TLS 1.3, server CertificateVerify" ++ [0x00] ++ transcriptHash

/-- `certVerifyInput` is injective in the transcript hash. -/
theorem certVerifyInput_injective : Function.Injective certVerifyInput := by
  intro a b h
  simp only [certVerifyInput, List.append_assoc] at h
  exact List.append_cancel_left (List.append_cancel_left (List.append_cancel_left h))

/-- Key-derivation labels used in the RFC 8446 §7.1 1-RTT handshake key schedule. -/
inductive TLS13Label where
  /-- `"derived"` (stage transition salt). -/
  | derived
  /-- `"c hs traffic"` (`client_handshake_traffic_secret`). -/
  | cHsTraffic
  /-- `"s hs traffic"` (`server_handshake_traffic_secret`). -/
  | sHsTraffic
  /-- `"finished"` (`finished_key`). -/
  | finished
  /-- `"c ap traffic"` (`client_application_traffic_secret_0`). -/
  | cApTraffic
  /-- `"s ap traffic"` (`server_application_traffic_secret_0`). -/
  | sApTraffic
  deriving DecidableEq, Repr

instance : FinEnum TLS13Label :=
  FinEnum.ofList [.derived, .cHsTraffic, .sHsTraffic, .finished, .cApTraffic, .sApTraffic]
    (by rintro (_ | _ | _ | _ | _ | _) <;> decide)

/-! ### 2. Handshake messages, transcripts, key schedule, and protocol execution -/

/-- TLS 1.3 `ClientHello` core: client random nonce and ephemeral DH key share `x • g`. -/
structure TLS13ClientHello (G R : Type) where
  /-- Client random nonce. -/
  clientRandom : R
  /-- Client ephemeral DH share `x • g`. -/
  ephemeralShare : G
  deriving DecidableEq

/-- TLS 1.3 `ServerHello` core: server random nonce and ephemeral DH key share `y • g`. -/
structure TLS13ServerHello (G R : Type) where
  /-- Server random nonce. -/
  serverRandom : R
  /-- Server ephemeral DH share `y • g`. -/
  ephemeralShare : G
  deriving DecidableEq

/-- Server handshake flight (`SH, EE, Cert, CV, Fin`) in TLS 1.3 1-RTT. -/
structure TLS13ServerFlight (G R Aux Sig K : Type) where
  /-- Server hello message. -/
  sh : TLS13ServerHello G R
  /-- `EncryptedExtensions` payload. -/
  ee : Aux
  /-- Server `Certificate` payload. -/
  cert : Aux
  /-- Server `CertificateVerify` signature. -/
  certVerify : Sig
  /-- Server `Finished` MAC tag. -/
  finished : K
  deriving DecidableEq

/-- Pre-`CertificateVerify` transcript `(CH, SH, EE, Cert)`. -/
structure TLS13CVTranscript (G R Aux : Type) where
  /-- Client hello. -/
  ch : TLS13ClientHello G R
  /-- Server hello. -/
  sh : TLS13ServerHello G R
  /-- Encrypted extensions. -/
  ee : Aux
  /-- Server certificate. -/
  cert : Aux
  deriving DecidableEq

/-- Pre-`Finished` transcript `(CH, SH, EE, Cert, CV)`. -/
structure TLS13FinTranscript (G R Aux Sig : Type) where
  /-- Prefix hashed into `CertificateVerify`. -/
  cv : TLS13CVTranscript G R Aux
  /-- Server `CertificateVerify` signature. -/
  certVerify : Sig
  deriving DecidableEq

/-- Full 1-RTT server-authentication transcript `(CH, SH, EE, Cert, CV, Fin)`. -/
structure TLS13FullTranscript (G R Aux Sig K : Type) where
  /-- Prefix hashed into `Finished`. -/
  fin : TLS13FinTranscript G R Aux Sig
  /-- Server `Finished` MAC tag. -/
  finished : K
  deriving DecidableEq

/-- Full multi-stage RFC 8446 §7.1 1-RTT key schedule. -/
structure TLS13KeySchedule (K : Type) where
  /-- `Early Secret = HKDF-Extract(0, 0)`. -/
  earlySecret : K
  /-- `Derived Early Secret = Derive-Secret(earlySecret, "derived", "")`. -/
  derivedEarly : K
  /-- `Handshake Secret = HKDF-Extract(derivedEarly, DH)`. -/
  handshakeSecret : K
  /-- `client_handshake_traffic_secret`. -/
  clientHandshakeTrafficSecret : K
  /-- `server_handshake_traffic_secret`. -/
  serverHandshakeTrafficSecret : K
  /-- `finished_key = HKDF-Expand-Label(sHTS, "finished", "")`. -/
  serverFinishedKey : K
  /-- `Derived Handshake Secret = Derive-Secret(handshakeSecret, "derived", "")`. -/
  derivedHandshake : K
  /-- `Master Secret = HKDF-Extract(derivedHandshake, 0)`. -/
  masterSecret : K
  /-- `client_application_traffic_secret_0`. -/
  clientAppTrafficSecret : K
  /-- `server_application_traffic_secret_0`. -/
  serverAppTrafficSecret : K
  deriving DecidableEq

/-- Injective, 24-bit-length-bounded byte serializers for TLS 1.3 handshake fields. -/
structure TLS13WireFormat (G R Aux Sig K : Type) where
  /-- Serialize `ClientHello` body bytes. -/
  encodeCH : TLS13ClientHello G R → List Byte
  /-- Serialize `ServerHello` body bytes. -/
  encodeSH : TLS13ServerHello G R → List Byte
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
  /-- RFC 8446 24-bit payload length bound for `ClientHello`. -/
  encodeCH_lt : ∀ ch, (encodeCH ch).length < 256 ^ 3
  /-- RFC 8446 24-bit payload length bound for `ServerHello`. -/
  encodeSH_lt : ∀ sh, (encodeSH sh).length < 256 ^ 3
  /-- RFC 8446 24-bit payload length bound for `Aux` payloads. -/
  encodeAux_lt : ∀ a, (encodeAux a).length < 256 ^ 3
  /-- RFC 8446 24-bit payload length bound for `CertificateVerify`. -/
  encodeSig_lt : ∀ s, (encodeSig s).length < 256 ^ 3
  /-- RFC 8446 24-bit payload length bound for `Finished`. -/
  encodeTag_lt : ∀ k, (encodeTag k).length < 256 ^ 3

namespace TLS13WireFormat

variable {G R Aux Sig K : Type} (W : TLS13WireFormat G R Aux Sig K)

/-- RFC 8446 framed bytes of `CH || SH`. -/
@[expose] def encodeHsTranscript (ch : TLS13ClientHello G R) (sh : TLS13ServerHello G R) :
    List Byte :=
  frameHandshakeMessageBytes .clientHello (W.encodeCH ch) ++
    frameHandshakeMessageBytes .serverHello (W.encodeSH sh)

/-- RFC 8446 framed bytes of `CH || SH || EE || Cert`. -/
@[expose] def encodeCVTranscript (t : TLS13CVTranscript G R Aux) : List Byte :=
  W.encodeHsTranscript t.ch t.sh ++
    frameHandshakeMessageBytes .encryptedExtensions (W.encodeAux t.ee) ++
    frameHandshakeMessageBytes .certificate (W.encodeAux t.cert)

/-- RFC 8446 framed bytes of `CH || SH || EE || Cert || CV`. -/
@[expose] def encodeFinTranscript (t : TLS13FinTranscript G R Aux Sig) : List Byte :=
  W.encodeCVTranscript t.cv ++
    frameHandshakeMessageBytes .certificateVerify (W.encodeSig t.certVerify)

/-- RFC 8446 framed bytes of `CH || SH || EE || Cert || CV || Fin`. -/
@[expose] def encodeFullTranscript (t : TLS13FullTranscript G R Aux Sig K) : List Byte :=
  W.encodeFinTranscript t.fin ++
    frameHandshakeMessageBytes .finished (W.encodeTag t.finished)

private theorem encodeCVTranscript_append_inj {t₁ t₂ r₁ r₂ : _}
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
  simp only [TLS13CVTranscript.mk.injEq]
  exact ⟨⟨W.encodeCH_injective hch, W.encodeSH_injective hsh, W.encodeAux_injective hee,
    W.encodeAux_injective hcert⟩, hr₄⟩

/-- Framed `CH || SH || EE || Cert` serialization is injective. -/
theorem encodeCVTranscript_injective : Function.Injective W.encodeCVTranscript := by
  intro t₁ t₂ h
  exact (W.encodeCVTranscript_append_inj (r₁ := []) (r₂ := []) (by simpa using h)).1

/-- Framed `CH || SH || EE || Cert || CV` serialization is injective. -/
theorem encodeFinTranscript_injective : Function.Injective W.encodeFinTranscript := by
  intro t₁ t₂ h
  simp only [encodeFinTranscript] at h
  obtain ⟨hcv, hr⟩ := W.encodeCVTranscript_append_inj h
  have hr' : frameHandshakeMessageBytes .certificateVerify (W.encodeSig t₁.certVerify) ++ [] =
      frameHandshakeMessageBytes .certificateVerify (W.encodeSig t₂.certVerify) ++ [] := by
    simpa only [List.append_nil] using hr
  obtain ⟨_, hsig, _⟩ := frameHandshakeMessageBytes_append_inj (W.encodeSig_lt _)
    (W.encodeSig_lt _) hr'
  cases t₁
  cases t₂
  simp only [TLS13FinTranscript.mk.injEq]
  exact ⟨hcv, W.encodeSig_injective hsig⟩

end TLS13WireFormat

/-- Complete fixed-parameter specification of the TLS 1.3 1-RTT ephemeral-DH handshake core. -/
structure TLS13Scheme (G : Type) (q : ℕ) (R Aux K D PK SK Sig : Type) where
  /-- Prime-order group generator `g`. -/
  g : G
  /-- Constant `Early Secret = HKDF-Extract(0, 0)`. -/
  earlySecret : K
  /-- Constant empty-transcript hash `H("")`. -/
  emptyHash : D
  /-- HKDF-Extract taking salt and DH group element. -/
  extractDH : K → G → K
  /-- HKDF-Extract taking salt and zero IKM (`Master Secret` stage). -/
  extractZero : K → K
  /-- Domain-separated HKDF-Expand-Label keyed by secret, RFC 8446 label, and transcript hash. -/
  expand : K → TLS13Label → D → K
  /-- Transcript hash function `H`. -/
  hash : List Byte → D
  /-- Injective byte representation of a digest `D` fed to `certVerifyInput`. -/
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
  /-- RFC 8446 wire-framing serializers. -/
  wire : TLS13WireFormat G R Aux Sig K

namespace TLS13Scheme

section Core

variable {G R Aux K D PK SK Sig : Type} {q : ℕ} [AddCommGroup G] [Module (ZMod q) G]
  (S : TLS13Scheme G q R Aux K D PK SK Sig)

/-- `Derived Early Secret = HKDF-Expand-Label(earlySecret, "derived", H(""))`. -/
@[expose] def derivedEarly : K :=
  S.expand S.earlySecret .derived S.emptyHash

/-- Transcript hash `H(CH || SH)`. -/
@[expose] def hsHash (ch : TLS13ClientHello G R) (sh : TLS13ServerHello G R) : D :=
  S.hash (S.wire.encodeHsTranscript ch sh)

/-- Transcript hash `H(CH || SH || EE || Cert)`. -/
@[expose] def cvHash (t : TLS13CVTranscript G R Aux) : D :=
  S.hash (S.wire.encodeCVTranscript t)

/-- Domain-separated `CertificateVerify` signing message for `t`. -/
@[expose] def cvSignMsg (t : TLS13CVTranscript G R Aux) : List Byte :=
  certVerifyInput (S.digestBytes (S.cvHash t))

/-- Transcript hash `H(CH || SH || EE || Cert || CV)`. -/
@[expose] def finHash (t : TLS13FinTranscript G R Aux Sig) : D :=
  S.hash (S.wire.encodeFinTranscript t)

/-- Transcript hash `H(CH || SH || EE || Cert || CV || Fin)`. -/
@[expose] def apHash (t : TLS13FullTranscript G R Aux Sig K) : D :=
  S.hash (S.wire.encodeFullTranscript t)

/-- Derive the full `TLS13KeySchedule` from the handshake DH shared element `dh`,
handshake transcript hash `thHs`, and application transcript hash `thAp`. -/
@[expose] def deriveKeySchedule (dh : G) (thHs thAp : D) : TLS13KeySchedule K :=
  let hs := S.extractDH S.derivedEarly dh
  let cHTS := S.expand hs .cHsTraffic thHs
  let sHTS := S.expand hs .sHsTraffic thHs
  let fk := S.expand sHTS .finished S.emptyHash
  let dHS := S.expand hs .derived S.emptyHash
  let ms := S.extractZero dHS
  let cATS := S.expand ms .cApTraffic thAp
  let sATS := S.expand ms .sApTraffic thAp
  ⟨S.earlySecret, S.derivedEarly, hs, cHTS, sHTS, fk, dHS, ms, cATS, sATS⟩

/-- Honest client initial message `ClientHello = ⟨rC, x • g⟩`. -/
@[expose] def clientInit (rC : R) (x : ZMod q) : TLS13ClientHello G R :=
  ⟨rC, x • S.g⟩

/-- Honest server 1-RTT response producing `(flight, transcript, keySchedule)`. -/
@[expose] def serverRespond (sk : SK) (rS : R) (y : ZMod q) (ch : TLS13ClientHello G R) :
    ProbComp (TLS13ServerFlight G R Aux Sig K × TLS13FullTranscript G R Aux Sig K ×
      TLS13KeySchedule K) := do
  let sh : TLS13ServerHello G R := ⟨rS, y • S.g⟩
  let dh := y • ch.ephemeralShare
  let thHs := S.hsHash ch sh
  let tCV : TLS13CVTranscript G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
  let sig ← S.sigSign sk (S.cvSignMsg tCV)
  let tFin : TLS13FinTranscript G R Aux Sig := ⟨tCV, sig⟩
  let hs := S.extractDH S.derivedEarly dh
  let sHTS := S.expand hs .sHsTraffic thHs
  let fk := S.expand sHTS .finished S.emptyHash
  let fin := S.mac fk (S.finHash tFin)
  let tFull : TLS13FullTranscript G R Aux Sig K := ⟨tFin, fin⟩
  let ks := S.deriveKeySchedule dh thHs (S.apHash tFull)
  return (⟨sh, S.serverEE, S.serverCert, sig, fin⟩, tFull, ks)

/-- Honest client verification and key derivation upon receiving `flight`. Returns `none` if
either `CertificateVerify` or `Finished` fails verification. -/
@[expose] def clientFinish [DecidableEq K] (pk : PK) (x : ZMod q)
    (ch : TLS13ClientHello G R) (flight : TLS13ServerFlight G R Aux Sig K) :
    Option (TLS13FullTranscript G R Aux Sig K × TLS13KeySchedule K) :=
  let tCV : TLS13CVTranscript G R Aux := ⟨ch, flight.sh, flight.ee, flight.cert⟩
  let tFin : TLS13FinTranscript G R Aux Sig := ⟨tCV, flight.certVerify⟩
  let tFull : TLS13FullTranscript G R Aux Sig K := ⟨tFin, flight.finished⟩
  let dh := x • flight.sh.ephemeralShare
  let thHs := S.hsHash ch flight.sh
  let ks := S.deriveKeySchedule dh thHs (S.apHash tFull)
  if S.sigVerify pk (S.cvSignMsg tCV) flight.certVerify &&
      decide (flight.finished = S.mac ks.serverFinishedKey (S.finHash tFin)) then
    some (tFull, ks)
  else
    none

/-- Signature verification completeness for `S`. -/
@[expose] def SigCorrect : Prop :=
  ∀ keys ∈ (ProbComp.eval S.sigKeyGen).support, ∀ msg,
    ∀ sig ∈ (ProbComp.eval (S.sigSign keys.2 msg)).support, S.sigVerify keys.1 msg sig = true

/-- **Matching-conversation key uniqueness:** if client and server hold equal full transcripts
with ephemeral shares `x • g` and `y • g`, they derive identical `TLS13KeySchedule`s. -/
theorem tls13_matching_conversation_key_eq (x y : ZMod q)
    {tC tS : TLS13FullTranscript G R Aux Sig K} (ht : tC = tS)
    (hch : tS.fin.cv.ch.ephemeralShare = x • S.g)
    (hsh : tS.fin.cv.sh.ephemeralShare = y • S.g) :
    S.deriveKeySchedule (x • tC.fin.cv.sh.ephemeralShare)
        (S.hsHash tC.fin.cv.ch tC.fin.cv.sh) (S.apHash tC) =
      S.deriveKeySchedule (y • tS.fin.cv.ch.ephemeralShare)
        (S.hsHash tS.fin.cv.ch tS.fin.cv.sh) (S.apHash tS) := by
  subst ht
  rw [hch, hsh, smul_smul, smul_smul, mul_comm]

/-- Honest 1-RTT TLS 1.3 execution outcome. -/
structure HonestRunOutcome (G R Aux Sig K : Type) where
  /-- Server transcript. -/
  serverTranscript : TLS13FullTranscript G R Aux Sig K
  /-- Server key schedule. -/
  serverKeys : TLS13KeySchedule K
  /-- Client acceptance output (`none` on verification failure). -/
  clientOutput : Option (TLS13FullTranscript G R Aux Sig K × TLS13KeySchedule K)

/-- Complete honest 1-RTT execution of `S`. -/
@[expose] noncomputable def honestRun [NeZero q] [Fintype R] [Nonempty R] [DecidableEq K] :
    ProbComp (HonestRunOutcome G R Aux Sig K) := do
  let (pk, sk) ← S.sigKeyGen
  let x ← $ᵗ ZMod q
  let y ← $ᵗ ZMod q
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC x
  let (flight, tS, ksS) ← S.serverRespond sk rS y ch
  return ⟨tS, ksS, S.clientFinish pk x ch flight⟩

/-- **Exact honest-run key and transcript agreement (`tls13_honest_agreement`)**: under signature
completeness, every supported honest execution of `S` causes the client to accept with the exact
same full transcript and full multi-stage `TLS13KeySchedule` as the server. -/
theorem tls13_honest_agreement [NeZero q] [Fintype R] [Nonempty R] [DecidableEq K]
    (hcor : S.SigCorrect) :
    ∀ out ∈ (ProbComp.eval S.honestRun).support,
      out.clientOutput = some (out.serverTranscript, out.serverKeys) := by
  intro out hout
  simp only [honestRun, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hout
  obtain ⟨keys, hkeys, x, _, y, _, rC, _, rS, _, sr, hsr, rfl⟩ := hout
  simp only [serverRespond, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsr
  obtain ⟨sig, hsig, rfl⟩ := hsr
  dsimp only [clientFinish, clientInit]
  have hdh : x • (y • S.g) = y • (x • S.g) := by rw [smul_smul, smul_smul, mul_comm]
  have hver : S.sigVerify keys.1 (S.cvSignMsg ⟨⟨rC, x • S.g⟩, ⟨rS, y • S.g⟩, S.serverEE,
      S.serverCert⟩) sig = true := hcor keys hkeys _ sig hsig
  simp only [hdh, hver, deriveKeySchedule, Bool.true_and, decide_true, ↓reduceIte]

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- **Deterministic transcript-binding dichotomy**: if both client and server accept with the
same `serverHandshakeTrafficSecret` on distinct full transcripts `tC ≠ tS`, then either
`S.wire.encodeFinTranscript` produces a collision of `S.hash`, or `tC.finished` is a valid
`Finished` MAC tag on the distinct digest `S.finHash tC.fin` under the shared finished key. -/
theorem tls13_transcriptBinding_dichotomy
    {tC tS : TLS13FullTranscript G R Aux Sig K} {sHTS : K}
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
  · left
    exact ⟨fun he => hfinNe (S.wire.encodeFinTranscript_injective he), hHash⟩
  · right
    exact ⟨hHash, hfinC⟩

end Core

/-! ### 3. Active adversaries, experiments, and explicit security reductions -/

/-- Two-phase active MITM adversary against a 1-RTT TLS 1.3 handshake. -/
structure TLS13Mitm (G R Aux Sig K PK St₁ St₂ : Type) where
  /-- Given server public key and honest `ClientHello`, deliver `CH'` to server and save `St₁`. -/
  phase1 : PK → TLS13ClientHello G R → ProbComp (TLS13ClientHello G R × St₁)
  /-- Given `St₁` and honest server flight, deliver candidate `flight*` to client and save `St₂`. -/
  phase2 : St₁ → TLS13ServerFlight G R Aux Sig K →
    ProbComp (TLS13ServerFlight G R Aux Sig K × St₂)

/-- Active forward-secrecy adversary: extends `TLS13Mitm` with a post-handshake distinguishing
phase that receives the compromised long-term server signing key `sk` and optional challenge
application traffic secrets `(cATS, sATS)`. -/
structure TLS13FSAdversary (G R Aux Sig K PK SK St₁ St₂ : Type)
    extends TLS13Mitm G R Aux Sig K PK St₁ St₂ where
  /-- Post-handshake distinguisher receiving compromised `sk` and challenge key pair. -/
  phase3 : St₂ → SK → Option (K × K) → ProbComp Bool

/-- Post-handshake continuation context handed to shared game-hop reductions once `CH' = CH`
and `T_cv_C = T_cv_S` hold. -/
structure TLS13MatchedInput (G R Aux Sig K SK St₂ : Type) where
  /-- Adversary state after `phase2`. -/
  state : St₂
  /-- Compromised server long-term signing key. -/
  sk : SK
  /-- Server full transcript. -/
  serverTranscript : TLS13FullTranscript G R Aux Sig K
  /-- Client full transcript. -/
  clientTranscript : TLS13FullTranscript G R Aux Sig K
  /-- Client's `CertificateVerify` verification result. -/
  sigValid : Bool
  /-- Handshake `serverFinishedKey` (`fk_S = fk_C`). -/
  finishedKey : K
  /-- Derived handshake secret `dHS` feeding `masterSecret`. -/
  derivedHandshake : K

section SecurityDefs

variable {G R Aux K D PK SK Sig St₁ St₂ : Type}
  {q : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [DecidableEq K]
  [DecidableEq G] [DecidableEq R] [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D]
  (S : TLS13Scheme G q R Aux K D PK SK Sig)

/-- Collision-finding experiment for `S.hash`: run `finder` and accept a distinct pair with
equal digest. -/
@[expose] def tls13CollisionExperiment (finder : ProbComp (List Byte × List Byte)) :
    Experiment := do
  let pair ← finder
  return decide (pair.1 ≠ pair.2 ∧ S.hash pair.1 = S.hash pair.2)

/-- Active 1-RTT Forward Secrecy experiment (`ideal = false`: real application traffic keys;
`ideal = true`: independent uniform keys). In both worlds `A.phase3` receives the compromised
long-term signing key `sk` after the handshake finishes. -/
@[expose] noncomputable def tls13FSExperiment
    (A : TLS13FSAdversary G R Aux Sig K PK SK St₁ St₂) (ideal : Bool) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let x ← $ᵗ ZMod q
  let y ← $ᵗ ZMod q
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC x
  let (ch', st₁) ← A.phase1 pk ch
  let (flightS, _, _) ← S.serverRespond sk rS y ch'
  let (flightC, st₂) ← A.phase2 st₁ flightS
  match S.clientFinish pk x ch flightC with
  | none => A.phase3 st₂ sk none
  | some (_, ksC) =>
    if ideal then
      let kc ← $ᵗ K
      let ks ← $ᵗ K
      A.phase3 st₂ sk (some (kc, ks))
    else
      A.phase3 st₂ sk (some (ksC.clientAppTrafficSecret, ksC.serverAppTrafficSecret))

/-- Active Forward Secrecy distinguishing advantage of `A` against `S`. -/
@[expose] noncomputable def tls13FSAdvantage
    (A : TLS13FSAdversary G R Aux Sig K PK SK St₁ St₂) : ℝ≥0 :=
  Experiment.advantage (tls13FSExperiment S A false) (tls13FSExperiment S A true)

/-- Active transcript-binding break experiment: wins when the honest client accepts `flightC`
on a full transcript distinct from the honest server's full transcript. -/
@[expose] noncomputable def tls13TranscriptBindingExperiment
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let x ← $ᵗ ZMod q
  let y ← $ᵗ ZMod q
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC x
  let (ch', st₁) ← M.phase1 pk ch
  let (flightS, tS, _) ← S.serverRespond sk rS y ch'
  let (flightC, _) ← M.phase2 st₁ flightS
  match S.clientFinish pk x ch flightC with
  | none => return false
  | some (tC, _) => return decide (tC ≠ tS)

/-- Shared post-handshake continuation for Forward Secrecy (real application keys). -/
@[expose] def tls13FSCont (A : TLS13FSAdversary G R Aux Sig K PK SK St₁ St₂)
    (inp : TLS13MatchedInput G R Aux Sig K SK St₂) : Experiment :=
  if inp.sigValid &&
      decide (inp.clientTranscript.finished =
        S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)) then
    let ms := S.extractZero inp.derivedHandshake
    let thAp := S.apHash inp.clientTranscript
    A.phase3 inp.state inp.sk (some (S.expand ms .cApTraffic thAp, S.expand ms .sApTraffic thAp))
  else
    A.phase3 inp.state inp.sk none

/-- Shared post-handshake continuation for Forward Secrecy (ideal uniform application keys). -/
@[expose] noncomputable def tls13FSIdealCont (A : TLS13FSAdversary G R Aux Sig K PK SK St₁ St₂)
    (inp : TLS13MatchedInput G R Aux Sig K SK St₂) : Experiment :=
  if inp.sigValid &&
      decide (inp.clientTranscript.finished =
        S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)) then
    do
      let kc ← $ᵗ K
      let ks ← $ᵗ K
      A.phase3 inp.state inp.sk (some (kc, ks))
  else
    A.phase3 inp.state inp.sk none

/-- Shared post-handshake continuation for transcript-binding MAC forgery (distinct `thFin` with
valid `Finished` tag under `finishedKey`). -/
@[expose] def tls13BindCont (inp : TLS13MatchedInput G R Aux Sig K SK St₂) : Experiment :=
  pure (inp.sigValid &&
    decide (S.finHash inp.clientTranscript.fin ≠ S.finHash inp.serverTranscript.fin) &&
    decide (inp.clientTranscript.finished =
      S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)))

/-- **1-time EUF-CMA signature reduction**: runs `M` against one signing oracle query for
`CertificateVerify` and outputs the client's candidate `(cvSignMsg tCV_C, flightC.certVerify)`. -/
@[expose] noncomputable def tls13ToSigForger (M : TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (pk : PK) : ProbOracleComp (fun _ : List Byte => Sig) (List Byte × Sig) := do
  let x ← ProbOracleComp.sample ($ᵗ ZMod q)
  let y ← ProbOracleComp.sample ($ᵗ ZMod q)
  let rC ← ProbOracleComp.sample ($ᵗ R)
  let rS ← ProbOracleComp.sample ($ᵗ R)
  let ch := S.clientInit rC x
  let (ch', st₁) ← ProbOracleComp.sample (M.phase1 pk ch)
  let sh : TLS13ServerHello G R := ⟨rS, y • S.g⟩
  let tCV_S : TLS13CVTranscript G R Aux := ⟨ch', sh, S.serverEE, S.serverCert⟩
  let sig ← ProbOracleComp.query (S.cvSignMsg tCV_S)
  let tFin_S : TLS13FinTranscript G R Aux Sig := ⟨tCV_S, sig⟩
  let hs := S.extractDH S.derivedEarly (y • ch'.ephemeralShare)
  let sHTS := S.expand hs .sHsTraffic (S.hsHash ch' sh)
  let fk := S.expand sHTS .finished S.emptyHash
  let fin := S.mac fk (S.finHash tFin_S)
  let flightS : TLS13ServerFlight G R Aux Sig K := ⟨sh, S.serverEE, S.serverCert, sig, fin⟩
  let (flightC, _) ← ProbOracleComp.sample (M.phase2 st₁ flightS)
  let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
  return (S.cvSignMsg tCV_C, flightC.certVerify)

/-- **CRHF collision finder for `T_cv`**: outputs `(encodeCV T_cv_C, encodeCV T_cv_S)`. -/
@[expose] noncomputable def tls13ToCVCRHF (M : TLS13Mitm G R Aux Sig K PK St₁ St₂) :
    ProbComp (List Byte × List Byte) := do
  let (pk, sk) ← S.sigKeyGen
  let x ← $ᵗ ZMod q
  let y ← $ᵗ ZMod q
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC x
  let (ch', st₁) ← M.phase1 pk ch
  let (flightS, tS, _) ← S.serverRespond sk rS y ch'
  let (flightC, _) ← M.phase2 st₁ flightS
  let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
  return (S.wire.encodeCVTranscript tCV_C, S.wire.encodeCVTranscript tS.fin.cv)

/-- **Unified CRHF collision finder for transcript binding**: outputs `(encodeCV T_cv_C,
encodeCV T_cv_S)` when `T_cv_C ≠ T_cv_S`, and `(encodeFin T_fin_C, encodeFin T_fin_S)`
otherwise. -/
@[expose] noncomputable def tls13ToBindCRHF (M : TLS13Mitm G R Aux Sig K PK St₁ St₂) :
    ProbComp (List Byte × List Byte) := do
  let (pk, sk) ← S.sigKeyGen
  let x ← $ᵗ ZMod q
  let y ← $ᵗ ZMod q
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC x
  let (ch', st₁) ← M.phase1 pk ch
  let (flightS, tS, _) ← S.serverRespond sk rS y ch'
  let (flightC, _) ← M.phase2 st₁ flightS
  let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
  let tFin_C : TLS13FinTranscript G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
  if tCV_C ≠ tS.fin.cv then
    return (S.wire.encodeCVTranscript tCV_C, S.wire.encodeCVTranscript tS.fin.cv)
  else
    return (S.wire.encodeFinTranscript tFin_C, S.wire.encodeFinTranscript tS.fin)

/-- Common matched-transcript runner parameterized by `(X, Y, sHTS, dHS)` and post-handshake
continuation `cont`. Returns `false` immediately whenever `ch' ≠ ch` or `tCV_C ≠ tCV_S`. -/
@[expose] def tls13RunMatchedStage (M : TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (cont : TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment)
    (pk : PK) (sk : SK) (rC rS : R) (X Y : G) (sHTS dHS : K) : Experiment := do
  let ch : TLS13ClientHello G R := ⟨rC, X⟩
  let (ch', st₁) ← M.phase1 pk ch
  if ch' ≠ ch then
    return false
  else
    let sh : TLS13ServerHello G R := ⟨rS, Y⟩
    let tCV_S : TLS13CVTranscript G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
    let sig ← S.sigSign sk (S.cvSignMsg tCV_S)
    let tFin_S : TLS13FinTranscript G R Aux Sig := ⟨tCV_S, sig⟩
    let fk := S.expand sHTS .finished S.emptyHash
    let fin := S.mac fk (S.finHash tFin_S)
    let tFull_S : TLS13FullTranscript G R Aux Sig K := ⟨tFin_S, fin⟩
    let flightS : TLS13ServerFlight G R Aux Sig K := ⟨sh, S.serverEE, S.serverCert, sig, fin⟩
    let (flightC, st₂) ← M.phase2 st₁ flightS
    let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
    if tCV_C ≠ tCV_S then
      return false
    else
      let tFin_C : TLS13FinTranscript G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
      let tFull_C : TLS13FullTranscript G R Aux Sig K := ⟨tFin_C, flightC.finished⟩
      let sigOk := S.sigVerify pk (S.cvSignMsg tCV_C) flightC.certVerify
      cont ⟨st₂, sk, tFull_S, tFull_C, sigOk, fk, dHS⟩

/-- **DDH reduction (`tls13ToDDH`)**: embeds `(X, Y, Z)` into `CH.share, SH.share, hsDH` and
aborts (`false`) whenever `CH' ≠ CH` or `T_cv_C ≠ T_cv_S`, requiring neither `x` nor `y`. -/
@[expose] noncomputable def tls13ToDDH (M : TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (cont : TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment) (X Y Z : G) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let hs := S.extractDH S.derivedEarly Z
  let thHs := S.hsHash ⟨rC, X⟩ ⟨rS, Y⟩
  tls13RunMatchedStage S M cont pk sk rC rS X Y (S.expand hs .sHsTraffic thHs)
    (S.expand hs .derived S.emptyHash)

/-- **HKDF-Extract (`handshakeSecret`) KDF reduction**: given candidate `hs : K`, simulates the
matched handshake using `hs` directly. -/
@[expose] noncomputable def tls13ToHsExtractKDF (M : TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (cont : TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment) (hs : K) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let x ← $ᵗ ZMod q
  let y ← $ᵗ ZMod q
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let thHs := S.hsHash ⟨rC, x • S.g⟩ ⟨rS, y • S.g⟩
  tls13RunMatchedStage S M cont pk sk rC rS (x • S.g) (y • S.g)
    (S.expand hs .sHsTraffic thHs) (S.expand hs .derived S.emptyHash)

/-- **HKDF-Expand (`handshakeSecret` stage) PRF reduction**: queries the `expand` oracle on the
two distinct labels `(.sHsTraffic, thHs)` and `(.derived, emptyHash)`. -/
@[expose] noncomputable def tls13ToHsExpandPRF (M : TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (cont : TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment) :
    ProbOracleComp (fun _ : TLS13Label × D => K) Bool := do
  let (pk, sk) ← ProbOracleComp.sample S.sigKeyGen
  let x ← ProbOracleComp.sample ($ᵗ ZMod q)
  let y ← ProbOracleComp.sample ($ᵗ ZMod q)
  let rC ← ProbOracleComp.sample ($ᵗ R)
  let rS ← ProbOracleComp.sample ($ᵗ R)
  let thHs := S.hsHash ⟨rC, x • S.g⟩ ⟨rS, y • S.g⟩
  let sHTS ← ProbOracleComp.query (TLS13Label.sHsTraffic, thHs)
  let dHS ← ProbOracleComp.query (TLS13Label.derived, S.emptyHash)
  ProbOracleComp.sample
    (tls13RunMatchedStage S M cont pk sk rC rS (x • S.g) (y • S.g) sHTS dHS)

/-- **HKDF-Extract (`masterSecret` stage) KDF reduction** for Forward Secrecy. -/
@[expose] noncomputable def tls13FSToMsExtractKDF
    (A : TLS13FSAdversary G R Aux Sig K PK SK St₁ St₂) (ms : K) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let x ← $ᵗ ZMod q
  let y ← $ᵗ ZMod q
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let sHTS ← $ᵗ K
  tls13RunMatchedStage S A.toTLS13Mitm
    (fun inp =>
      if inp.sigValid &&
          decide (inp.clientTranscript.finished =
            S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)) then
        let thAp := S.apHash inp.clientTranscript
        A.phase3 inp.state inp.sk
          (some (S.expand ms .cApTraffic thAp, S.expand ms .sApTraffic thAp))
      else
        A.phase3 inp.state inp.sk none)
    pk sk rC rS (x • S.g) (y • S.g) sHTS S.earlySecret

/-- **HKDF-Expand (`masterSecret` stage) PRF reduction** for Forward Secrecy: queries `expand`
on `(.cApTraffic, thAp)` and `(.sApTraffic, thAp)`. -/
@[expose] noncomputable def tls13FSToApExpandPRF
    (A : TLS13FSAdversary G R Aux Sig K PK SK St₁ St₂) :
    ProbOracleComp (fun _ : TLS13Label × D => K) Bool := do
  let (pk, sk) ← ProbOracleComp.sample S.sigKeyGen
  let x ← ProbOracleComp.sample ($ᵗ ZMod q)
  let y ← ProbOracleComp.sample ($ᵗ ZMod q)
  let rC ← ProbOracleComp.sample ($ᵗ R)
  let rS ← ProbOracleComp.sample ($ᵗ R)
  let sHTS ← ProbOracleComp.sample ($ᵗ K)
  let ch : TLS13ClientHello G R := ⟨rC, x • S.g⟩
  let (ch', st₁) ← ProbOracleComp.sample (A.phase1 pk ch)
  if ch' ≠ ch then
    return false
  else
    let sh : TLS13ServerHello G R := ⟨rS, y • S.g⟩
    let tCV_S : TLS13CVTranscript G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
    let sig ← ProbOracleComp.sample (S.sigSign sk (S.cvSignMsg tCV_S))
    let tFin_S : TLS13FinTranscript G R Aux Sig := ⟨tCV_S, sig⟩
    let fk := S.expand sHTS .finished S.emptyHash
    let fin := S.mac fk (S.finHash tFin_S)
    let flightS : TLS13ServerFlight G R Aux Sig K := ⟨sh, S.serverEE, S.serverCert, sig, fin⟩
    let (flightC, st₂) ← ProbOracleComp.sample (A.phase2 st₁ flightS)
    let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
    if tCV_C ≠ tCV_S then
      return false
    else
      let tFin_C : TLS13FinTranscript G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
      let tFull_C : TLS13FullTranscript G R Aux Sig K := ⟨tFin_C, flightC.finished⟩
      if S.sigVerify pk (S.cvSignMsg tCV_C) flightC.certVerify &&
          decide (flightC.finished = S.mac fk (S.finHash tFin_C)) then
        let thAp := S.apHash tFull_C
        let kc ← ProbOracleComp.query (TLS13Label.cApTraffic, thAp)
        let ks ← ProbOracleComp.query (TLS13Label.sApTraffic, thAp)
        ProbOracleComp.sample (A.phase3 st₂ sk (some (kc, ks)))
      else
        ProbOracleComp.sample (A.phase3 st₂ sk none)

/-- **HKDF-Expand (`serverFinishedKey`) KDF reduction** for transcript binding: given candidate
`fk : K`, runs the matched handshake with `fk` directly. -/
@[expose] noncomputable def tls13BindToFkKDF (M : TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (fk : K) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let x ← $ᵗ ZMod q
  let y ← $ᵗ ZMod q
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch : TLS13ClientHello G R := ⟨rC, x • S.g⟩
  let (ch', st₁) ← M.phase1 pk ch
  if ch' ≠ ch then
    return false
  else
    let sh : TLS13ServerHello G R := ⟨rS, y • S.g⟩
    let tCV_S : TLS13CVTranscript G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
    let sig ← S.sigSign sk (S.cvSignMsg tCV_S)
    let tFin_S : TLS13FinTranscript G R Aux Sig := ⟨tCV_S, sig⟩
    let fin := S.mac fk (S.finHash tFin_S)
    let flightS : TLS13ServerFlight G R Aux Sig K := ⟨sh, S.serverEE, S.serverCert, sig, fin⟩
    let (flightC, _) ← M.phase2 st₁ flightS
    let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
    if tCV_C ≠ tCV_S then
      return false
    else
      let tFin_C : TLS13FinTranscript G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
      return S.sigVerify pk (S.cvSignMsg tCV_C) flightC.certVerify &&
        decide (S.finHash tFin_C ≠ S.finHash tFin_S) &&
        decide (flightC.finished = S.mac fk (S.finHash tFin_C))

/-- Saved state between the `choose` and `guess` stages of `oneTimeForgeExperiment` for
`Finished` MAC unforgeability. -/
structure TLS13BindMACState (G R Aux Sig PK St₁ : Type) where
  /-- Server public key. -/
  pk : PK
  /-- Honest `ClientHello`. -/
  ch : TLS13ClientHello G R
  /-- Honest `ServerHello`. -/
  sh : TLS13ServerHello G R
  /-- Server `CertificateVerify` signature. -/
  sig : Sig
  /-- Adversary state from `phase1`. -/
  st₁ : St₁
  /-- Whether `phase1` forwarded `ch` unmodified (`ch' = ch`). -/
  matchedCH : Bool

/-- **One-time `Finished` MAC reduction (choose stage)**: runs up to `tFin_S` and outputs
`S.finHash tFin_S` as the single queried message to tag under uniform `fk`. -/
@[expose] noncomputable def tls13BindToMACChoose (M : TLS13Mitm G R Aux Sig K PK St₁ St₂) :
    ProbComp (D × TLS13BindMACState G R Aux Sig PK St₁) := do
  let (pk, sk) ← S.sigKeyGen
  let x ← $ᵗ ZMod q
  let y ← $ᵗ ZMod q
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch : TLS13ClientHello G R := ⟨rC, x • S.g⟩
  let (ch', st₁) ← M.phase1 pk ch
  let sh : TLS13ServerHello G R := ⟨rS, y • S.g⟩
  let tCV_S : TLS13CVTranscript G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
  let sig ← S.sigSign sk (S.cvSignMsg tCV_S)
  let tFin_S : TLS13FinTranscript G R Aux Sig := ⟨tCV_S, sig⟩
  return (S.finHash tFin_S, ⟨pk, ch, sh, sig, st₁, decide (ch' = ch)⟩)

/-- **One-time `Finished` MAC reduction (guess stage)**: completes `flightS` with the oracle tag
`fin`, runs `M.phase2`, and outputs `(S.finHash tFin_C, flightC.finished)`. -/
@[expose] def tls13BindToMACGuess (M : TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (st : TLS13BindMACState G R Aux Sig PK St₁) (fin : K) : ProbComp (D × K) := do
  let flightS : TLS13ServerFlight G R Aux Sig K :=
    ⟨st.sh, S.serverEE, S.serverCert, st.sig, fin⟩
  let (flightC, _) ← M.phase2 st.st₁ flightS
  let tCV_C : TLS13CVTranscript G R Aux := ⟨st.ch, flightC.sh, flightC.ee, flightC.cert⟩
  let tFin_C : TLS13FinTranscript G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
  return (S.finHash tFin_C, flightC.finished)

end SecurityDefs

/-! ### 4. Proof helpers and headline security theorems -/

section SecurityProofs

open scoped ENNReal

/-- General cancellation-and-bad-event lemma: when two games `f` and `g` over a common prefix `μ`
agree whenever `¬ bad a ∧ ¬ good a`, their advantage is bounded by `Pr[bad]` plus the advantage
of the `good`-filtered games. -/
private theorem advantage_bind_split_bad {α : Type*} (μ : PMF α) (bad good : α → Bool)
    (f g : α → Game) (hagree : ∀ a, bad a = false → good a = false → f a = g a) :
    Game.advantage (μ.bind f) (μ.bind g) ≤
      Game.succProbability (μ.bind fun a => PMF.pure (bad a)) +
        Game.advantage (μ.bind fun a => if good a then f a else PMF.pure false)
          (μ.bind fun a => if good a then g a else PMF.pure false) := by
  let fG : α → Game := fun a => if good a then f a else PMF.pure false
  let gG : α → Game := fun a => if good a then g a else PMF.pure false
  let bP : α → Game := fun a => PMF.pure (bad a)
  have htsum : ∀ (h : α → Game),
      ((μ.bind h) true).toReal = ∑' a, (μ a * h a true).toReal := by
    intro h
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq]
    intro a
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  have hsum : ∀ (h : α → Game), Summable fun a => (μ a * h a true).toReal := by
    intro h
    refine Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) (fun a => ?_)
      (ENNReal.summable_toReal (show (∑' a, μ a) ≠ ⊤ by simp [μ.tsum_coe]))
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _))
  have hpoint : ∀ a,
      (μ a * f a true).toReal - (μ a * g a true).toReal -
        ((μ a * fG a true).toReal - (μ a * gG a true).toReal) ≤
      (μ a * bP a true).toReal ∧
      (μ a * g a true).toReal - (μ a * f a true).toReal -
        ((μ a * gG a true).toReal - (μ a * fG a true).toReal) ≤
      (μ a * bP a true).toReal := by
    intro a
    have hμ0 : 0 ≤ (μ a).toReal := ENNReal.toReal_nonneg
    have hle1 (p : Game) : (μ a * p true).toReal ≤ (μ a).toReal :=
      ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        (mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _))
    have hge0 (p : Game) : 0 ≤ (μ a * p true).toReal := ENNReal.toReal_nonneg
    cases hgood : good a
    · cases hbad : bad a
      · have hfg := hagree a hbad hgood
        simp only [fG, gG, bP, hgood, hbad, hfg, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
          PMF.pure_apply, mul_zero, ENNReal.toReal_zero, sub_self, le_refl, and_self]
      · simp only [fG, gG, bP, hgood, hbad, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
          PMF.pure_apply, mul_zero, mul_one, ENNReal.toReal_zero, sub_self, sub_zero]
        exact ⟨by linarith [hle1 (f a), hge0 (g a)], by linarith [hle1 (g a), hge0 (f a)]⟩
    · simp only [fG, gG, hgood, ↓reduceIte, sub_self, ENNReal.toReal_nonneg, and_self]
  rw [← NNReal.coe_le_coe, NNReal.coe_add, Game.coe_advantage, Game.coe_advantage,
    Game.coe_succProbability, Game.coe_succProbability, Game.coe_succProbability,
    Game.coe_succProbability, Game.coe_succProbability, htsum f, htsum g, htsum fG, htsum gG,
    htsum bP]
  have hsub1 : (∑' a, (μ a * f a true).toReal) - (∑' a, (μ a * g a true).toReal) -
      ((∑' a, (μ a * fG a true).toReal) - (∑' a, (μ a * gG a true).toReal)) ≤
      ∑' a, (μ a * bP a true).toReal := by
    rw [← (hsum f).tsum_sub (hsum g), ← (hsum fG).tsum_sub (hsum gG),
      ← ((hsum f).sub (hsum g)).tsum_sub ((hsum fG).sub (hsum gG))]
    exact (((hsum f).sub (hsum g)).sub ((hsum fG).sub (hsum gG))).tsum_le_tsum
      (fun a => (hpoint a).1) (hsum bP)
  have hsub2 : (∑' a, (μ a * g a true).toReal) - (∑' a, (μ a * f a true).toReal) -
      ((∑' a, (μ a * gG a true).toReal) - (∑' a, (μ a * fG a true).toReal)) ≤
      ∑' a, (μ a * bP a true).toReal := by
    rw [← (hsum g).tsum_sub (hsum f), ← (hsum gG).tsum_sub (hsum fG),
      ← ((hsum g).sub (hsum f)).tsum_sub ((hsum gG).sub (hsum fG))]
    exact (((hsum g).sub (hsum f)).sub ((hsum gG).sub (hsum fG))).tsum_le_tsum
      (fun a => (hpoint a).2) (hsum bP)
  rw [abs_le]
  constructor
  · have := neg_abs_le ((∑' a, (μ a * fG a true).toReal) - (∑' a, (μ a * gG a true).toReal))
    linarith
  · have := le_abs_self ((∑' a, (μ a * fG a true).toReal) - (∑' a, (μ a * gG a true).toReal))
    linarith

/-- Two distinct queries to a finite ideal PRF (`PRF.idealExperiment`) return two independent
uniform draws from `R`. -/
private theorem eval_prfIdeal_two_distinct {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] (q₁ q₂ : D) (hne : q₁ ≠ q₂) (cont : R → R → ProbComp Bool) :
    ProbComp.eval (PRF.idealExperiment ((do
      let v₁ ← ProbOracleComp.query q₁
      let v₂ ← ProbOracleComp.query q₂
      ProbOracleComp.sample (cont v₁ v₂)) : ProbOracleComp (fun _ : D => R) Bool)) =
    (PMF.uniformOfFintype R).bind fun v₁ =>
      (PMF.uniformOfFintype R).bind fun v₂ => ProbComp.eval (cont v₁ v₂) := by
  rw [PRF.eval_idealExperiment_eq_runWith_memoize]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_sample, memoize, List.lookup, beq_eq_false_iff_ne.mpr hne.symm,
    pmf_norm, show (fun x : Bool => x) = id from rfl, PMF.map_id]

variable {G R Aux K D PK SK Sig St₁ St₂ : Type}
  {q : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype G] [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype D] [DecidableEq G] [DecidableEq R] [DecidableEq Aux] [DecidableEq Sig]
  [DecidableEq D] [Inhabited Sig]
  (S : TLS13Scheme G q R Aux K D PK SK Sig)

/-- Prefix execution of an active MITM up through `phase2`. -/
private noncomputable def tls13Prefix (M : TLS13Mitm G R Aux Sig K PK St₁ St₂) :
    ProbComp (PK × SK × ZMod q × ZMod q × R × R × TLS13ClientHello G R ×
      TLS13FullTranscript G R Aux Sig K × TLS13ServerFlight G R Aux Sig K × St₂) := do
  let (pk, sk) ← S.sigKeyGen
  let x ← $ᵗ ZMod q
  let y ← $ᵗ ZMod q
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC x
  let (ch', st₁) ← M.phase1 pk ch
  let (flightS, tS, _) ← S.serverRespond sk rS y ch'
  let (flightC, st₂) ← M.phase2 st₁ flightS
  return (pk, sk, x, y, rC, rS, ch, tS, flightC, st₂)

omit [Fintype G] [Fintype K] [Nonempty K] [DecidableEq K] [Fintype D] [DecidableEq Sig] in
/-- Probability that `M` causes client `CertificateVerify` to succeed on `tCV_C ≠ tCV_S` is
bounded by 1-time signature EUF-CMA forgery plus `T_cv` hash collision probability. -/
private theorem badCV_succProbability_le (M : TLS13Mitm G R Aux Sig K PK St₁ St₂) :
    Game.succProbability ((ProbComp.eval (tls13Prefix S M)).bind fun o =>
      let ⟨pk, _, _, _, _, _, ch, tS, flightC, _⟩ := o
      let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
      PMF.pure (S.sigVerify pk (S.cvSignMsg tCV_C) flightC.certVerify &&
        decide (tCV_C ≠ tS.fin.cv))) ≤
    Experiment.succProbability
      (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
        (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (tls13ToSigForger S M)) +
    Experiment.succProbability (tls13CollisionExperiment S (tls13ToCVCRHF S M)) := by
  have hforge :
      ProbComp.eval (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
        (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (tls13ToSigForger S M)) =
      (ProbComp.eval (tls13Prefix S M)).bind fun o =>
        let ⟨pk, _, _, _, _, _, ch, tS, flightC, _⟩ := o
        let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
        PMF.pure (S.sigVerify pk (S.cvSignMsg tCV_C) flightC.certVerify &&
          decide (S.cvSignMsg tCV_C ≠ S.cvSignMsg tS.fin.cv)) := by
    simp only [forgeExperiment, tls13ToSigForger, tls13Prefix, serverRespond,
      ProbOracleComp.runLogWith, ProbOracleComp.eval_runState, ProbOracleComp.logOracle,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      Signer.oneTime_nil, Signer.ofSign_apply, freshMessage, List.nil_append, List.map_cons,
      List.map_nil, List.mem_singleton, pmf_norm]
  have hcrhf :
      ProbComp.eval (tls13CollisionExperiment S (tls13ToCVCRHF S M)) =
      (ProbComp.eval (tls13Prefix S M)).bind fun o =>
        let ⟨_, _, _, _, _, _, ch, tS, flightC, _⟩ := o
        let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
        PMF.pure (decide (S.wire.encodeCVTranscript tCV_C ≠ S.wire.encodeCVTranscript tS.fin.cv ∧
          S.cvHash tCV_C = S.cvHash tS.fin.cv)) := by
    simp only [tls13CollisionExperiment, tls13ToCVCRHF, tls13Prefix, TLS13Scheme.cvHash, pmf_norm]
    rfl
  rw [Experiment.succProbability, Experiment.succProbability, hforge, hcrhf]
  refine Game.succProbability_bind_le_add_on_support _ fun o _ => ?_
  rcases o with ⟨pk, sk, x, y, rC, rS, ch, tS, flightC, st₂⟩
  let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
  by_cases hsig : S.sigVerify pk (S.cvSignMsg tCV_C) flightC.certVerify = true
  · by_cases hne : tCV_C ≠ tS.fin.cv
    · by_cases hh : S.cvHash tCV_C = S.cvHash tS.fin.cv
      · have hneEnc : S.wire.encodeCVTranscript tCV_C ≠ S.wire.encodeCVTranscript tS.fin.cv :=
          fun he => hne (S.wire.encodeCVTranscript_injective he)
        simp [tCV_C, hsig, hne, hh, hneEnc]
      · have hmsgNe : S.cvSignMsg tCV_C ≠ S.cvSignMsg tS.fin.cv :=
          fun hm => hh (S.digestBytes_injective (certVerifyInput_injective hm))
        simp [tCV_C, hsig, hne, hmsgNe]
    · simp [tCV_C, hne, Game.succProbability]
  · simp [tCV_C, hsig, Game.succProbability]

omit [DecidableEq K] [DecidableEq Sig] [Inhabited Sig] in
/-- Shared 3-hop transition from matched real DH (`ddhRealExperiment`) to independent uniform
`(sHTS, dHS)` via DDH + HKDF-Extract (`handshakeSecret`) + HKDF-Expand (`handshakeSecret`). -/
private theorem matchedReal_to_uniformHs_adv_le
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (cont : TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment) :
    Game.advantage
      (ProbComp.eval (ddhRealExperiment q S.g (tls13ToDDH S M cont)))
      (ProbComp.eval (do
        let (pk, sk) ← S.sigKeyGen
        let x ← $ᵗ ZMod q
        let y ← $ᵗ ZMod q
        let rC ← $ᵗ R
        let rS ← $ᵗ R
        let sHTS ← $ᵗ K
        let dHS ← $ᵗ K
        tls13RunMatchedStage S M cont pk sk rC rS (x • S.g) (y • S.g) sHTS dHS)) ≤
    ddhAdvantage q S.g (tls13ToDDH S M cont) +
    KeyDerivation.advantage (PMF.uniformOfFintype G) (fun _ => ())
      (S.extractDH S.derivedEarly) (PMF.uniformOfFintype K)
      (fun _ k => ProbComp.eval (tls13ToHsExtractKDF S M cont k)) +
    PRF.advantage (fun k p => S.expand k p.1 p.2) (tls13ToHsExpandPRF S M cont) := by
  have hHop1 : ProbComp.eval (ddhRandomExperiment q S.g (tls13ToDDH S M cont)) =
      KeyDerivation.realOutput (PMF.uniformOfFintype G) (fun _ => ())
        (S.extractDH S.derivedEarly)
        (fun _ k => ProbComp.eval (tls13ToHsExtractKDF S M cont k)) := by
    simp only [ddhRandomExperiment, tls13ToDDH, KeyDerivation.realOutput, tls13ToHsExtractKDF,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [← uniformOfFintype_bind_smul hg]
    pmf_swap
  have hHop2 : KeyDerivation.idealOutput (PMF.uniformOfFintype G) (fun _ => ())
        (PMF.uniformOfFintype K)
        (fun _ k => ProbComp.eval (tls13ToHsExtractKDF S M cont k)) =
      ProbComp.eval (PRF.realExperiment (fun k p => S.expand k p.1 p.2)
        (tls13ToHsExpandPRF S M cont)) := by
    simp only [KeyDerivation.idealOutput, PMF.bind_const, tls13ToHsExtractKDF,
      PRF.realExperiment, tls13ToHsExpandPRF, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
      ProbComp.eval_pure, pmf_norm]
  have hHop3 : ProbComp.eval (PRF.idealExperiment (tls13ToHsExpandPRF S M cont)) =
      ProbComp.eval (do
        let (pk, sk) ← S.sigKeyGen
        let x ← $ᵗ ZMod q
        let y ← $ᵗ ZMod q
        let rC ← $ᵗ R
        let rS ← $ᵗ R
        let sHTS ← $ᵗ K
        let dHS ← $ᵗ K
        tls13RunMatchedStage S M cont pk sk rC rS (x • S.g) (y • S.g) sHTS dHS) := by
    simp only [PRF.idealExperiment, tls13ToHsExpandPRF, ProbComp.eval_bind,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
      ProbComp.eval_pure, ProbComp.eval_uniform, pmf_norm]
    pmf_swap with pk x y rC rS
    have hne : (TLS13Label.sHsTraffic, S.hsHash ⟨rC, x • S.g⟩ ⟨rS, y • S.g⟩) ≠
        (TLS13Label.derived, S.emptyHash) := by
      intro h
      cases h
    simpa only [PRF.idealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_sample,
      ProbComp.eval_pure, pmf_norm] using
      eval_prfIdeal_two_distinct _ _ hne fun sHTS dHS =>
        tls13RunMatchedStage S M cont pk.1 pk.2 rC rS (x • S.g) (y • S.g) sHTS dHS
  have h12 := Game.advantage_triangle
    (ProbComp.eval (ddhRealExperiment q S.g (tls13ToDDH S M cont)))
    (ProbComp.eval (ddhRandomExperiment q S.g (tls13ToDDH S M cont)))
    (ProbComp.eval (PRF.realExperiment (fun k p => S.expand k p.1 p.2)
      (tls13ToHsExpandPRF S M cont)))
  have h123 := Game.advantage_triangle
    (ProbComp.eval (ddhRealExperiment q S.g (tls13ToDDH S M cont)))
    (ProbComp.eval (PRF.realExperiment (fun k p => S.expand k p.1 p.2)
      (tls13ToHsExpandPRF S M cont)))
    (ProbComp.eval (PRF.idealExperiment (tls13ToHsExpandPRF S M cont)))
  rw [← hHop3]
  refine h123.trans (add_le_add (h12.trans (add_le_add le_rfl ?_)) le_rfl)
  rw [hHop1, ← hHop2]
  exact le_rfl

omit [Fintype G] [Fintype K] [Nonempty K] [DecidableEq K] [Fintype D] [DecidableEq Sig]
  [DecidableEq D] [Inhabited Sig] in
/-- Shared matched-transcript equivalence between `tls13Prefix` filtered by `tCV_C = tCV_S` and
`ddhRealExperiment` on `tls13ToDDH S M cont`. -/
private theorem matchedPrefix_eq_ddhReal
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (cont : TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment)
    (body : PK → SK → ZMod q → TLS13ClientHello G R → TLS13FullTranscript G R Aux Sig K →
      TLS13ServerFlight G R Aux Sig K → St₂ → Game)
    (hmatch : ∀ pk sk (x y : ZMod q) (rC rS : R) (sig : Sig) (cvC : Sig) (finC : K) (st₂ : St₂),
      let ch : TLS13ClientHello G R := ⟨rC, x • S.g⟩
      let sh : TLS13ServerHello G R := ⟨rS, y • S.g⟩
      let hs := S.extractDH S.derivedEarly ((x * y) • S.g)
      let sHTS := S.expand hs .sHsTraffic (S.hsHash ch sh)
      let dHS := S.expand hs .derived S.emptyHash
      let fk := S.expand sHTS .finished S.emptyHash
      let tCV : TLS13CVTranscript G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
      let tFinS : TLS13FinTranscript G R Aux Sig := ⟨tCV, sig⟩
      let tS : TLS13FullTranscript G R Aux Sig K := ⟨tFinS, S.mac fk (S.finHash tFinS)⟩
      let tC : TLS13FullTranscript G R Aux Sig K := ⟨⟨tCV, cvC⟩, finC⟩
      let flightC : TLS13ServerFlight G R Aux Sig K := ⟨sh, S.serverEE, S.serverCert, cvC, finC⟩
      body pk sk x ch tS flightC st₂ =
        ProbComp.eval (cont ⟨st₂, sk, tS, tC, S.sigVerify pk (S.cvSignMsg tCV) cvC, fk, dHS⟩)) :
    (ProbComp.eval (tls13Prefix S M)).bind (fun o =>
      let ⟨pk, sk, x, _, _, _, ch, tS, flightC, st₂⟩ := o
      let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
      if decide (tCV_C = tS.fin.cv) then body pk sk x ch tS flightC st₂ else PMF.pure false) =
    ProbComp.eval (ddhRealExperiment q S.g (tls13ToDDH S M cont)) := by
  simp only [tls13Prefix, serverRespond, ddhRealExperiment, tls13ToDDH, tls13RunMatchedStage,
    clientInit, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
  pmf_swap with x y keys rC rS
  refine congrArg (PMF.bind _) (funext fun p₁ => ?_)
  rcases p₁ with ⟨ch', st₁⟩
  by_cases hch : ch' = ⟨rC, x • S.g⟩
  · subst hch
    have hdh : y • (x • S.g) = (x * y) • S.g := by rw [smul_smul, mul_comm]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, hdh, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun sig =>
      congrArg (PMF.bind _) (funext fun p₂ => ?_))
    rcases p₂ with ⟨⟨shC, eeC, certC, cvC, finC⟩, st₂⟩
    by_cases hcv : (⟨⟨rC, x • S.g⟩, shC, eeC, certC⟩ :
        TLS13CVTranscript G R Aux) = ⟨⟨rC, x • S.g⟩, ⟨rS, y • S.g⟩, S.serverEE, S.serverCert⟩
    · simp only [TLS13CVTranscript.mk.injEq] at hcv
      obtain ⟨_, rfl, rfl, rfl⟩ := hcv
      simp only [decide_true, ↓reduceIte, not_true_eq_false]
      exact hmatch keys.1 keys.2 x y rC rS sig cvC finC st₂
    · simp [hcv]
  · simp only [ne_eq, hch, not_false_eq_true, ↓reduceIte, pmf_norm]
    have hconst : ∀ sig : Sig,
        (ProbComp.eval (M.phase2 st₁ ⟨⟨rS, y • S.g⟩, S.serverEE, S.serverCert, sig,
          S.mac (S.expand (S.expand (S.extractDH S.derivedEarly (y • ch'.ephemeralShare))
            .sHsTraffic (S.hsHash ch' ⟨rS, y • S.g⟩)) .finished S.emptyHash)
            (S.finHash ⟨⟨ch', ⟨rS, y • S.g⟩, S.serverEE, S.serverCert⟩, sig⟩)⟩)).bind
          (fun p₂ =>
            if decide ((⟨⟨rC, x • S.g⟩, p₂.1.sh, p₂.1.ee, p₂.1.cert⟩ :
                TLS13CVTranscript G R Aux) =
                ⟨ch', ⟨rS, y • S.g⟩, S.serverEE, S.serverCert⟩) then
              body keys.1 keys.2 x ⟨rC, x • S.g⟩
                ⟨⟨⟨ch', ⟨rS, y • S.g⟩, S.serverEE, S.serverCert⟩, sig⟩,
                  S.mac (S.expand (S.expand (S.extractDH S.derivedEarly (y • ch'.ephemeralShare))
                    .sHsTraffic (S.hsHash ch' ⟨rS, y • S.g⟩)) .finished S.emptyHash)
                    (S.finHash ⟨⟨ch', ⟨rS, y • S.g⟩, S.serverEE, S.serverCert⟩, sig⟩)⟩
                p₂.1 p₂.2
            else PMF.pure false) = PMF.pure false := fun sig => by
      have hfn : (fun p₂ : TLS13ServerFlight G R Aux Sig K × St₂ =>
            if decide ((⟨⟨rC, x • S.g⟩, p₂.1.sh, p₂.1.ee, p₂.1.cert⟩ :
                TLS13CVTranscript G R Aux) =
                ⟨ch', ⟨rS, y • S.g⟩, S.serverEE, S.serverCert⟩) then
              body keys.1 keys.2 x ⟨rC, x • S.g⟩
                ⟨⟨⟨ch', ⟨rS, y • S.g⟩, S.serverEE, S.serverCert⟩, sig⟩,
                  S.mac (S.expand (S.expand (S.extractDH S.derivedEarly (y • ch'.ephemeralShare))
                    .sHsTraffic (S.hsHash ch' ⟨rS, y • S.g⟩)) .finished S.emptyHash)
                    (S.finHash ⟨⟨ch', ⟨rS, y • S.g⟩, S.serverEE, S.serverCert⟩, sig⟩)⟩
                p₂.1 p₂.2
            else PMF.pure false) = fun _ => PMF.pure false := funext fun p₂ => by
        have hcvNe : (⟨⟨rC, x • S.g⟩, p₂.1.sh, p₂.1.ee, p₂.1.cert⟩ :
            TLS13CVTranscript G R Aux) ≠ ⟨ch', ⟨rS, y • S.g⟩, S.serverEE, S.serverCert⟩ :=
          fun he => hch (congrArg TLS13CVTranscript.ch he).symm
        simp [hcvNe]
      rw [hfn, PMF.bind_const]
    simp only [hconst, PMF.bind_const]

omit [DecidableEq Sig] in
/-- **Headline Theorem 1 (`tls13_forwardSecrecy_adv_le`) — Active Forward Secrecy of TLS 1.3
1-RTT**: even when the server's long-term signing key `sk` is revealed to `A` after the
handshake completes, `A`'s real-vs-random distinguishing advantage on the client application
traffic keys `(cATS, sATS)` is bounded in `ℝ≥0` by 1-time signature EUF-CMA, transcript-hash
collision resistance, DDH, HKDF-Extract KDF advantage, and HKDF-Expand PRF advantage.
The factor `2` on the handshake-stage terms mirrors the real and ideal branches when unrolling
both worlds to uniform `(sHTS, dHS)`. -/
theorem tls13_forwardSecrecy_adv_le
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (A : TLS13FSAdversary G R Aux Sig K PK SK St₁ St₂) :
    tls13FSAdvantage S A ≤
      Experiment.succProbability
        (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
          (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (tls13ToSigForger S A.toTLS13Mitm)) +
      Experiment.succProbability (tls13CollisionExperiment S (tls13ToCVCRHF S A.toTLS13Mitm)) +
      (ddhAdvantage q S.g (tls13ToDDH S A.toTLS13Mitm (tls13FSCont S A)) +
       KeyDerivation.advantage (PMF.uniformOfFintype G) (fun _ => ())
         (S.extractDH S.derivedEarly) (PMF.uniformOfFintype K)
         (fun _ k => ProbComp.eval
           (tls13ToHsExtractKDF S A.toTLS13Mitm (tls13FSCont S A) k)) +
       PRF.advantage (fun k p => S.expand k p.1 p.2)
         (tls13ToHsExpandPRF S A.toTLS13Mitm (tls13FSCont S A))) +
      (KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
         S.extractZero (PMF.uniformOfFintype K)
         (fun _ k => ProbComp.eval (tls13FSToMsExtractKDF S A k)) +
       PRF.advantage (fun k p => S.expand k p.1 p.2) (tls13FSToApExpandPRF S A)) +
      (ddhAdvantage q S.g (tls13ToDDH S A.toTLS13Mitm (tls13FSIdealCont S A)) +
       KeyDerivation.advantage (PMF.uniformOfFintype G) (fun _ => ())
         (S.extractDH S.derivedEarly) (PMF.uniformOfFintype K)
         (fun _ k => ProbComp.eval
           (tls13ToHsExtractKDF S A.toTLS13Mitm (tls13FSIdealCont S A) k)) +
       PRF.advantage (fun k p => S.expand k p.1 p.2)
         (tls13ToHsExpandPRF S A.toTLS13Mitm (tls13FSIdealCont S A))) := by
  let fReal : PK × SK × ZMod q × ZMod q × R × R × TLS13ClientHello G R ×
      TLS13FullTranscript G R Aux Sig K × TLS13ServerFlight G R Aux Sig K × St₂ → Game := fun o =>
    let ⟨pk, sk, x, _, _, _, ch, _, flightC, st₂⟩ := o
    match S.clientFinish pk x ch flightC with
    | none => ProbComp.eval (A.phase3 st₂ sk none)
    | some (_, ksC) =>
      ProbComp.eval (A.phase3 st₂ sk
        (some (ksC.clientAppTrafficSecret, ksC.serverAppTrafficSecret)))
  let fIdeal : PK × SK × ZMod q × ZMod q × R × R × TLS13ClientHello G R ×
      TLS13FullTranscript G R Aux Sig K × TLS13ServerFlight G R Aux Sig K × St₂ → Game := fun o =>
    let ⟨pk, sk, x, _, _, _, ch, _, flightC, st₂⟩ := o
    match S.clientFinish pk x ch flightC with
    | none => ProbComp.eval (A.phase3 st₂ sk none)
    | some _ =>
      (PMF.uniformOfFintype K).bind fun kc =>
        (PMF.uniformOfFintype K).bind fun ks => ProbComp.eval (A.phase3 st₂ sk (some (kc, ks)))
  have hRealEq : ProbComp.eval (tls13FSExperiment S A false) =
      (ProbComp.eval (tls13Prefix S A.toTLS13Mitm)).bind fReal := by
    simp only [tls13FSExperiment, tls13Prefix, fReal, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
        congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
          congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ => ?_))))))))
    cases S.clientFinish _ _ _ _ <;> rfl
  have hIdealEq : ProbComp.eval (tls13FSExperiment S A true) =
      (ProbComp.eval (tls13Prefix S A.toTLS13Mitm)).bind fIdeal := by
    simp only [tls13FSExperiment, tls13Prefix, fIdeal, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
        congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
          congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ => ?_))))))))
    cases S.clientFinish _ _ _ _ <;> simp [pmf_norm]
  have hSplit := advantage_bind_split_bad (ProbComp.eval (tls13Prefix S A.toTLS13Mitm))
    (bad := fun o =>
      let ⟨pk, _, _, _, _, _, ch, tS, flightC, _⟩ := o
      let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
      S.sigVerify pk (S.cvSignMsg tCV_C) flightC.certVerify && decide (tCV_C ≠ tS.fin.cv))
    (good := fun o =>
      let ⟨_, _, _, _, _, _, ch, tS, flightC, _⟩ := o
      let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
      decide (tCV_C = tS.fin.cv))
    fReal fIdeal (by
      rintro ⟨pk, sk, x, y, rC, rS, ch, tS, flightC, st₂⟩ hbad hgood
      simp only [decide_eq_false_iff_not] at hgood
      have hsigFalse : S.sigVerify pk
          (S.cvSignMsg ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩) flightC.certVerify = false := by
        simpa only [hgood, ne_eq, not_false_eq_true, decide_true, Bool.and_true] using hbad
      simp only [fReal, fIdeal, clientFinish, hsigFalse, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte])
  have hMidMs : ProbComp.eval (do
        let (pk, sk) ← S.sigKeyGen
        let x ← $ᵗ ZMod q
        let y ← $ᵗ ZMod q
        let rC ← $ᵗ R
        let rS ← $ᵗ R
        let sHTS ← $ᵗ K
        let dHS ← $ᵗ K
        tls13RunMatchedStage S A.toTLS13Mitm (tls13FSCont S A) pk sk rC rS (x • S.g) (y • S.g) sHTS
          dHS) =
      KeyDerivation.realOutput (PMF.uniformOfFintype K) (fun _ => ()) S.extractZero
        (fun _ ms => ProbComp.eval (tls13FSToMsExtractKDF S A ms)) := by
    simp only [tls13FSCont, KeyDerivation.realOutput, tls13FSToMsExtractKDF, tls13RunMatchedStage,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    pmf_swap
  have hMidApReal : KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ())
        (PMF.uniformOfFintype K)
        (fun _ ms => ProbComp.eval (tls13FSToMsExtractKDF S A ms)) =
      ProbComp.eval (PRF.realExperiment (fun k p => S.expand k p.1 p.2)
        (tls13FSToApExpandPRF S A)) := by
    simp only [KeyDerivation.idealOutput, PMF.bind_const, tls13FSToMsExtractKDF,
      tls13RunMatchedStage, PRF.realExperiment, tls13FSToApExpandPRF, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_sample, pmf_norm]
    pmf_swap with ms keys x y rC rS sHTS
    refine congrArg (PMF.bind _) (funext fun p₁ => ?_)
    split_ifs
    · simp [pmf_norm]
    · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind, pmf_norm]
      refine congrArg (PMF.bind _) (funext fun sig =>
        congrArg (PMF.bind _) (funext fun p₂ => ?_))
      split_ifs <;>
        simp [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
          ProbComp.eval_pure, pmf_norm]
  have hMidApIdeal : ProbComp.eval (PRF.idealExperiment (tls13FSToApExpandPRF S A)) =
      ProbComp.eval (do
        let (pk, sk) ← S.sigKeyGen
        let x ← $ᵗ ZMod q
        let y ← $ᵗ ZMod q
        let rC ← $ᵗ R
        let rS ← $ᵗ R
        let sHTS ← $ᵗ K
        let dHS ← $ᵗ K
        tls13RunMatchedStage S A.toTLS13Mitm (tls13FSIdealCont S A) pk sk rC rS (x • S.g) (y • S.g)
          sHTS dHS) := by
    rw [PRF.eval_idealExperiment_eq_runWith_memoize]
    simp only [tls13FSToApExpandPRF, tls13RunMatchedStage, tls13FSIdealCont,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun keys =>
      congrArg (PMF.bind _) (funext fun x =>
        congrArg (PMF.bind _) (funext fun y =>
          congrArg (PMF.bind _) (funext fun rC =>
            congrArg (PMF.bind _) (funext fun rS =>
              congrArg (PMF.bind _) (funext fun sHTS => ?_))))))
    refine (PMF.bind_const (PMF.uniformOfFintype K) _).symm.trans
      (congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun p₁ => ?_)))
    split_ifs
    · simp [pmf_norm]
    · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbComp.eval_bind, pmf_norm]
      refine congrArg (PMF.bind _) (funext fun sig =>
        congrArg (PMF.bind _) (funext fun p₂ => ?_))
      split_ifs
      · simp [pmf_norm]
      · have hne : (TLS13Label.cApTraffic, S.apHash ⟨⟨⟨⟨rC, x • S.g⟩, p₂.1.sh, p₂.1.ee,
            p₂.1.cert⟩, p₂.1.certVerify⟩, p₂.1.finished⟩) ≠
            (TLS13Label.sApTraffic, S.apHash ⟨⟨⟨⟨rC, x • S.g⟩, p₂.1.sh, p₂.1.ee,
            p₂.1.cert⟩, p₂.1.certVerify⟩, p₂.1.finished⟩) := by
          intro h
          cases h
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_sample, memoize, List.lookup, beq_eq_false_iff_ne.mpr hne.symm,
          ProbComp.eval_bind, ProbComp.eval_uniform, pmf_norm,
          show (fun x : Bool => x) = id from rfl, PMF.map_id]
      · simp only [ProbOracleComp.runWith_sample, pmf_norm,
          show (fun x : Bool => x) = id from rfl, PMF.map_id]
  have hStage1 := matchedReal_to_uniformHs_adv_le S hg A.toTLS13Mitm (tls13FSCont S A)
  have hStage3 := matchedReal_to_uniformHs_adv_le S hg A.toTLS13Mitm (tls13FSIdealCont S A)
  have hBad := badCV_succProbability_le S A.toTLS13Mitm
  have hMatchedFSReal :
      (ProbComp.eval (tls13Prefix S A.toTLS13Mitm)).bind (fun o =>
        let ⟨pk, sk, x, _, _, _, ch, tS, flightC, st₂⟩ := o
        let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
        if decide (tCV_C = tS.fin.cv) then fReal o else PMF.pure false) =
      ProbComp.eval (ddhRealExperiment q S.g (tls13ToDDH S A.toTLS13Mitm (tls13FSCont S A))) := by
    refine matchedPrefix_eq_ddhReal S A.toTLS13Mitm (tls13FSCont S A)
      (fun pk sk x ch _ flightC st₂ =>
        match S.clientFinish pk x ch flightC with
        | none => ProbComp.eval (A.phase3 st₂ sk none)
        | some (_, ksC) =>
          ProbComp.eval (A.phase3 st₂ sk
            (some (ksC.clientAppTrafficSecret, ksC.serverAppTrafficSecret)))) ?_
    intro pk sk x y rC rS sig cvC finC st₂
    have hdhC : x • (y • S.g) = (x * y) • S.g := by rw [smul_smul]
    simp only [tls13FSCont, clientFinish, deriveKeySchedule, hdhC]
    cases S.sigVerify pk
        (S.cvSignMsg ⟨⟨rC, x • S.g⟩, ⟨rS, y • S.g⟩, S.serverEE, S.serverCert⟩) cvC &&
        decide (finC =
          S.mac (S.expand (S.expand (S.extractDH S.derivedEarly ((x * y) • S.g))
            .sHsTraffic (S.hsHash ⟨rC, x • S.g⟩ ⟨rS, y • S.g⟩)) .finished S.emptyHash)
            (S.finHash ⟨⟨⟨rC, x • S.g⟩, ⟨rS, y • S.g⟩, S.serverEE, S.serverCert⟩, cvC⟩)) <;>
      rfl
  have hMatchedFSIdeal :
      (ProbComp.eval (tls13Prefix S A.toTLS13Mitm)).bind (fun o =>
        let ⟨pk, sk, x, _, _, _, ch, tS, flightC, st₂⟩ := o
        let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
        if decide (tCV_C = tS.fin.cv) then fIdeal o else PMF.pure false) =
      ProbComp.eval (ddhRealExperiment q S.g
        (tls13ToDDH S A.toTLS13Mitm (tls13FSIdealCont S A))) := by
    refine matchedPrefix_eq_ddhReal S A.toTLS13Mitm (tls13FSIdealCont S A)
      (fun pk sk x ch _ flightC st₂ =>
        match S.clientFinish pk x ch flightC with
        | none => ProbComp.eval (A.phase3 st₂ sk none)
        | some _ =>
          (PMF.uniformOfFintype K).bind fun kc =>
            (PMF.uniformOfFintype K).bind fun ks => ProbComp.eval (A.phase3 st₂ sk (some (kc, ks))))
      ?_
    intro pk sk x y rC rS sig cvC finC st₂
    have hdhC : x • (y • S.g) = (x * y) • S.g := by rw [smul_smul]
    simp only [tls13FSIdealCont, clientFinish, deriveKeySchedule, hdhC]
    cases S.sigVerify pk
        (S.cvSignMsg ⟨⟨rC, x • S.g⟩, ⟨rS, y • S.g⟩, S.serverEE, S.serverCert⟩) cvC &&
        decide (finC =
          S.mac (S.expand (S.expand (S.extractDH S.derivedEarly ((x * y) • S.g))
            .sHsTraffic (S.hsHash ⟨rC, x • S.g⟩ ⟨rS, y • S.g⟩)) .finished S.emptyHash)
            (S.finHash ⟨⟨⟨rC, x • S.g⟩, ⟨rS, y • S.g⟩, S.serverEE, S.serverCert⟩, cvC⟩)) <;>
      simp [pmf_norm]
  rw [tls13FSAdvantage, Experiment.advantage, hRealEq, hIdealEq]
  refine hSplit.trans ?_
  rw [hMatchedFSReal, hMatchedFSIdeal]
  have hMid : Game.advantage (ProbComp.eval (do
        let (pk, sk) ← S.sigKeyGen
        let x ← $ᵗ ZMod q
        let y ← $ᵗ ZMod q
        let rC ← $ᵗ R
        let rS ← $ᵗ R
        let sHTS ← $ᵗ K
        let dHS ← $ᵗ K
        tls13RunMatchedStage S A.toTLS13Mitm (tls13FSCont S A) pk sk rC rS (x • S.g) (y • S.g)
          sHTS dHS))
      (ProbComp.eval (PRF.idealExperiment (tls13FSToApExpandPRF S A))) ≤
      KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.extractZero
        (PMF.uniformOfFintype K) (fun _ k => ProbComp.eval (tls13FSToMsExtractKDF S A k)) +
      PRF.advantage (fun k p => S.expand k p.1 p.2) (tls13FSToApExpandPRF S A) := by
    rw [hMidMs]
    refine (Game.advantage_triangle _
      (KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ()) (PMF.uniformOfFintype K)
        (fun _ ms => ProbComp.eval (tls13FSToMsExtractKDF S A ms))) _).trans
      (add_le_add le_rfl (by rw [hMidApReal]))
  have hBack := hMidApIdeal ▸ (Game.advantage_comm _ _ ▸ hStage3)
  have hChain := (Game.advantage_triangle _
      (ProbComp.eval (PRF.idealExperiment (tls13FSToApExpandPRF S A))) _).trans
    (add_le_add ((Game.advantage_triangle _ _ _).trans (add_le_add hStage1 hMid)) hBack)
  exact (add_le_add hBad hChain).trans_eq (by ac_rfl)

/-- **Headline Theorem 2 (`tls13_transcriptBinding_of_crhf`) — Active Transcript Binding of
TLS 1.3 1-RTT**: any active MITM `M` causing the honest client to accept on a full transcript
distinct from the honest server's yields an explicit transcript-hash collision, 1-time
signature forgery, DDH/KDF/PRF distinguisher, or 1-time `Finished` MAC forgery. -/
theorem tls13_transcriptBinding_of_crhf
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂) :
    Experiment.succProbability (tls13TranscriptBindingExperiment S M) ≤
      Experiment.succProbability
        (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
          (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (tls13ToSigForger S M)) +
      Experiment.succProbability (tls13CollisionExperiment S (tls13ToBindCRHF S M)) +
      ddhAdvantage q S.g (tls13ToDDH S M (tls13BindCont S)) +
      KeyDerivation.advantage (PMF.uniformOfFintype G) (fun _ => ())
        (S.extractDH S.derivedEarly) (PMF.uniformOfFintype K)
        (fun _ k => ProbComp.eval (tls13ToHsExtractKDF S M (tls13BindCont S) k)) +
      PRF.advantage (fun k p => S.expand k p.1 p.2)
        (tls13ToHsExpandPRF S M (tls13BindCont S)) +
      KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
        (fun sHTS => S.expand sHTS .finished S.emptyHash) (PMF.uniformOfFintype K)
        (fun _ fk => ProbComp.eval (tls13BindToFkKDF S M fk)) +
      Experiment.succProbability
        (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
          (fun fk d tag => decide (tag = S.mac fk d))
          (tls13BindToMACChoose S M) (tls13BindToMACGuess S M)) := by
  have hBindEq : ProbComp.eval (tls13TranscriptBindingExperiment S M) =
      (ProbComp.eval (tls13Prefix S M)).bind fun o =>
        let ⟨pk, _, x, _, _, _, ch, tS, flightC, _⟩ := o
        match S.clientFinish pk x ch flightC with
        | none => PMF.pure false
        | some (tC, _) => PMF.pure (decide (tC ≠ tS)) := by
    simp only [tls13TranscriptBindingExperiment, tls13Prefix, ProbComp.eval_bind,
      ProbComp.eval_pure, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
        congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
          congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ => ?_))))))))
    cases S.clientFinish _ _ _ _ <;> simp [pmf_norm]
  have hForgeEq :
      ProbComp.eval (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
        (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (tls13ToSigForger S M)) =
      (ProbComp.eval (tls13Prefix S M)).bind fun o =>
        let ⟨pk, _, _, _, _, _, ch, tS, flightC, _⟩ := o
        let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
        PMF.pure (S.sigVerify pk (S.cvSignMsg tCV_C) flightC.certVerify &&
          decide (S.cvSignMsg tCV_C ≠ S.cvSignMsg tS.fin.cv)) := by
    simp only [forgeExperiment, tls13ToSigForger, tls13Prefix, serverRespond,
      ProbOracleComp.runLogWith, ProbOracleComp.eval_runState, ProbOracleComp.logOracle,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      Signer.oneTime_nil, Signer.ofSign_apply, freshMessage, List.nil_append, List.map_cons,
      List.map_nil, List.mem_singleton, pmf_norm]
  have hCRHFEq :
      ProbComp.eval (tls13CollisionExperiment S (tls13ToBindCRHF S M)) =
      (ProbComp.eval (tls13Prefix S M)).bind fun o =>
        let ⟨_, _, _, _, _, _, ch, tS, flightC, _⟩ := o
        let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
        let tFin_C : TLS13FinTranscript G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
        if tCV_C ≠ tS.fin.cv then
          PMF.pure (decide (S.wire.encodeCVTranscript tCV_C ≠ S.wire.encodeCVTranscript tS.fin.cv ∧
            S.cvHash tCV_C = S.cvHash tS.fin.cv))
        else
          PMF.pure (decide
            (S.wire.encodeFinTranscript tFin_C ≠ S.wire.encodeFinTranscript tS.fin ∧
             S.finHash tFin_C = S.finHash tS.fin)) := by
    simp only [tls13CollisionExperiment, tls13ToBindCRHF, tls13Prefix, TLS13Scheme.cvHash,
      TLS13Scheme.finHash, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
        congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
          congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ => ?_))))))))
    split_ifs
    · simp only [pmf_norm]
      exact congrArg PMF.pure (decide_eq_decide.mpr Iff.rfl)
    · simp only [pmf_norm]
      exact congrArg PMF.pure (decide_eq_decide.mpr Iff.rfl)
  have hMatchedBindEq :
      (ProbComp.eval (tls13Prefix S M)).bind (fun o =>
        let ⟨pk, _, x, _, _, _, ch, tS, flightC, _⟩ := o
        let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
        let tFin_C : TLS13FinTranscript G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
        if decide (tCV_C = tS.fin.cv) then
          match S.clientFinish pk x ch flightC with
          | none => PMF.pure false
          | some _ => PMF.pure (decide (S.finHash tFin_C ≠ S.finHash tS.fin))
        else PMF.pure false) =
      ProbComp.eval (ddhRealExperiment q S.g (tls13ToDDH S M (tls13BindCont S))) := by
    refine matchedPrefix_eq_ddhReal S M (tls13BindCont S)
      (fun pk _ x ch tS flightC _ =>
        match S.clientFinish pk x ch flightC with
        | none => PMF.pure false
        | some _ => PMF.pure (decide
            (S.finHash ⟨⟨ch, flightC.sh, flightC.ee, flightC.cert⟩, flightC.certVerify⟩ ≠
              S.finHash tS.fin))) ?_
    intro pk sk x y rC rS sig cvC finC st₂
    have hdhC : x • (y • S.g) = (x * y) • S.g := by rw [smul_smul]
    simp only [tls13BindCont, clientFinish, deriveKeySchedule, hdhC, ProbComp.eval_pure]
    cases S.sigVerify pk
        (S.cvSignMsg ⟨⟨rC, x • S.g⟩, ⟨rS, y • S.g⟩, S.serverEE, S.serverCert⟩) cvC <;>
      cases decide (finC =
        S.mac (S.expand (S.expand (S.extractDH S.derivedEarly ((x * y) • S.g))
          .sHsTraffic (S.hsHash ⟨rC, x • S.g⟩ ⟨rS, y • S.g⟩)) .finished S.emptyHash)
          (S.finHash ⟨⟨⟨rC, x • S.g⟩, ⟨rS, y • S.g⟩, S.serverEE, S.serverCert⟩, cvC⟩)) <;>
      simp
  -- Pointwise 3-way split of `tls13TranscriptBindingExperiment`
  have hPointSplit :
      Experiment.succProbability (tls13TranscriptBindingExperiment S M) ≤
      (Experiment.succProbability
        (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
          (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (tls13ToSigForger S M)) +
       Experiment.succProbability (tls13CollisionExperiment S (tls13ToBindCRHF S M))) +
      Experiment.succProbability (ddhRealExperiment q S.g (tls13ToDDH S M (tls13BindCont S))) := by
    rw [Experiment.succProbability, Experiment.succProbability, Experiment.succProbability,
      Experiment.succProbability, hBindEq, hForgeEq, hCRHFEq, ← hMatchedBindEq]
    refine (Game.succProbability_bind_le_add_on_support _ (g₁ := fun o =>
      let ⟨pk, _, x, _, _, _, ch, tS, flightC, _⟩ := o
      let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
      let tFin_C : TLS13FinTranscript G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
      if tCV_C ≠ tS.fin.cv then
        PMF.pure (S.sigVerify pk (S.cvSignMsg tCV_C) flightC.certVerify)
      else
        PMF.pure (decide
          (S.wire.encodeFinTranscript tFin_C ≠ S.wire.encodeFinTranscript tS.fin ∧
           S.finHash tFin_C = S.finHash tS.fin)))
      (g₂ := fun o =>
        let ⟨pk, _, x, _, _, _, ch, tS, flightC, _⟩ := o
        let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
        let tFin_C : TLS13FinTranscript G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
        if decide (tCV_C = tS.fin.cv) then
          match S.clientFinish pk x ch flightC with
          | none => PMF.pure false
          | some _ => PMF.pure (decide (S.finHash tFin_C ≠ S.finHash tS.fin))
        else PMF.pure false) ?_).trans (add_le_add ?_ le_rfl)
    · intro o ho
      simp only [tls13Prefix, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ho
      obtain ⟨keys, _, x, _, y, _, rC, _, rS, _, p₁, _, sr, hsr, p₂, _, rfl⟩ := ho
      simp only [serverRespond, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsr
      obtain ⟨sig, _, rfl⟩ := hsr
      rcases p₁ with ⟨ch', st₁⟩
      rcases p₂ with ⟨flightC, st₂⟩
      dsimp only
      set ch : TLS13ClientHello G R := S.clientInit rC x
      set sh : TLS13ServerHello G R := ⟨rS, y • S.g⟩
      set tCV_S : TLS13CVTranscript G R Aux := ⟨ch', sh, S.serverEE, S.serverCert⟩
      set tFin_S : TLS13FinTranscript G R Aux Sig := ⟨tCV_S, sig⟩
      set sHTS_S := S.expand (S.extractDH S.derivedEarly (y • ch'.ephemeralShare))
        .sHsTraffic (S.hsHash ch' sh)
      set tS : TLS13FullTranscript G R Aux Sig K :=
        ⟨tFin_S, S.mac (S.expand sHTS_S .finished S.emptyHash) (S.finHash tFin_S)⟩
      set tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
      set tFin_C : TLS13FinTranscript G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
      by_cases hcv : tCV_C = tCV_S
      · cases hcf : S.clientFinish keys.1 x ch flightC with
        | none => simp [Game.succProbability]
        | some res =>
          rcases res with ⟨tC, ksC⟩
          have hcf' := hcf
          simp only [clientFinish] at hcf'
          split_ifs at hcf' with hok
          cases hcf'
          obtain ⟨_, hfinC⟩ := Bool.and_eq_true _ _ |>.mp hok
          by_cases hne : (⟨tFin_C, flightC.finished⟩ : TLS13FullTranscript G R Aux Sig K) ≠ tS
          · have hchEq : ch = ch' := congrArg TLS13CVTranscript.ch hcv
            have hshEq : flightC.sh = sh := congrArg TLS13CVTranscript.sh hcv
            have hdh : x • flightC.sh.ephemeralShare = y • ch'.ephemeralShare := by
              rw [hshEq, ← hchEq]
              simp only [ch, sh, clientInit, smul_smul, mul_comm]
            have hsHTSEq :
                S.expand (S.extractDH S.derivedEarly (x • flightC.sh.ephemeralShare))
                  .sHsTraffic (S.hsHash ch flightC.sh) = sHTS_S := by
              rw [hdh, hchEq, hshEq]
            have hfinCEq : flightC.finished =
                S.mac (S.expand sHTS_S .finished S.emptyHash) (S.finHash tFin_C) := by
              have hfinC' := of_decide_eq_true hfinC
              simpa only [deriveKeySchedule, hsHTSEq] using hfinC'
            rcases S.tls13_transcriptBinding_dichotomy hfinCEq rfl hne with ⟨henc, hh⟩ | ⟨hh, _⟩
            · simp only [hcv, ne_eq, not_true_eq_false, ↓reduceIte, decide_true]
              rw [show decide (S.wire.encodeFinTranscript tFin_C ≠
                    S.wire.encodeFinTranscript tFin_S ∧ S.finHash tFin_C = S.finHash tFin_S) = true
                  from decide_eq_true ⟨henc, hh⟩]
              simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
              exact le_trans (Game.succProbability_le_one _) le_self_add
            · simp only [hcv, ne_eq, not_true_eq_false, ↓reduceIte, decide_true]
              rw [show decide (S.finHash tFin_C ≠ S.finHash tFin_S) = true
                  from decide_eq_true hh]
              simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
              exact le_trans (Game.succProbability_le_one _) le_add_self
          · dsimp only
            have heq' :
                (⟨⟨⟨ch, flightC.sh, flightC.ee, flightC.cert⟩, flightC.certVerify⟩,
                  flightC.finished⟩ : TLS13FullTranscript G R Aux Sig K) = tS :=
              not_not.mp hne
            rw [show decide ((⟨⟨⟨ch, flightC.sh, flightC.ee, flightC.cert⟩, flightC.certVerify⟩,
                  flightC.finished⟩ : TLS13FullTranscript G R Aux Sig K) ≠ tS) = false
                from decide_eq_false (not_not.mpr heq')]
            simp only [Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
              ENNReal.toNNReal_zero]
            exact zero_le
      · cases hcf : S.clientFinish keys.1 x ch flightC with
        | none => simp [Game.succProbability]
        | some res =>
          have hcf' := hcf
          simp only [clientFinish] at hcf'
          split_ifs at hcf' with hok
          obtain ⟨hsig, _⟩ := Bool.and_eq_true _ _ |>.mp hok
          have hsig' : S.sigVerify keys.1 (S.cvSignMsg tCV_C) flightC.certVerify = true := hsig
          simp only [hcv, ne_eq, not_false_eq_true, ↓reduceIte, hsig', Game.succProbability,
            PMF.pure_apply_self, ENNReal.toNNReal_one]
          exact le_trans (Game.succProbability_le_one _) le_self_add
    · refine Game.succProbability_bind_le_add_on_support _ fun o _ => ?_
      rcases o with ⟨pk, sk, x, y, rC, rS, ch, tS, flightC, st₂⟩
      let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
      let tFin_C : TLS13FinTranscript G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
      by_cases hcv : tCV_C ≠ tS.fin.cv
      · by_cases hsig : S.sigVerify pk (S.cvSignMsg tCV_C) flightC.certVerify = true
        · by_cases hh : S.cvHash tCV_C = S.cvHash tS.fin.cv
          · have henc : S.wire.encodeCVTranscript tCV_C ≠ S.wire.encodeCVTranscript tS.fin.cv :=
              fun he => hcv (S.wire.encodeCVTranscript_injective he)
            simp [tCV_C, hcv, hsig, hh, henc]
          · have hmsgNe : S.cvSignMsg tCV_C ≠ S.cvSignMsg tS.fin.cv :=
              fun hm => hh (S.digestBytes_injective (certVerifyInput_injective hm))
            simp [tCV_C, hcv, hsig, hmsgNe]
        · simp [tCV_C, hcv, hsig]
      · simp [tCV_C, hcv]
  -- Now chain the matched-transcript MAC forgery branch through DDH + HsExtract + HsExpand +
  -- FkExpand + oneTimeForgeExperiment.
  have hStage := matchedReal_to_uniformHs_adv_le S hg M (tls13BindCont S)
  have hFkReal : ProbComp.eval (do
        let (pk, sk) ← S.sigKeyGen
        let x ← $ᵗ ZMod q
        let y ← $ᵗ ZMod q
        let rC ← $ᵗ R
        let rS ← $ᵗ R
        let sHTS ← $ᵗ K
        let dHS ← $ᵗ K
        tls13RunMatchedStage S M (tls13BindCont S) pk sk rC rS (x • S.g) (y • S.g) sHTS dHS) =
      KeyDerivation.realOutput (PMF.uniformOfFintype K) (fun _ => ())
        (fun sHTS => S.expand sHTS .finished S.emptyHash)
        (fun _ fk => ProbComp.eval (tls13BindToFkKDF S M fk)) := by
    simp only [tls13RunMatchedStage, tls13BindCont, KeyDerivation.realOutput, tls13BindToFkKDF,
      ProbComp.eval_bind, ProbComp.eval_uniform, pmf_norm]
    pmf_swap
  have hFkIdealLe :
      Game.succProbability (KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ())
        (PMF.uniformOfFintype K) (fun _ fk => ProbComp.eval (tls13BindToFkKDF S M fk))) ≤
      Experiment.succProbability
        (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
          (fun fk d tag => decide (tag = S.mac fk d))
          (tls13BindToMACChoose S M) (tls13BindToMACGuess S M)) := by
    have hLhs : KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ())
          (PMF.uniformOfFintype K) (fun _ fk => ProbComp.eval (tls13BindToFkKDF S M fk)) =
        (PMF.uniformOfFintype K).bind fun fk =>
          (ProbComp.eval (tls13BindToMACChoose S M)).bind fun p =>
            let (m, st) := p
            if st.matchedCH then
              (ProbComp.eval (M.phase2 st.st₁ ⟨st.sh, S.serverEE, S.serverCert, st.sig,
                S.mac fk m⟩)).bind fun p₂ =>
                let tCV_C : TLS13CVTranscript G R Aux :=
                  ⟨st.ch, p₂.1.sh, p₂.1.ee, p₂.1.cert⟩
                let tCV_S : TLS13CVTranscript G R Aux :=
                  ⟨st.ch, st.sh, S.serverEE, S.serverCert⟩
                if tCV_C ≠ tCV_S then PMF.pure false
                else
                  let tFin_C : TLS13FinTranscript G R Aux Sig := ⟨tCV_C, p₂.1.certVerify⟩
                  PMF.pure (S.sigVerify st.pk (S.cvSignMsg tCV_C) p₂.1.certVerify &&
                    decide (S.finHash tFin_C ≠ m) &&
                    decide (p₂.1.finished = S.mac fk (S.finHash tFin_C)))
            else PMF.pure false := by
      simp only [KeyDerivation.idealOutput, PMF.bind_const, tls13BindToFkKDF, tls13BindToMACChoose,
        ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
      pmf_swap with fk keys x y rC rS
      refine congrArg (PMF.bind _) (funext fun p₁ => ?_)
      by_cases hch : p₁.1 = ⟨rC, x • S.g⟩
      · simp only [ne_eq, hch, not_true_eq_false, ↓reduceIte, decide_true, pmf_norm]
        refine congrArg (PMF.bind _) (funext fun sig =>
          congrArg (PMF.bind _) (funext fun p₂ => ?_))
        split_ifs <;> simp [ProbComp.eval_pure]
      · simp only [ne_eq, hch, not_false_eq_true, ↓reduceIte, decide_false, Bool.false_eq_true,
          ProbComp.eval_pure, PMF.bind_const]
    have hRhs : ProbComp.eval
          (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
            (fun fk d tag => decide (tag = S.mac fk d))
            (tls13BindToMACChoose S M) (tls13BindToMACGuess S M)) =
        (PMF.uniformOfFintype K).bind fun fk =>
          (ProbComp.eval (tls13BindToMACChoose S M)).bind fun p =>
            let (m, st) := p
            (ProbComp.eval (M.phase2 st.st₁ ⟨st.sh, S.serverEE, S.serverCert, st.sig,
              S.mac fk m⟩)).bind fun p₂ =>
              let tCV_C : TLS13CVTranscript G R Aux :=
                ⟨st.ch, p₂.1.sh, p₂.1.ee, p₂.1.cert⟩
              let tFin_C : TLS13FinTranscript G R Aux Sig := ⟨tCV_C, p₂.1.certVerify⟩
              PMF.pure (freshPair (S.finHash tFin_C) p₂.1.finished [(m, S.mac fk m)] &&
                decide (p₂.1.finished = S.mac fk (S.finHash tFin_C))) := by
      simp only [oneTimeForgeExperiment, tls13BindToMACGuess, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
    rw [Experiment.succProbability, hLhs, hRhs]
    refine Game.succProbability_bind_mono_on_support _ fun fk _ =>
      Game.succProbability_bind_mono_on_support _ fun p _ => ?_
    rcases p with ⟨m, st⟩
    dsimp only
    split_ifs
    · refine Game.succProbability_bind_mono_on_support _ fun p₂ _ => ?_
      split_ifs
      · simp [Game.succProbability]
      · by_cases hne : S.finHash ⟨⟨st.ch, p₂.1.sh, p₂.1.ee, p₂.1.cert⟩, p₂.1.certVerify⟩ ≠ m
        · have hfp : freshPair
              (S.finHash ⟨⟨st.ch, p₂.1.sh, p₂.1.ee, p₂.1.cert⟩, p₂.1.certVerify⟩)
              p₂.1.finished [(m, S.mac fk m)] = true := by
            simp only [freshPair, List.mem_singleton, Prod.mk.injEq, decide_eq_true_eq]
            exact fun h => hne h.1
          cases htag : decide (p₂.1.finished =
              S.mac fk (S.finHash ⟨⟨st.ch, p₂.1.sh, p₂.1.ee, p₂.1.cert⟩, p₂.1.certVerify⟩))
          · simp [Game.succProbability]
          · cases S.sigVerify st.pk
              (S.cvSignMsg ⟨st.ch, p₂.1.sh, p₂.1.ee, p₂.1.cert⟩) p₂.1.certVerify
            · simp [Game.succProbability]
            · simp [hne, hfp]
        · simp [hne, Game.succProbability]
    · simp [Game.succProbability]
  have htri := Game.advantage_triangle
    (ProbComp.eval (ddhRealExperiment q S.g (tls13ToDDH S M (tls13BindCont S))))
    (KeyDerivation.realOutput (PMF.uniformOfFintype K) (fun _ => ())
      (fun sHTS => S.expand sHTS .finished S.emptyHash)
      (fun _ fk => ProbComp.eval (tls13BindToFkKDF S M fk)))
    (PMF.pure false)
  have htri2 := Game.advantage_triangle
    (KeyDerivation.realOutput (PMF.uniformOfFintype K) (fun _ => ())
      (fun sHTS => S.expand sHTS .finished S.emptyHash)
      (fun _ fk => ProbComp.eval (tls13BindToFkKDF S M fk)))
    (KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ())
      (PMF.uniformOfFintype K) (fun _ fk => ProbComp.eval (tls13BindToFkKDF S M fk)))
    (PMF.pure false)
  rw [Game.advantage_pure_false, Game.advantage_pure_false] at htri htri2
  rw [hFkReal] at hStage
  have hDDHToMac := htri.trans (add_le_add hStage (htri2.trans (add_le_add le_rfl hFkIdealLe)))
  have hFinal := hPointSplit.trans (add_le_add le_rfl hDDHToMac)
  simpa only [Experiment.succProbability, KeyDerivation.advantage, add_assoc] using hFinal

end SecurityProofs

end TLS13Scheme

/-! ### 5. Concrete finite non-vacuity witness (`G = ZMod 7`) -/

private def zmod7Byte (x : ZMod 7) : Byte := ⟨x.val, lt_trans x.val_lt (by decide)⟩

private theorem zmod7Byte_injective : Function.Injective zmod7Byte := fun _ _ h =>
  ZMod.val_injective 7 (Fin.mk.inj h)

private def tls13ZMod7Scheme :
    TLS13Scheme (ZMod 7) 7 (ZMod 7) Unit (ZMod 7) (ZMod 7) Unit Unit (ZMod 7) where
  g := 1
  earlySecret := 0
  emptyHash := 0
  extractDH _ z := z
  extractZero k := k
  expand k l d := k + d + match l with
    | .derived => 1 | .cHsTraffic => 2 | .sHsTraffic => 3
    | .finished => 4 | .cApTraffic => 5 | .sApTraffic => 6
  hash bs := (bs.length : ZMod 7)
  digestBytes d := [zmod7Byte d]
  digestBytes_injective _ _ h := zmod7Byte_injective (List.cons.inj h).1
  mac fk d := fk + d
  sigKeyGen := pure ((), ())
  sigSign _ m := pure (m.length : ZMod 7)
  sigVerify _ m σ := decide (σ = (m.length : ZMod 7))
  serverEE := ()
  serverCert := ()
  wire :=
    { encodeCH := fun ch => [zmod7Byte ch.clientRandom, zmod7Byte ch.ephemeralShare]
      encodeSH := fun sh => [zmod7Byte sh.serverRandom, zmod7Byte sh.ephemeralShare]
      encodeAux := fun _ => []
      encodeSig := fun s => [zmod7Byte s]
      encodeTag := fun k => [zmod7Byte k]
      encodeCH_injective := fun a b h => by
        cases a
        cases b
        simp only [List.cons.injEq, and_true] at h
        exact congrArg₂ TLS13ClientHello.mk (zmod7Byte_injective h.1) (zmod7Byte_injective h.2)
      encodeSH_injective := fun a b h => by
        cases a
        cases b
        simp only [List.cons.injEq, and_true] at h
        exact congrArg₂ TLS13ServerHello.mk (zmod7Byte_injective h.1) (zmod7Byte_injective h.2)
      encodeAux_injective := fun _ _ _ => rfl
      encodeSig_injective := fun _ _ h => zmod7Byte_injective (List.cons.inj h).1
      encodeTag_injective := fun _ _ h => zmod7Byte_injective (List.cons.inj h).1
      encodeCH_lt := fun _ => by simp
      encodeSH_lt := fun _ => by simp
      encodeAux_lt := fun _ => by simp
      encodeSig_lt := fun _ => by simp
      encodeTag_lt := fun _ => by simp }

/-- Concrete non-vacuity witness on prime-order `G = ZMod 7` (`g = 1`): verifies `SigCorrect`,
`tls13_honest_agreement`, distinct application traffic keys, and concrete instantiation of
`tls13_forwardSecrecy_adv_le` and `tls13_transcriptBinding_of_crhf`. -/
private example :
    let S := tls13ZMod7Scheme
    let A : TLS13Scheme.TLS13FSAdversary (ZMod 7) (ZMod 7) Unit (ZMod 7) (ZMod 7)
        Unit Unit Unit Unit :=
      ⟨⟨fun _ ch => pure (ch, ()), fun _ fl => pure (fl, ())⟩, fun _ _ _ => pure false⟩
    S.SigCorrect ∧
      (∀ o ∈ (ProbComp.eval S.honestRun).support,
        o.clientOutput = some (o.serverTranscript, o.serverKeys) ∧
          o.serverKeys.clientAppTrafficSecret ≠ o.serverKeys.serverAppTrafficSecret) ∧
      (∃ bound : ℝ≥0, S.tls13FSAdvantage A ≤ bound ∧ S.tls13FSAdvantage A = 0) ∧
      (∃ bound : ℝ≥0,
        Experiment.succProbability (S.tls13TranscriptBindingExperiment A.toTLS13Mitm) ≤ bound ∧
        Experiment.succProbability (S.tls13TranscriptBindingExperiment A.toTLS13Mitm) = 0) := by
  intro S A
  have hsig : S.SigCorrect := fun _ _ _ _ hσ => by
    simp only [S, tls13ZMod7Scheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ
    subst hσ
    simp [S, tls13ZMod7Scheme]
  have hbi : Function.Bijective fun c : ZMod 7 => c • S.g :=
    ⟨fun _ _ h => by simpa [S, tls13ZMod7Scheme] using h,
     fun y => ⟨y, by simp [S, tls13ZMod7Scheme]⟩⟩
  refine ⟨hsig, fun o ho => ?_, ⟨_, S.tls13_forwardSecrecy_adv_le hbi A, ?_⟩,
    ⟨_, S.tls13_transcriptBinding_of_crhf hbi A.toTLS13Mitm, ?_⟩⟩
  · refine ⟨S.tls13_honest_agreement hsig o ho, ?_⟩
    simp only [TLS13Scheme.honestRun, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ho
    obtain ⟨_, _, _, _, _, _, _, _, _, _, sr, hsr, rfl⟩ := ho
    simp only [TLS13Scheme.serverRespond, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsr
    obtain ⟨_, _, rfl⟩ := hsr
    exact fun hEq => absurd (add_left_cancel hEq : (5 : ZMod 7) = 6) (by decide)
  · have hconst (b : Bool) : ProbComp.eval (S.tls13FSExperiment A b) = PMF.pure false := by
      simp only [TLS13Scheme.tls13FSExperiment, A, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind]
      refine (congrArg (PMF.bind _) (funext fun _ =>
        (congrArg (PMF.bind _) (funext fun _ =>
        (congrArg (PMF.bind _) (funext fun _ =>
        (congrArg (PMF.bind _) (funext fun _ =>
        (congrArg (PMF.bind _) (funext fun _ =>
        (congrArg (PMF.bind _) (funext fun _ => ?_)).trans (PMF.bind_const _ _))).trans
          (PMF.bind_const _ _))).trans (PMF.bind_const _ _))).trans
          (PMF.bind_const _ _))).trans (PMF.bind_const _ _))).trans (PMF.bind_const _ _)
      cases S.clientFinish _ _ _ _
      · exact ProbComp.eval_pure false
      · cases b
        · simp [ProbComp.eval_pure]
        · simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
    rw [TLS13Scheme.tls13FSAdvantage, Experiment.advantage, hconst false, hconst true,
      Game.advantage_self]
  · have h0 : ProbComp.eval (S.tls13TranscriptBindingExperiment A.toTLS13Mitm) =
        (ProbComp.eval S.honestRun).bind fun o =>
          match o.clientOutput with
          | none => PMF.pure false
          | some (tC, _) => PMF.pure (decide (tC ≠ o.serverTranscript)) := by
      simp only [TLS13Scheme.tls13TranscriptBindingExperiment, TLS13Scheme.honestRun, A,
        ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
      refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
        congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
          congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ => ?_))))))
      cases S.clientFinish _ _ _ _ <;> rfl
    rw [Experiment.succProbability, h0]
    refine le_antisymm ((Game.succProbability_bind_mono_on_support (g := fun _ => PMF.pure false) _
      fun o ho => ?_).trans_eq (by simp [Game.succProbability])) zero_le
    rw [S.tls13_honest_agreement hsig o ho]
    simp [Game.succProbability]

end Cslib.Crypto.Protocols.Handshake
