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
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.PRF.Finite
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap

/-!
# Noise Protocol Framework (`Noise_XX`) Handshake Core

Formalization of the Noise Protocol Framework (`Noise_XX`, Perrin 2018) 3-message mutual
authenticated Diffie–Hellman handshake (`-> e`, `<- e, ee, s, es`, `-> s, se`) over an additive
`ZMod q`-module `G`:

* **Symmetric state & 3-message `Noise_XX` execution (`NoiseSymmetricState`, `NoiseXXScheme`):**
  chaining-key/transcript-hash state `(ck, h)` with `mixHash`, `mixKey`, `split`, AEAD static-key
  and payload encryption (`NoiseAEAD`), and `init1` / `resp1` / `init2` / `resp2`.
* **Exact honest-run agreement (`noiseXX_honest_agreement`):** under AEAD correctness, honest
  initiator and responder derive identical peer static keys, handshake hash `h`, and split
  transport keys `(k₁, k₂)`.
* **Passive forward secrecy (`noiseXX_forwardSecrecy_adv_le`):** concrete bound in `ℝ≥0` against
  a passive eavesdropper when *both* static private keys `(s_i, s_r)` are compromised after session
  completion, reducing to `ddhAdvantage` on `(e_i, e_r)`, `KeyDerivation.advantage` on `ee` and
  `split`, and `PRF.advantage` on the `es` and `se` chaining steps.
* **Known-ephemeral Key-Compromise Impersonation (KCI) resistance
  (`noiseXX_kci_impersonation_adv_le`):** even when the responder's own static private key `s_r` is
  compromised *before* the handshake, an active known-ephemeral adversary choosing an ephemeral
  scalar `e_a` cannot impersonate the honest initiator `S_i` beyond `ddhAdvantage` on `(s_i, e_r)`
  plus dual-PRF advantage of `hkdf2` on `se` plus 0-query AEAD ciphertext forgery
  (`noiseAEADZeroForgeExperiment`).

## Scope

This module analyzes the single-session `Noise_XX` handshake core at fixed group and primitive
parameters (with exact uniform scalar draws `$ᵗ ZMod q` matching `Cslib.Crypto.ddhAdvantage`),
with explicit zero-payload handshake messages and known-ephemeral KCI attackers (`e_a : ZMod q`,
avoiding snPRF-ODH on arbitrary adversarially-chosen group points). Strict-PPT efficiency
certificates for every reduction live in
`CslibFrontier.Crypto.Protocols.Handshake.HandshakeEfficiency`.

## References

* T. Perrin, *The Noise Protocol Framework*, Revision 34, July 2018, Sections 4–7.
* B. Dowling, P. Rösler, J. Schwenk, *Flexible Authenticated and Confidential Channel
  Establishment (fACCE): Analyzing the Noise Protocol Framework*, PKC 2019.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], §§8.10.1,
  10.5, 11.5.
-/

public section

namespace Cslib.Crypto.Protocols.Handshake

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### 1. Noise AEAD, symmetric state, and `Noise_XX` execution -/

/-- Deterministic nonce-indexed AEAD interface used inside Noise handshake flights
(`EncryptWithAd` / `DecryptWithAd` per Noise Rev 34 §§5.1–5.3, with per-key nonce counter `n`). -/
structure NoiseAEAD (K AD PT CT : Type) where
  /-- Authenticated encryption under key `k`, nonce `n`, and associated data `ad`. -/
  encrypt : K → ℕ → AD → PT → CT
  /-- Authenticated decryption under key `k`, nonce `n`, and associated data `ad`, returning `none`
  on authentication failure. -/
  decrypt : K → ℕ → AD → CT → Option PT

/-- Correctness of a `NoiseAEAD` instance: decrypting any honest ciphertext at the same `(k, n, ad)`
recovers the plaintext. -/
@[expose] def NoiseAEAD.Correct {K AD PT CT : Type} (E : NoiseAEAD K AD PT CT) : Prop :=
  ∀ k n ad pt, E.decrypt k n ad (E.encrypt k n ad pt) = some pt

/-- Zero-query AEAD ciphertext-forgery experiment at fixed nonce `n`: sample a fresh key `k ← $ᵗ K`,
run `forger` to produce `(ad, ct)`, and win iff `decrypt k n ad ct` accepts. -/
@[expose] noncomputable def noiseAEADZeroForgeExperiment {K AD PT CT : Type} [Fintype K]
    [Nonempty K] (E : NoiseAEAD K AD PT CT) (n : ℕ) (forger : ProbComp (AD × CT)) :
    Experiment := do
  let k ← $ᵗ K
  let (ad, ct) ← forger
  return (E.decrypt k n ad ct).isSome

/-- Noise `SymmetricState` pairing the chaining key `ck` and running handshake hash `h`. -/
structure NoiseSymmetricState (K D : Type) where
  /-- Chaining key `ck`. -/
  chainingKey : K
  /-- Running handshake transcript hash `h`. -/
  handshakeHash : D
  deriving DecidableEq

/-- Fixed-parameter specification of the `Noise_XX` handshake core over an additive
`ZMod q`-module `G`. -/
structure NoiseXXScheme (G : Type) (q : ℕ) (K D CTStatic CTEmpty : Type) where
  /-- Group generator `g`. -/
  g : G
  /-- Initial chaining key `ck₀ = H(protocol_name)`. -/
  initChainingKey : K
  /-- Initial handshake hash `h₀ = H(ck₀ || prologue)`. -/
  initHash : D
  /-- Transcript hash chaining step `H(h || data)`. -/
  mixHashOp : D → List Byte → D
  /-- Two-output HKDF chaining step `HKDF(ck, dh) = (ck', temp_k)`. -/
  hkdf2 : K → G → K × K
  /-- Final transport-key derivation `Split(ck) = (k₁, k₂)`. -/
  splitOp : K → K × K
  /-- AEAD encrypting a static public key `s ∈ G` with AD `h`. -/
  aeadStatic : NoiseAEAD K D G CTStatic
  /-- AEAD authenticating an empty handshake payload with AD `h`. -/
  aeadEmpty : NoiseAEAD K D Unit CTEmpty
  /-- Wire serializer for group elements. -/
  encodeGroup : G → List Byte
  /-- Wire serializer for encrypted static public keys. -/
  encodeCTStatic : CTStatic → List Byte
  /-- Wire serializer for encrypted empty payloads. -/
  encodeCTEmpty : CTEmpty → List Byte

/-- Message 1 of `Noise_XX` (`-> e`): initiator's ephemeral public key `E_i`. -/
structure NoiseXXMsg1 (G : Type) where
  /-- Initiator ephemeral key `E_i = e_i • g`. -/
  ephemeral : G
  deriving DecidableEq

/-- Message 2 of `Noise_XX` (`<- e, ee, s, es`): responder's ephemeral key `E_r`, encrypted static
key `S_r`, and encrypted empty payload. -/
structure NoiseXXMsg2 (G CTStatic CTEmpty : Type) where
  /-- Responder ephemeral key `E_r = e_r • g`. -/
  ephemeral : G
  /-- AEAD encryption of responder static public key `S_r` under `k_ee`. -/
  encStatic : CTStatic
  /-- AEAD authentication of empty payload under `k_es`. -/
  encPayload : CTEmpty
  deriving DecidableEq

/-- Message 3 of `Noise_XX` (`-> s, se`): initiator's encrypted static key `S_i` and encrypted empty
payload. -/
structure NoiseXXMsg3 (CTStatic CTEmpty : Type) where
  /-- AEAD encryption of initiator static public key `S_i` under `k_es`. -/
  encStatic : CTStatic
  /-- AEAD authentication of empty payload under `k_se`. -/
  encPayload : CTEmpty
  deriving DecidableEq

/-- Full 3-message `Noise_XX` handshake transcript. -/
structure NoiseXXTranscript (G CTStatic CTEmpty : Type) where
  /-- Message 1 (`-> e`). -/
  msg1 : NoiseXXMsg1 G
  /-- Message 2 (`<- e, ee, s, es`). -/
  msg2 : NoiseXXMsg2 G CTStatic CTEmpty
  /-- Message 3 (`-> s, se`). -/
  msg3 : NoiseXXMsg3 CTStatic CTEmpty
  deriving DecidableEq

/-- Session output upon completing `Noise_XX`: authenticated peer static public key, final
handshake hash `h`, and split transport keys `(k₁, k₂)`. -/
structure NoiseXXSession (G K D : Type) where
  /-- Authenticated remote static public key. -/
  peerStatic : G
  /-- Final handshake hash `h`. -/
  handshakeHash : D
  /-- Transport key pair `(k₁, k₂)` from `split`. -/
  transportKeys : K × K
  deriving DecidableEq

namespace NoiseXXScheme

section Core

variable {G K D CTStatic CTEmpty : Type} {q : ℕ} [AddCommGroup G] [Module (ZMod q) G]
  (S : NoiseXXScheme G q K D CTStatic CTEmpty)

/-- Initial symmetric state `⟨initChainingKey, initHash⟩`. -/
@[expose] def initState : NoiseSymmetricState K D :=
  ⟨S.initChainingKey, S.initHash⟩

/-- `MixHash(data)`: update `h ← H(h || data)`. -/
@[expose] def mixHash (st : NoiseSymmetricState K D) (data : List Byte) :
    NoiseSymmetricState K D :=
  ⟨st.chainingKey, S.mixHashOp st.handshakeHash data⟩

/-- `MixKey(dh)`: compute `(ck', temp_k) = hkdf2 ck dh`, update `ck ← ck'`, and return `temp_k`. -/
@[expose] def mixKey (st : NoiseSymmetricState K D) (dh : G) :
    NoiseSymmetricState K D × K :=
  let (ck', k) := S.hkdf2 st.chainingKey dh
  (⟨ck', st.handshakeHash⟩, k)

/-- `Split()`: derive the transport key pair `(k₁, k₂) = splitOp ck`. -/
@[expose] def split (st : NoiseSymmetricState K D) : K × K :=
  S.splitOp st.chainingKey

/-- `Noise_XX` message 1 (`-> e`): initiator sends `E_i = e_i • g` and updates `h`. -/
@[expose] def init1 (eI : ZMod q) : NoiseXXMsg1 G × NoiseSymmetricState K D :=
  let ePub := eI • S.g
  (⟨ePub⟩, S.mixHash S.initState (S.encodeGroup ePub))

/-- `Noise_XX` message 2 (`<- e, ee, s, es`): responder processes `msg₁`, sends `msg₂`, and retains
the intermediate symmetric state and key `k_es` for decrypting `msg₃`. -/
@[expose] def resp1 (sR eR : ZMod q) (msg₁ : NoiseXXMsg1 G) :
    NoiseXXMsg2 G CTStatic CTEmpty × NoiseSymmetricState K D × K :=
  let st₁ := S.mixHash S.initState (S.encodeGroup msg₁.ephemeral)
  let eRPub := eR • S.g
  let st₂ := S.mixHash st₁ (S.encodeGroup eRPub)
  let (st₃, kEE) := S.mixKey st₂ (eR • msg₁.ephemeral)
  let ctSR := S.aeadStatic.encrypt kEE 0 st₃.handshakeHash (sR • S.g)
  let st₄ := S.mixHash st₃ (S.encodeCTStatic ctSR)
  let (st₅, kES) := S.mixKey st₄ (sR • msg₁.ephemeral)
  let ctP₂ := S.aeadEmpty.encrypt kES 0 st₅.handshakeHash ()
  let st₆ := S.mixHash st₅ (S.encodeCTEmpty ctP₂)
  (⟨eRPub, ctSR, ctP₂⟩, st₆, kES)

/-- `Noise_XX` message 3 (`-> s, se`): initiator authenticates `msg₂`, sends `msg₃`, and outputs
its completed `NoiseXXSession` (`none` if either AEAD decryption fails). Note that `ctP₂` uses
`(k_es, nonce = 0)` and `ctSI` uses `(k_es, nonce = 1)` per Noise Rev 34 §§5.1–5.3. -/
@[expose] def init2 (sI eI : ZMod q) (st₁ : NoiseSymmetricState K D)
    (msg₂ : NoiseXXMsg2 G CTStatic CTEmpty) :
    Option (NoiseXXMsg3 CTStatic CTEmpty × NoiseXXSession G K D) :=
  let st₂ := S.mixHash st₁ (S.encodeGroup msg₂.ephemeral)
  let (st₃, kEE) := S.mixKey st₂ (eI • msg₂.ephemeral)
  match S.aeadStatic.decrypt kEE 0 st₃.handshakeHash msg₂.encStatic with
  | none => none
  | some sRPub =>
    let st₄ := S.mixHash st₃ (S.encodeCTStatic msg₂.encStatic)
    let (st₅, kES) := S.mixKey st₄ (eI • sRPub)
    match S.aeadEmpty.decrypt kES 0 st₅.handshakeHash msg₂.encPayload with
    | none => none
    | some () =>
      let st₆ := S.mixHash st₅ (S.encodeCTEmpty msg₂.encPayload)
      let ctSI := S.aeadStatic.encrypt kES 1 st₆.handshakeHash (sI • S.g)
      let st₇ := S.mixHash st₆ (S.encodeCTStatic ctSI)
      let (st₈, kSE) := S.mixKey st₇ (sI • msg₂.ephemeral)
      let ctP₃ := S.aeadEmpty.encrypt kSE 0 st₈.handshakeHash ()
      let st₉ := S.mixHash st₈ (S.encodeCTEmpty ctP₃)
      some (⟨ctSI, ctP₃⟩, ⟨sRPub, st₉.handshakeHash, S.split st₉⟩)

/-- `Noise_XX` responder finalization on `msg₃`: decrypts `S_i` at `(k_es, nonce = 1)`, mixes
`se = e_r • S_i`, verifies the final AEAD payload at `(k_se, nonce = 0)`, and splits transport
keys. -/
@[expose] def resp2 (eR : ZMod q) (kES : K) (st₆ : NoiseSymmetricState K D)
    (msg₃ : NoiseXXMsg3 CTStatic CTEmpty) : Option (NoiseXXSession G K D) :=
  match S.aeadStatic.decrypt kES 1 st₆.handshakeHash msg₃.encStatic with
  | none => none
  | some sIPub =>
    let st₇ := S.mixHash st₆ (S.encodeCTStatic msg₃.encStatic)
    let (st₈, kSE) := S.mixKey st₇ (eR • sIPub)
    match S.aeadEmpty.decrypt kSE 0 st₈.handshakeHash msg₃.encPayload with
    | none => none
    | some () =>
      let st₉ := S.mixHash st₈ (S.encodeCTEmpty msg₃.encPayload)
      some ⟨sIPub, st₉.handshakeHash, S.split st₉⟩

/-- Honest `Noise_XX` run outcome for fixed scalars `(sI, sR, eI, eR)`. -/
structure HonestOutcome (G K D CTStatic CTEmpty : Type) where
  /-- Initiator static public key `sI • g`. -/
  initStatic : G
  /-- Responder static public key `sR • g`. -/
  respStatic : G
  /-- Initiator session output (`none` on failure). -/
  initSession : Option (NoiseXXSession G K D)
  /-- Responder session output (`none` on failure). -/
  respSession : Option (NoiseXXSession G K D)
  /-- Executed 3-message transcript when `init2` succeeded. -/
  transcript : Option (NoiseXXTranscript G CTStatic CTEmpty)

/-- Deterministic honest 3-message `Noise_XX` execution for scalars `(sI, sR, eI, eR)`. -/
@[expose] def honestExec (sI sR eI eR : ZMod q) :
    HonestOutcome G K D CTStatic CTEmpty :=
  let (msg₁, st₁) := S.init1 eI
  let (msg₂, st₆, kES) := S.resp1 sR eR msg₁
  match S.init2 sI eI st₁ msg₂ with
  | none => ⟨sI • S.g, sR • S.g, none, none, none⟩
  | some (msg₃, sessI) =>
    ⟨sI • S.g, sR • S.g, some sessI, S.resp2 eR kES st₆ msg₃, some ⟨msg₁, msg₂, msg₃⟩⟩

/-- **Exact honest-run key and handshake-hash agreement (`noiseXX_honest_agreement`)**: under
AEAD correctness, every honest `Noise_XX` execution completes on both sides with matching peer
static public keys, identical final handshake hash `h`, and identical transport keys `(k₁, k₂)`. -/
theorem noiseXX_honest_agreement (hS : S.aeadStatic.Correct) (hE : S.aeadEmpty.Correct)
    (sI sR eI eR : ZMod q) :
    ∃ sessI sessR,
      (S.honestExec sI sR eI eR).initSession = some sessI ∧
      (S.honestExec sI sR eI eR).respSession = some sessR ∧
      sessI.peerStatic = sR • S.g ∧
      sessR.peerStatic = sI • S.g ∧
      sessI.handshakeHash = sessR.handshakeHash ∧
      sessI.transportKeys = sessR.transportKeys := by
  have hee : eI • (eR • S.g) = eR • (eI • S.g) := by rw [smul_smul, smul_smul, mul_comm]
  have hes : eI • (sR • S.g) = sR • (eI • S.g) := by rw [smul_smul, smul_smul, mul_comm]
  have hse : eR • (sI • S.g) = sI • (eR • S.g) := by rw [smul_smul, smul_smul, mul_comm]
  rcases h1 : S.hkdf2 S.initChainingKey (eR • (eI • S.g)) with ⟨ckEE, kEE⟩
  rcases h2 : S.hkdf2 ckEE (sR • (eI • S.g)) with ⟨ckES, kES⟩
  rcases h3 : S.hkdf2 ckES (sI • (eR • S.g)) with ⟨ckSE, kSE⟩
  dsimp only [NoiseAEAD.Correct] at hS hE
  simp [honestExec, init1, resp1, init2, resp2, mixKey, mixHash, split, initState,
    hee, hes, hse, h1, h2, h3, hS, hE]

end Core

/-! ### 2. Forward Secrecy (post-handshake compromise of both static keys) -/

/-- Forward-secrecy adversary view for `Noise_XX`: receives both compromised static private keys
`(sI, sR)`, the complete 3-message transcript, the final handshake hash `h`, and the challenge
transport key pair `(k₁, k₂)`. -/
structure NoiseXXFSView (G : Type) (q : ℕ) (K D CTStatic CTEmpty : Type) where
  /-- Compromised initiator static private key `s_i`. -/
  initStaticPriv : ZMod q
  /-- Compromised responder static private key `s_r`. -/
  respStaticPriv : ZMod q
  /-- Full 3-message handshake transcript. -/
  transcript : NoiseXXTranscript G CTStatic CTEmpty
  /-- Final handshake hash `h`. -/
  handshakeHash : D
  /-- Challenge transport key pair `(k₁, k₂)`. -/
  challengeKeys : K × K

/-- Forward-secrecy distinguisher against `Noise_XX`. -/
abbrev NoiseXXFSAdversary (G : Type) (q : ℕ) (K D CTStatic CTEmpty : Type) :=
  NoiseXXFSView G q K D CTStatic CTEmpty → ProbComp Bool

section ForwardSecrecy

variable {G K D CTStatic CTEmpty : Type} {q : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype G] [Fintype K] [Nonempty K]
  (S : NoiseXXScheme G q K D CTStatic CTEmpty)

/-- Pure transcript-and-key builder for `Noise_XX` parameterized by the ephemeral public keys
`(eIPub, eRPub)`, static private keys `(sI, sR)`, and explicit `(ck_ee, k_ee)` output of the `ee`
step. Uses nonce `0` for `ctSR`/`ctP₂`/`ctP₃` and nonce `1` for `ctSI` (under `k_es`). -/
@[expose] def buildFromEE (sI sR : ZMod q) (eIPub eRPub : G) (ckEE kEE : K) :
    NoiseXXTranscript G CTStatic CTEmpty × D × K × K :=
  let st₁ := S.mixHash S.initState (S.encodeGroup eIPub)
  let st₂ := S.mixHash st₁ (S.encodeGroup eRPub)
  let st₃ : NoiseSymmetricState K D := ⟨ckEE, st₂.handshakeHash⟩
  let ctSR := S.aeadStatic.encrypt kEE 0 st₃.handshakeHash (sR • S.g)
  let st₄ := S.mixHash st₃ (S.encodeCTStatic ctSR)
  let (st₅, kES) := S.mixKey st₄ (sR • eIPub)
  let ctP₂ := S.aeadEmpty.encrypt kES 0 st₅.handshakeHash ()
  let st₆ := S.mixHash st₅ (S.encodeCTEmpty ctP₂)
  let ctSI := S.aeadStatic.encrypt kES 1 st₆.handshakeHash (sI • S.g)
  let st₇ := S.mixHash st₆ (S.encodeCTStatic ctSI)
  let (st₈, kSE) := S.mixKey st₇ (sI • eRPub)
  let ctP₃ := S.aeadEmpty.encrypt kSE 0 st₈.handshakeHash ()
  let st₉ := S.mixHash st₈ (S.encodeCTEmpty ctP₃)
  (⟨⟨eIPub⟩, ⟨eRPub, ctSR, ctP₂⟩, ⟨ctSI, ctP₃⟩⟩, st₉.handshakeHash, S.split st₉)

omit [NeZero q] [Fintype G] [Fintype K] [Nonempty K] in
/-- **Execution-to-builder equivalence (`honestExec_eq_buildFromEE`)**: under AEAD correctness,
honest 3-message `Noise_XX` execution (`honestExec`) produces the exact transcript, final handshake
hash, and split transport keys constructed by `buildFromEE` in `noiseXXFSExperiment`. -/
theorem honestExec_eq_buildFromEE (hS : S.aeadStatic.Correct) (hE : S.aeadEmpty.Correct)
    (sI sR eI eR : ZMod q) :
    let (ckEE, kEE) := S.hkdf2 S.initChainingKey ((eI * eR) • S.g)
    let (tr, h, keys) := S.buildFromEE sI sR (eI • S.g) (eR • S.g) ckEE kEE
    S.honestExec sI sR eI eR =
      ⟨sI • S.g, sR • S.g, some ⟨sR • S.g, h, keys⟩, some ⟨sI • S.g, h, keys⟩, some tr⟩ := by
  have hee : eI • (eR • S.g) = (eI * eR) • S.g := by rw [smul_smul]
  have heeR : eR • (eI • S.g) = (eI * eR) • S.g := by rw [smul_smul, mul_comm]
  have hes : eI • (sR • S.g) = sR • (eI • S.g) := by rw [smul_smul, smul_smul, mul_comm]
  have hse : eR • (sI • S.g) = sI • (eR • S.g) := by rw [smul_smul, smul_smul, mul_comm]
  rcases h1 : S.hkdf2 S.initChainingKey ((eI * eR) • S.g) with ⟨ckEE, kEE⟩
  rcases h2 : S.hkdf2 ckEE (sR • (eI • S.g)) with ⟨ckES, kES⟩
  rcases h3 : S.hkdf2 ckES (sI • (eR • S.g)) with ⟨ckSE, kSE⟩
  dsimp only [NoiseAEAD.Correct] at hS hE
  simp [honestExec, buildFromEE, init1, resp1, init2, resp2, mixKey, mixHash, split, initState,
    hee, heeR, hes, hse, h1, h2, h3, hS, hE]

/-- Pure transcript-and-key builder parameterized by `(ck_es, k_es)` after the `es` step. -/
@[expose] def buildFromES (sI sR : ZMod q) (eIPub eRPub : G) (kEE ckES kES : K) :
    NoiseXXTranscript G CTStatic CTEmpty × D × K × K :=
  let st₁ := S.mixHash S.initState (S.encodeGroup eIPub)
  let st₂ := S.mixHash st₁ (S.encodeGroup eRPub)
  let ctSR := S.aeadStatic.encrypt kEE 0 st₂.handshakeHash (sR • S.g)
  let st₄ := S.mixHash st₂ (S.encodeCTStatic ctSR)
  let st₅ : NoiseSymmetricState K D := ⟨ckES, st₄.handshakeHash⟩
  let ctP₂ := S.aeadEmpty.encrypt kES 0 st₅.handshakeHash ()
  let st₆ := S.mixHash st₅ (S.encodeCTEmpty ctP₂)
  let ctSI := S.aeadStatic.encrypt kES 1 st₆.handshakeHash (sI • S.g)
  let st₇ := S.mixHash st₆ (S.encodeCTStatic ctSI)
  let (st₈, kSE) := S.mixKey st₇ (sI • eRPub)
  let ctP₃ := S.aeadEmpty.encrypt kSE 0 st₈.handshakeHash ()
  let st₉ := S.mixHash st₈ (S.encodeCTEmpty ctP₃)
  (⟨⟨eIPub⟩, ⟨eRPub, ctSR, ctP₂⟩, ⟨ctSI, ctP₃⟩⟩, st₉.handshakeHash, S.split st₉)

/-- Pure transcript-and-key builder parameterized by `(ck_se, k_se)` after the `se` step. -/
@[expose] def buildFromSE (sI sR : ZMod q) (eIPub eRPub : G) (kEE kES ckSE kSE : K) :
    NoiseXXTranscript G CTStatic CTEmpty × D × K × K :=
  let st₁ := S.mixHash S.initState (S.encodeGroup eIPub)
  let st₂ := S.mixHash st₁ (S.encodeGroup eRPub)
  let ctSR := S.aeadStatic.encrypt kEE 0 st₂.handshakeHash (sR • S.g)
  let st₄ := S.mixHash st₂ (S.encodeCTStatic ctSR)
  let ctP₂ := S.aeadEmpty.encrypt kES 0 st₄.handshakeHash ()
  let st₆ := S.mixHash st₄ (S.encodeCTEmpty ctP₂)
  let ctSI := S.aeadStatic.encrypt kES 1 st₆.handshakeHash (sI • S.g)
  let st₇ := S.mixHash st₆ (S.encodeCTStatic ctSI)
  let ctP₃ := S.aeadEmpty.encrypt kSE 0 st₇.handshakeHash ()
  let st₉ : NoiseSymmetricState K D := ⟨ckSE, S.mixHashOp st₇.handshakeHash (S.encodeCTEmpty ctP₃)⟩
  (⟨⟨eIPub⟩, ⟨eRPub, ctSR, ctP₂⟩, ⟨ctSI, ctP₃⟩⟩, st₉.handshakeHash, S.split st₉)

/-- Forward-secrecy experiment for `Noise_XX` (`ideal = false`: real split transport keys;
`ideal = true`: independent uniform transport keys). Both static keys `(sI, sR)` are handed to
`A` after handshake completion. -/
@[expose] noncomputable def noiseXXFSExperiment
    (A : NoiseXXFSAdversary G q K D CTStatic CTEmpty) (ideal : Bool) : Experiment := do
  let sI ← $ᵗ ZMod q
  let sR ← $ᵗ ZMod q
  let eI ← $ᵗ ZMod q
  let eR ← $ᵗ ZMod q
  let (ckEE, kEE) := S.hkdf2 S.initChainingKey ((eI * eR) • S.g)
  let (tr, h, keys) := S.buildFromEE sI sR (eI • S.g) (eR • S.g) ckEE kEE
  if ideal then
    let kRand ← $ᵗ (K × K)
    A ⟨sI, sR, tr, h, kRand⟩
  else
    A ⟨sI, sR, tr, h, keys⟩

/-- Forward-secrecy distinguishing advantage of `A` against `Noise_XX`. -/
@[expose] noncomputable def noiseXXFSAdvantage
    (A : NoiseXXFSAdversary G q K D CTStatic CTEmpty) : ℝ≥0 :=
  Experiment.advantage (S.noiseXXFSExperiment A false) (S.noiseXXFSExperiment A true)

/-- **DDH reduction (`noiseXXFSToDDH`)**: embeds `(X, Y, Z)` into `(E_i, E_r, ee)` while sampling
`(sI, sR)` openly so `es = sR • X` and `se = sI • Y` require neither `e_i` nor `e_r`. -/
@[expose] noncomputable def noiseXXFSToDDH
    (A : NoiseXXFSAdversary G q K D CTStatic CTEmpty) (X Y Z : G) : Experiment := do
  let sI ← $ᵗ ZMod q
  let sR ← $ᵗ ZMod q
  let (ckEE, kEE) := S.hkdf2 S.initChainingKey Z
  let (tr, h, keys) := S.buildFromEE sI sR X Y ckEE kEE
  A ⟨sI, sR, tr, h, keys⟩

/-- **KDF reduction on `ee` (`noiseXXFSToEeKDF`)**: receives candidate `(ck_ee, k_ee)`. -/
@[expose] noncomputable def noiseXXFSToEeKDF
    (A : NoiseXXFSAdversary G q K D CTStatic CTEmpty) (out : K × K) : Experiment := do
  let sI ← $ᵗ ZMod q
  let sR ← $ᵗ ZMod q
  let eI ← $ᵗ ZMod q
  let eR ← $ᵗ ZMod q
  let (tr, h, keys) := S.buildFromEE sI sR (eI • S.g) (eR • S.g) out.1 out.2
  A ⟨sI, sR, tr, h, keys⟩

/-- **PRF reduction on `es` (`noiseXXFSToEsPRF`)**: queries `hkdf2(ck_ee, ·)` at `s_r • E_i`. -/
@[expose] noncomputable def noiseXXFSToEsPRF
    (A : NoiseXXFSAdversary G q K D CTStatic CTEmpty) :
    ProbOracleComp (fun _ : G => K × K) Bool := do
  let sI ← ProbOracleComp.sample ($ᵗ ZMod q)
  let sR ← ProbOracleComp.sample ($ᵗ ZMod q)
  let eI ← ProbOracleComp.sample ($ᵗ ZMod q)
  let eR ← ProbOracleComp.sample ($ᵗ ZMod q)
  let kEE ← ProbOracleComp.sample ($ᵗ K)
  let (ckES, kES) ← ProbOracleComp.query (sR • (eI • S.g))
  let (tr, h, keys) := S.buildFromES sI sR (eI • S.g) (eR • S.g) kEE ckES kES
  ProbOracleComp.sample (A ⟨sI, sR, tr, h, keys⟩)

/-- **PRF reduction on `se` (`noiseXXFSToSePRF`)**: queries `hkdf2(ck_es, ·)` at `s_i • E_r`. -/
@[expose] noncomputable def noiseXXFSToSePRF
    (A : NoiseXXFSAdversary G q K D CTStatic CTEmpty) :
    ProbOracleComp (fun _ : G => K × K) Bool := do
  let sI ← ProbOracleComp.sample ($ᵗ ZMod q)
  let sR ← ProbOracleComp.sample ($ᵗ ZMod q)
  let eI ← ProbOracleComp.sample ($ᵗ ZMod q)
  let eR ← ProbOracleComp.sample ($ᵗ ZMod q)
  let kEE ← ProbOracleComp.sample ($ᵗ K)
  let kES ← ProbOracleComp.sample ($ᵗ K)
  let (ckSE, kSE) ← ProbOracleComp.query (sI • (eR • S.g))
  let (tr, h, keys) := S.buildFromSE sI sR (eI • S.g) (eR • S.g) kEE kES ckSE kSE
  ProbOracleComp.sample (A ⟨sI, sR, tr, h, keys⟩)

/-- **KDF reduction on `split` (`noiseXXFSToSplitKDF`)**: receives candidate transport keys
`(k₁, k₂)` and runs `A` on the rest of the ideal-`se` view. -/
@[expose] noncomputable def noiseXXFSToSplitKDF
    (A : NoiseXXFSAdversary G q K D CTStatic CTEmpty) (keys : K × K) : Experiment := do
  let sI ← $ᵗ ZMod q
  let sR ← $ᵗ ZMod q
  let eI ← $ᵗ ZMod q
  let eR ← $ᵗ ZMod q
  let kEE ← $ᵗ K
  let kES ← $ᵗ K
  let kSE ← $ᵗ K
  let (tr, h, _) := S.buildFromSE sI sR (eI • S.g) (eR • S.g) kEE kES S.initChainingKey kSE
  A ⟨sI, sR, tr, h, keys⟩

/-- **Ideal-branch DDH reduction** mirroring the reverse walk back to real `(tr, h)` with
independent uniform challenge keys. -/
@[expose] noncomputable def noiseXXFSIdealToDDH
    (A : NoiseXXFSAdversary G q K D CTStatic CTEmpty) (X Y Z : G) : Experiment := do
  let sI ← $ᵗ ZMod q
  let sR ← $ᵗ ZMod q
  let (ckEE, kEE) := S.hkdf2 S.initChainingKey Z
  let (tr, h, _) := S.buildFromEE sI sR X Y ckEE kEE
  let kRand ← $ᵗ (K × K)
  A ⟨sI, sR, tr, h, kRand⟩

/-- **Ideal-branch KDF reduction on `ee`** (used to restore real `ctSR`, `ctP₂`, `ctP₃` under
uniform challenge keys). -/
@[expose] noncomputable def noiseXXFSIdealToEeKDF
    (A : NoiseXXFSAdversary G q K D CTStatic CTEmpty) (out : K × K) : Experiment := do
  let sI ← $ᵗ ZMod q
  let sR ← $ᵗ ZMod q
  let eI ← $ᵗ ZMod q
  let eR ← $ᵗ ZMod q
  let (tr, h, _) := S.buildFromEE sI sR (eI • S.g) (eR • S.g) out.1 out.2
  let kRand ← $ᵗ (K × K)
  A ⟨sI, sR, tr, h, kRand⟩

/-- **Ideal-branch PRF reduction on `es`**. -/
@[expose] noncomputable def noiseXXFSIdealToEsPRF
    (A : NoiseXXFSAdversary G q K D CTStatic CTEmpty) :
    ProbOracleComp (fun _ : G => K × K) Bool := do
  let sI ← ProbOracleComp.sample ($ᵗ ZMod q)
  let sR ← ProbOracleComp.sample ($ᵗ ZMod q)
  let eI ← ProbOracleComp.sample ($ᵗ ZMod q)
  let eR ← ProbOracleComp.sample ($ᵗ ZMod q)
  let kEE ← ProbOracleComp.sample ($ᵗ K)
  let (ckES, kES) ← ProbOracleComp.query (sR • (eI • S.g))
  let (tr, h, _) := S.buildFromES sI sR (eI • S.g) (eR • S.g) kEE ckES kES
  let kRand ← ProbOracleComp.sample ($ᵗ (K × K))
  ProbOracleComp.sample (A ⟨sI, sR, tr, h, kRand⟩)

/-- **Ideal-branch PRF reduction on `se`**. -/
@[expose] noncomputable def noiseXXFSIdealToSePRF
    (A : NoiseXXFSAdversary G q K D CTStatic CTEmpty) :
    ProbOracleComp (fun _ : G => K × K) Bool := do
  let sI ← ProbOracleComp.sample ($ᵗ ZMod q)
  let sR ← ProbOracleComp.sample ($ᵗ ZMod q)
  let eI ← ProbOracleComp.sample ($ᵗ ZMod q)
  let eR ← ProbOracleComp.sample ($ᵗ ZMod q)
  let kEE ← ProbOracleComp.sample ($ᵗ K)
  let kES ← ProbOracleComp.sample ($ᵗ K)
  let (ckSE, kSE) ← ProbOracleComp.query (sI • (eR • S.g))
  let (tr, h, _) := S.buildFromSE sI sR (eI • S.g) (eR • S.g) kEE kES ckSE kSE
  let kRand ← ProbOracleComp.sample ($ᵗ (K × K))
  ProbOracleComp.sample (A ⟨sI, sR, tr, h, kRand⟩)

/-- Single-query ideal finite PRF evaluation returns a uniform draw from the codomain. -/
private theorem eval_prfIdeal_one {Dom Ran : Type} [Fintype Dom] [DecidableEq Dom]
    [Fintype Ran] [Nonempty Ran] (q₀ : Dom) (cont : Ran → ProbComp Bool) :
    ProbComp.eval (PRF.idealExperiment ((do
      let v ← ProbOracleComp.query q₀
      ProbOracleComp.sample (cont v)) : ProbOracleComp (fun _ : Dom => Ran) Bool)) =
    (PMF.uniformOfFintype Ran).bind fun v => ProbComp.eval (cont v) := by
  rw [PRF.eval_idealExperiment_eq_runWith_memoize]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_sample, memoize, List.lookup, pmf_norm,
    show (fun x : Bool => x) = id from rfl, PMF.map_id]

/-- Shared 4-hop chain (DDH → `ee` KDF → `es` PRF → `se` PRF) parameterized by a post-processor
on `(sI, sR, tr, h, keys)`. -/
private theorem noiseXX_fourHop_adv_le [DecidableEq G]
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (post : ZMod q → ZMod q → NoiseXXTranscript G CTStatic CTEmpty → D → K × K → ProbComp Bool) :
    let toDDH : G → G → G → Experiment := fun X Y Z => do
      let sI ← $ᵗ ZMod q
      let sR ← $ᵗ ZMod q
      let (ckEE, kEE) := S.hkdf2 S.initChainingKey Z
      let (tr, h, keys) := S.buildFromEE sI sR X Y ckEE kEE
      post sI sR tr h keys
    let toEeKDF : K × K → Experiment := fun out => do
      let sI ← $ᵗ ZMod q
      let sR ← $ᵗ ZMod q
      let eI ← $ᵗ ZMod q
      let eR ← $ᵗ ZMod q
      let (tr, h, keys) := S.buildFromEE sI sR (eI • S.g) (eR • S.g) out.1 out.2
      post sI sR tr h keys
    let toEsPRF : ProbOracleComp (fun _ : G => K × K) Bool := do
      let sI ← ProbOracleComp.sample ($ᵗ ZMod q)
      let sR ← ProbOracleComp.sample ($ᵗ ZMod q)
      let eI ← ProbOracleComp.sample ($ᵗ ZMod q)
      let eR ← ProbOracleComp.sample ($ᵗ ZMod q)
      let kEE ← ProbOracleComp.sample ($ᵗ K)
      let (ckES, kES) ← ProbOracleComp.query (sR • (eI • S.g))
      let (tr, h, keys) := S.buildFromES sI sR (eI • S.g) (eR • S.g) kEE ckES kES
      ProbOracleComp.sample (post sI sR tr h keys)
    let toSePRF : ProbOracleComp (fun _ : G => K × K) Bool := do
      let sI ← ProbOracleComp.sample ($ᵗ ZMod q)
      let sR ← ProbOracleComp.sample ($ᵗ ZMod q)
      let eI ← ProbOracleComp.sample ($ᵗ ZMod q)
      let eR ← ProbOracleComp.sample ($ᵗ ZMod q)
      let kEE ← ProbOracleComp.sample ($ᵗ K)
      let kES ← ProbOracleComp.sample ($ᵗ K)
      let (ckSE, kSE) ← ProbOracleComp.query (sI • (eR • S.g))
      let (tr, h, keys) := S.buildFromSE sI sR (eI • S.g) (eR • S.g) kEE kES ckSE kSE
      ProbOracleComp.sample (post sI sR tr h keys)
    Game.advantage (ProbComp.eval (ddhRealExperiment q S.g toDDH))
      (ProbComp.eval (do
        let sI ← $ᵗ ZMod q
        let sR ← $ᵗ ZMod q
        let eI ← $ᵗ ZMod q
        let eR ← $ᵗ ZMod q
        let kEE ← $ᵗ K
        let kES ← $ᵗ K
        let ckSE ← $ᵗ K
        let kSE ← $ᵗ K
        let (tr, h, keys) := S.buildFromSE sI sR (eI • S.g) (eR • S.g) kEE kES ckSE kSE
        post sI sR tr h keys)) ≤
      ddhAdvantage q S.g toDDH +
      KeyDerivation.advantage (PMF.uniformOfFintype G) (fun _ => ())
        (S.hkdf2 S.initChainingKey) (PMF.uniformOfFintype (K × K))
        (fun _ out => ProbComp.eval (toEeKDF out)) +
      PRF.advantage S.hkdf2 toEsPRF +
      PRF.advantage S.hkdf2 toSePRF := by
  intro toDDH toEeKDF toEsPRF toSePRF
  have h1 : ProbComp.eval (ddhRandomExperiment q S.g toDDH) =
      KeyDerivation.realOutput (PMF.uniformOfFintype G) (fun _ => ())
        (S.hkdf2 S.initChainingKey) (fun _ out => ProbComp.eval (toEeKDF out)) := by
    simp only [ddhRandomExperiment, toDDH, KeyDerivation.realOutput, toEeKDF,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [← uniformOfFintype_bind_smul hg]
    pmf_swap
  have h2 : KeyDerivation.idealOutput (PMF.uniformOfFintype G) (fun _ => ())
        (PMF.uniformOfFintype (K × K)) (fun _ out => ProbComp.eval (toEeKDF out)) =
      ProbComp.eval (PRF.realExperiment S.hkdf2 toEsPRF) := by
    simp only [KeyDerivation.idealOutput, PMF.bind_const, toEeKDF, PRF.realExperiment, toEsPRF,
      buildFromEE, buildFromES, mixKey, mixHash, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
      ProbComp.eval_pure, pmf_norm]
    rw [← PMF.uniformOfFintype_prod]
    simp only [PMF.bind_bind]
    pmf_swap
  have h3 : ProbComp.eval (PRF.idealExperiment toEsPRF) =
      ProbComp.eval (PRF.realExperiment S.hkdf2 toSePRF) := by
    have hL : ProbComp.eval (PRF.idealExperiment toEsPRF) =
        (PMF.uniformOfFintype (ZMod q)).bind fun sI =>
          (PMF.uniformOfFintype (ZMod q)).bind fun sR =>
            (PMF.uniformOfFintype (ZMod q)).bind fun eI =>
              (PMF.uniformOfFintype (ZMod q)).bind fun eR =>
                (PMF.uniformOfFintype K).bind fun kEE =>
                  (PMF.uniformOfFintype (K × K)).bind fun p =>
                    let (tr, h, keys) := S.buildFromES sI sR (eI • S.g) (eR • S.g) kEE p.1 p.2
                    ProbComp.eval (post sI sR tr h keys) := by
      simp only [PRF.idealExperiment, toEsPRF, ProbComp.eval_bind, ProbComp.eval_uniform,
        ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
        ProbComp.eval_pure, pmf_norm]
      pmf_swap with sI sR eI eR kEE
      simpa only [PRF.idealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
        ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_sample,
        ProbComp.eval_pure, pmf_norm] using
        eval_prfIdeal_one (sR • (eI • S.g)) fun p : K × K =>
          let (tr, h, keys) := S.buildFromES sI sR (eI • S.g) (eR • S.g) kEE p.1 p.2
          post sI sR tr h keys
    rw [hL]
    simp only [PRF.realExperiment, toSePRF, buildFromES, buildFromSE, mixKey, mixHash,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbOracleComp.run_query, ProbComp.eval_pure, pmf_norm]
    conv_lhs =>
      arg 2
      ext sI
      arg 2
      ext sR
      arg 2
      ext eI
      arg 2
      ext eR
      arg 2
      ext kEE
      rw [← PMF.uniformOfFintype_prod]
      simp only [pmf_norm, Function.comp_def]
    symm
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun sI => ?_)
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun sR => ?_)
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun eI => ?_)
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun eR => ?_)
    rw [PMF.bind_comm]
  have h4 : ProbComp.eval (PRF.idealExperiment toSePRF) =
      ProbComp.eval (do
        let sI ← $ᵗ ZMod q
        let sR ← $ᵗ ZMod q
        let eI ← $ᵗ ZMod q
        let eR ← $ᵗ ZMod q
        let kEE ← $ᵗ K
        let kES ← $ᵗ K
        let ckSE ← $ᵗ K
        let kSE ← $ᵗ K
        let (tr, h, keys) := S.buildFromSE sI sR (eI • S.g) (eR • S.g) kEE kES ckSE kSE
        post sI sR tr h keys) := by
    simp only [PRF.idealExperiment, toSePRF, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
      ProbComp.eval_pure, pmf_norm]
    pmf_swap with sI sR eI eR kEE kES
    have hone := eval_prfIdeal_one (sI • (eR • S.g)) fun p : K × K =>
      let (tr, h, keys) := S.buildFromSE sI sR (eI • S.g) (eR • S.g) kEE kES p.1 p.2
      post sI sR tr h keys
    simp only [PRF.idealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_sample,
      ProbComp.eval_pure, pmf_norm] at hone
    rw [hone, ← PMF.uniformOfFintype_prod]
    simp only [pmf_norm, Function.comp_def]
  rw [← h4]
  have h12 : Game.advantage (ProbComp.eval (ddhRandomExperiment q S.g toDDH))
      (ProbComp.eval (PRF.realExperiment S.hkdf2 toEsPRF)) ≤
      KeyDerivation.advantage (PMF.uniformOfFintype G) (fun _ => ())
        (S.hkdf2 S.initChainingKey) (PMF.uniformOfFintype (K × K))
        (fun _ out => ProbComp.eval (toEeKDF out)) := by
    rw [h1, ← h2]
    exact le_rfl
  have h23 : Game.advantage (ProbComp.eval (PRF.realExperiment S.hkdf2 toEsPRF))
      (ProbComp.eval (PRF.realExperiment S.hkdf2 toSePRF)) ≤
      PRF.advantage S.hkdf2 toEsPRF := by
    rw [← h3]
  game_trans [ProbComp.eval (ddhRandomExperiment q S.g toDDH),
    ProbComp.eval (PRF.realExperiment S.hkdf2 toEsPRF),
    ProbComp.eval (PRF.realExperiment S.hkdf2 toSePRF)] using [le_rfl, h12, h23, le_rfl]
  exact le_rfl

/-- **Headline Theorem 3a (`noiseXX_forwardSecrecy_adv_le`) — Passive Forward Secrecy of
`Noise_XX`**: against a passive eavesdropper who compromises *both* static private keys `(s_i, s_r)`
after an honest handshake completes, the distinguishing advantage on the split transport keys
`(k₁, k₂)` is bounded in `ℝ≥0` by DDH on `(e_i, e_r)`, `ee` and `split` KDF advantage, and
`es`/`se` PRF advantage. -/
theorem noiseXX_forwardSecrecy_adv_le [DecidableEq G]
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (A : NoiseXXFSAdversary G q K D CTStatic CTEmpty) :
    S.noiseXXFSAdvantage A ≤
      (ddhAdvantage q S.g (S.noiseXXFSToDDH A) +
       KeyDerivation.advantage (PMF.uniformOfFintype G) (fun _ => ())
         (S.hkdf2 S.initChainingKey) (PMF.uniformOfFintype (K × K))
         (fun _ out => ProbComp.eval (S.noiseXXFSToEeKDF A out)) +
       PRF.advantage S.hkdf2 (S.noiseXXFSToEsPRF A) +
       PRF.advantage S.hkdf2 (S.noiseXXFSToSePRF A)) +
      KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
        S.splitOp (PMF.uniformOfFintype (K × K))
        (fun _ keys => ProbComp.eval (S.noiseXXFSToSplitKDF A keys)) +
      (ddhAdvantage q S.g (S.noiseXXFSIdealToDDH A) +
       KeyDerivation.advantage (PMF.uniformOfFintype G) (fun _ => ())
         (S.hkdf2 S.initChainingKey) (PMF.uniformOfFintype (K × K))
         (fun _ out => ProbComp.eval (S.noiseXXFSIdealToEeKDF A out)) +
       PRF.advantage S.hkdf2 (S.noiseXXFSIdealToEsPRF A) +
       PRF.advantage S.hkdf2 (S.noiseXXFSIdealToSePRF A)) := by
  have hReal : ProbComp.eval (S.noiseXXFSExperiment A false) =
      ProbComp.eval (ddhRealExperiment q S.g (S.noiseXXFSToDDH A)) := by
    simp only [noiseXXFSExperiment, ddhRealExperiment, noiseXXFSToDDH, Bool.false_eq_true,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform]
    pmf_swap
  have hIdeal : ProbComp.eval (S.noiseXXFSExperiment A true) =
      ProbComp.eval (ddhRealExperiment q S.g (S.noiseXXFSIdealToDDH A)) := by
    simp only [noiseXXFSExperiment, ddhRealExperiment, noiseXXFSIdealToDDH, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    pmf_swap
  have hFwd := S.noiseXX_fourHop_adv_le hg fun sI sR tr h keys => A ⟨sI, sR, tr, h, keys⟩
  have hRev := S.noiseXX_fourHop_adv_le hg fun sI sR tr h _ => do
    let kRand ← $ᵗ (K × K)
    A ⟨sI, sR, tr, h, kRand⟩
  have hSplitReal : ProbComp.eval (do
        let sI ← $ᵗ ZMod q
        let sR ← $ᵗ ZMod q
        let eI ← $ᵗ ZMod q
        let eR ← $ᵗ ZMod q
        let kEE ← $ᵗ K
        let kES ← $ᵗ K
        let ckSE ← $ᵗ K
        let kSE ← $ᵗ K
        let (tr, h, keys) := S.buildFromSE sI sR (eI • S.g) (eR • S.g) kEE kES ckSE kSE
        A ⟨sI, sR, tr, h, keys⟩) =
      KeyDerivation.realOutput (PMF.uniformOfFintype K) (fun _ => ()) S.splitOp
        (fun _ keys => ProbComp.eval (S.noiseXXFSToSplitKDF A keys)) := by
    simp only [KeyDerivation.realOutput, noiseXXFSToSplitKDF, buildFromSE, split,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    symm
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun sI => ?_)
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun sR => ?_)
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun eI => ?_)
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun eR => ?_)
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun kEE => ?_)
    rw [PMF.bind_comm]
  have hSplitIdeal : KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ())
        (PMF.uniformOfFintype (K × K))
        (fun _ keys => ProbComp.eval (S.noiseXXFSToSplitKDF A keys)) =
      ProbComp.eval (do
        let sI ← $ᵗ ZMod q
        let sR ← $ᵗ ZMod q
        let eI ← $ᵗ ZMod q
        let eR ← $ᵗ ZMod q
        let kEE ← $ᵗ K
        let kES ← $ᵗ K
        let ckSE ← $ᵗ K
        let kSE ← $ᵗ K
        let (tr, h, _) := S.buildFromSE sI sR (eI • S.g) (eR • S.g) kEE kES ckSE kSE
        let kRand ← $ᵗ (K × K)
        A ⟨sI, sR, tr, h, kRand⟩) := by
    simp only [KeyDerivation.idealOutput, PMF.bind_const, noiseXXFSToSplitKDF, buildFromSE,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    pmf_swap with sI sR eI eR kEE kES
    rw [PMF.bind_comm]
  have hFwd' : Game.advantage (ProbComp.eval (ddhRealExperiment q S.g (S.noiseXXFSToDDH A)))
      (KeyDerivation.realOutput (PMF.uniformOfFintype K) (fun _ => ()) S.splitOp
        (fun _ keys => ProbComp.eval (S.noiseXXFSToSplitKDF A keys))) ≤
      ddhAdvantage q S.g (S.noiseXXFSToDDH A) +
      KeyDerivation.advantage (PMF.uniformOfFintype G) (fun _ => ())
        (S.hkdf2 S.initChainingKey) (PMF.uniformOfFintype (K × K))
        (fun _ out => ProbComp.eval (S.noiseXXFSToEeKDF A out)) +
      PRF.advantage S.hkdf2 (S.noiseXXFSToEsPRF A) +
      PRF.advantage S.hkdf2 (S.noiseXXFSToSePRF A) :=
    hSplitReal ▸ hFwd
  have hRev' : Game.advantage
      (KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ())
        (PMF.uniformOfFintype (K × K))
        (fun _ keys => ProbComp.eval (S.noiseXXFSToSplitKDF A keys)))
      (ProbComp.eval (ddhRealExperiment q S.g (S.noiseXXFSIdealToDDH A))) ≤
      ddhAdvantage q S.g (S.noiseXXFSIdealToDDH A) +
      KeyDerivation.advantage (PMF.uniformOfFintype G) (fun _ => ())
        (S.hkdf2 S.initChainingKey) (PMF.uniformOfFintype (K × K))
        (fun _ out => ProbComp.eval (S.noiseXXFSIdealToEeKDF A out)) +
      PRF.advantage S.hkdf2 (S.noiseXXFSIdealToEsPRF A) +
      PRF.advantage S.hkdf2 (S.noiseXXFSIdealToSePRF A) := by
    rw [Game.advantage_comm, hSplitIdeal]
    exact hRev
  rw [noiseXXFSAdvantage, Experiment.advantage, hReal, hIdeal]
  game_trans
    [KeyDerivation.realOutput (PMF.uniformOfFintype K) (fun _ => ()) S.splitOp
       (fun _ keys => ProbComp.eval (S.noiseXXFSToSplitKDF A keys)),
     KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ())
       (PMF.uniformOfFintype (K × K))
       (fun _ keys => ProbComp.eval (S.noiseXXFSToSplitKDF A keys))]
    using [hFwd', le_rfl, hRev']
  exact le_rfl

end ForwardSecrecy

/-! ### 3. Key-Compromise Impersonation (KCI) resistance via `se` -/

/-- Active KCI adversary against `Noise_XX`: receives the honest initiator's static public key `S_i`
and the **compromised responder static private key `s_r`** before the handshake begins, chooses an
ephemeral scalar `e_a : ZMod q` (sending `E_a = e_a • g`), observes `msg₂`, and attempts to forge
`msg₃` so the honest responder accepts peer static key `S_i`. -/
structure NoiseXXKCIAdversary (G : Type) (q : ℕ) (CTStatic CTEmpty St₁ : Type) where
  /-- Given `(S_i, s_r)`, choose ephemeral scalar `e_a` and state `st₁`. -/
  phase1 : G → ZMod q → ProbComp (ZMod q × St₁)
  /-- Given `st₁` and responder flight `msg₂`, output forged `msg₃`. -/
  phase2 : St₁ → NoiseXXMsg2 G CTStatic CTEmpty → ProbComp (NoiseXXMsg3 CTStatic CTEmpty)

section KCI

variable {G K D CTStatic CTEmpty St₁ : Type} {q : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype G] [DecidableEq G] [Fintype K] [Nonempty K] [DecidableEq K]
  (S : NoiseXXScheme G q K D CTStatic CTEmpty)

/-- Responder `msg₂` computation from `(sR, E_r, e_a)` without needing `e_r`, using
`ee = e_a • E_r`. -/
@[expose] def resp1FromScalar (sR eA : ZMod q) (eRPub : G) :
    NoiseXXMsg2 G CTStatic CTEmpty × NoiseSymmetricState K D × K :=
  let eAPub := eA • S.g
  let st₁ := S.mixHash S.initState (S.encodeGroup eAPub)
  let st₂ := S.mixHash st₁ (S.encodeGroup eRPub)
  let (st₃, kEE) := S.mixKey st₂ (eA • eRPub)
  let ctSR := S.aeadStatic.encrypt kEE 0 st₃.handshakeHash (sR • S.g)
  let st₄ := S.mixHash st₃ (S.encodeCTStatic ctSR)
  let (st₅, kES) := S.mixKey st₄ (sR • eAPub)
  let ctP₂ := S.aeadEmpty.encrypt kES 0 st₅.handshakeHash ()
  let st₆ := S.mixHash st₅ (S.encodeCTEmpty ctP₂)
  (⟨eRPub, ctSR, ctP₂⟩, st₆, kES)

/-- Known-ephemeral KCI impersonation experiment: responder static key `s_r` is leaked to `A`
upfront; `A` wins iff `resp2` accepts `msg₃` with authenticated peer static key equal to
`S_i = s_i • g`. -/
@[expose] noncomputable def noiseXXKCIExperiment
    (A : NoiseXXKCIAdversary G q CTStatic CTEmpty St₁) : Experiment := do
  let sI ← $ᵗ ZMod q
  let sR ← $ᵗ ZMod q
  let eR ← $ᵗ ZMod q
  let (eA, st₁) ← A.phase1 (sI • S.g) sR
  let (msg₂, st₆, kES) := S.resp1 sR eR ⟨eA • S.g⟩
  let msg₃ ← A.phase2 st₁ msg₂
  match S.resp2 eR kES st₆ msg₃ with
  | none => return false
  | some sess => return decide (sess.peerStatic = sI • S.g)

/-- **DDH reduction for KCI (`noiseXXKCIToDDH`)**: embeds `(S_i, E_r, Z)` into `(S_i, E_r, se)`
while computing `ee = e_a • E_r` without knowing `e_r`. -/
@[expose] noncomputable def noiseXXKCIToDDH
    (A : NoiseXXKCIAdversary G q CTStatic CTEmpty St₁) (X Y Z : G) : Experiment := do
  let sR ← $ᵗ ZMod q
  let (eA, st₁) ← A.phase1 X sR
  let (msg₂, st₆, kES) := S.resp1FromScalar sR eA Y
  let msg₃ ← A.phase2 st₁ msg₂
  match S.aeadStatic.decrypt kES 1 st₆.handshakeHash msg₃.encStatic with
  | none => return false
  | some sIPub =>
    if sIPub ≠ X then
      return false
    else
      let st₇ := S.mixHash st₆ (S.encodeCTStatic msg₃.encStatic)
      let (_, kSE) := S.mixKey st₇ Z
      return (S.aeadEmpty.decrypt kSE 0 st₇.handshakeHash msg₃.encPayload).isSome

/-- **Dual-PRF reduction on `se` (`noiseXXKCIToDualPRF`)**: treats `hkdf2` as a PRF keyed by its
second argument `IKM = z ∈ G` queried at salt `ck_es ∈ K`. -/
@[expose] noncomputable def noiseXXKCIToDualPRF
    (A : NoiseXXKCIAdversary G q CTStatic CTEmpty St₁) :
    ProbOracleComp (fun _ : K => K × K) Bool := do
  let sI ← ProbOracleComp.sample ($ᵗ ZMod q)
  let sR ← ProbOracleComp.sample ($ᵗ ZMod q)
  let eR ← ProbOracleComp.sample ($ᵗ ZMod q)
  let (eA, st₁) ← ProbOracleComp.sample (A.phase1 (sI • S.g) sR)
  let (msg₂, st₆, kES) := S.resp1FromScalar sR eA (eR • S.g)
  let msg₃ ← ProbOracleComp.sample (A.phase2 st₁ msg₂)
  match S.aeadStatic.decrypt kES 1 st₆.handshakeHash msg₃.encStatic with
  | none => return false
  | some sIPub =>
    if sIPub ≠ sI • S.g then
      return false
    else
      let st₇ := S.mixHash st₆ (S.encodeCTStatic msg₃.encStatic)
      let (_, kSE) ← ProbOracleComp.query st₇.chainingKey
      return (S.aeadEmpty.decrypt kSE 0 st₇.handshakeHash msg₃.encPayload).isSome

/-- **0-query AEAD ciphertext forger for KCI (`noiseXXKCIToAEADForge`)**: runs `A` against the
honest responder prefix and unconditionally outputs `(h₇, msg₃.encPayload)` as a candidate forgery
for `aeadEmpty` at nonce `0` under fresh key `k_se`. -/
@[expose] noncomputable def noiseXXKCIToAEADForge
    (A : NoiseXXKCIAdversary G q CTStatic CTEmpty St₁) : ProbComp (D × CTEmpty) := do
  let sI ← $ᵗ ZMod q
  let sR ← $ᵗ ZMod q
  let eR ← $ᵗ ZMod q
  let (eA, st₁) ← A.phase1 (sI • S.g) sR
  let (msg₂, st₆, _) := S.resp1FromScalar sR eA (eR • S.g)
  let msg₃ ← A.phase2 st₁ msg₂
  let st₇ := S.mixHash st₆ (S.encodeCTStatic msg₃.encStatic)
  return (st₇.handshakeHash, msg₃.encPayload)

/-- **Headline Theorem 3b (`noiseXX_kci_impersonation_adv_le`) — Known-Ephemeral KCI-Resistance
of `Noise_XX`**: even when the responder's own static private key `s_r` is leaked upfront to an
active known-ephemeral attacker `A` (choosing an explicit ephemeral scalar `e_a : ZMod q`), `A`'s
probability of impersonating the honest initiator `S_i` is bounded in `ℝ≥0` by DDH on `(s_i, e_r)`,
dual-PRF security of `hkdf2` keyed by the `se` DH input, and 0-query AEAD ciphertext integrity of
`aeadEmpty` at nonce `0`. -/
theorem noiseXX_kci_impersonation_adv_le
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (A : NoiseXXKCIAdversary G q CTStatic CTEmpty St₁) :
    Experiment.succProbability (S.noiseXXKCIExperiment A) ≤
      ddhAdvantage q S.g (S.noiseXXKCIToDDH A) +
      PRF.advantage (fun z ck => S.hkdf2 ck z) (S.noiseXXKCIToDualPRF A) +
      Experiment.succProbability
        (noiseAEADZeroForgeExperiment S.aeadEmpty 0 (S.noiseXXKCIToAEADForge A)) := by
  have hReal : ProbComp.eval (S.noiseXXKCIExperiment A) =
      ProbComp.eval (ddhRealExperiment q S.g (S.noiseXXKCIToDDH A)) := by
    simp only [noiseXXKCIExperiment, ddhRealExperiment, noiseXXKCIToDDH, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    refine congrArg (PMF.bind _) (funext fun sI => ?_)
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun eR =>
      congrArg (PMF.bind _) (funext fun sR =>
        congrArg (PMF.bind _) (funext fun p₁ => ?_)))
    have hee : eR • (p₁.1 • S.g) = p₁.1 • (eR • S.g) := by rw [smul_smul, smul_smul, mul_comm]
    have hresp : S.resp1 sR eR ⟨p₁.1 • S.g⟩ = S.resp1FromScalar sR p₁.1 (eR • S.g) := by
      simp only [resp1, resp1FromScalar, hee]
    rw [hresp]
    refine congrArg (PMF.bind _) (funext fun msg₃ => ?_)
    simp only [resp2]
    cases hdec : S.aeadStatic.decrypt _ 1 _ msg₃.encStatic with
    | none => rfl
    | some sIPub =>
      by_cases heq : sIPub = sI • S.g
      · subst heq
        have hse : eR • (sI • S.g) = (sI * eR) • S.g := by rw [smul_smul, mul_comm]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, mixKey, hse]
        cases S.aeadEmpty.decrypt _ 0 _ msg₃.encPayload <;> simp [ProbComp.eval_pure]
      · simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte]
        cases S.aeadEmpty.decrypt _ 0 _ msg₃.encPayload <;> simp [heq, ProbComp.eval_pure]
  have hRandEq : ProbComp.eval (ddhRandomExperiment q S.g (S.noiseXXKCIToDDH A)) =
      ProbComp.eval (PRF.realExperiment (fun z ck => S.hkdf2 ck z) (S.noiseXXKCIToDualPRF A)) := by
    have hZ : ∀ sI eR : ZMod q,
        (PMF.uniformOfFintype (ZMod q)).bind (fun c =>
          ProbComp.eval (S.noiseXXKCIToDDH A (sI • S.g) (eR • S.g) (c • S.g))) =
        (PMF.uniformOfFintype G).bind (fun z =>
          ProbComp.eval (S.noiseXXKCIToDDH A (sI • S.g) (eR • S.g) z)) :=
      fun sI eR =>
        uniformOfFintype_bind_smul hg (fun z =>
          ProbComp.eval (S.noiseXXKCIToDDH A (sI • S.g) (eR • S.g) z))
    simp only [ddhRandomExperiment, ProbComp.eval_bind, ProbComp.eval_uniform, hZ]
    simp only [noiseXXKCIToDDH, PRF.realExperiment, noiseXXKCIToDualPRF, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_sample, pmf_norm]
    conv_lhs =>
      arg 2
      ext sI
      rw [PMF.bind_comm]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun z =>
      congrArg (PMF.bind _) (funext fun sI => ?_))
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun sR =>
      congrArg (PMF.bind _) (funext fun eR =>
        congrArg (PMF.bind _) (funext fun p₁ =>
          congrArg (PMF.bind _) (funext fun msg₃ => ?_))))
    cases S.aeadStatic.decrypt _ 1 _ msg₃.encStatic with
    | none => simp [ProbOracleComp.run_pure, pmf_norm]
    | some sIPub =>
      by_cases heq : sIPub = sI • S.g
      · simp only [ne_eq, heq, not_true_eq_false, ↓reduceIte, mixKey, ProbOracleComp.run_bind,
          ProbOracleComp.run_query, ProbOracleComp.run_pure, pmf_norm]
      · simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, pmf_norm]
  have hIdealLe :
      Game.succProbability (ProbComp.eval (PRF.idealExperiment (S.noiseXXKCIToDualPRF A))) ≤
      Experiment.succProbability
        (noiseAEADZeroForgeExperiment S.aeadEmpty 0 (S.noiseXXKCIToAEADForge A)) := by
    rw [Experiment.succProbability, PRF.eval_idealExperiment_eq_runWith_memoize]
    simp only [noiseXXKCIToDualPRF, noiseAEADZeroForgeExperiment, noiseXXKCIToAEADForge,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
    have hRhsSwap :
        (PMF.uniformOfFintype K).bind (fun kSE =>
          (PMF.uniformOfFintype (ZMod q)).bind fun sI =>
            (PMF.uniformOfFintype (ZMod q)).bind fun sR =>
              (PMF.uniformOfFintype (ZMod q)).bind fun eR =>
                (A.phase1 (sI • S.g) sR).eval.bind fun p₁ =>
                  let (msg₂, st₆, _) := S.resp1FromScalar sR p₁.1 (eR • S.g)
                  (A.phase2 p₁.2 msg₂).eval.bind fun msg₃ =>
                    PMF.pure (S.aeadEmpty.decrypt kSE 0
                      (S.mixHash st₆ (S.encodeCTStatic msg₃.encStatic)).handshakeHash
                      msg₃.encPayload).isSome) =
        (PMF.uniformOfFintype (ZMod q)).bind (fun sI =>
          (PMF.uniformOfFintype (ZMod q)).bind fun sR =>
            (PMF.uniformOfFintype (ZMod q)).bind fun eR =>
              (A.phase1 (sI • S.g) sR).eval.bind fun p₁ =>
                let (msg₂, st₆, _) := S.resp1FromScalar sR p₁.1 (eR • S.g)
                (A.phase2 p₁.2 msg₂).eval.bind fun msg₃ =>
                  (PMF.uniformOfFintype K).bind fun kSE =>
                    PMF.pure (S.aeadEmpty.decrypt kSE 0
                      (S.mixHash st₆ (S.encodeCTStatic msg₃.encStatic)).handshakeHash
                      msg₃.encPayload).isSome) := by
      pmf_swap
    rw [hRhsSwap]
    refine Game.succProbability_bind_mono_on_support _ fun sI _ =>
      Game.succProbability_bind_mono_on_support _ fun sR _ =>
      Game.succProbability_bind_mono_on_support _ fun eR _ =>
      Game.succProbability_bind_mono_on_support _ fun p₁ _ => ?_
    rcases S.resp1FromScalar sR p₁.1 (eR • S.g) with ⟨msg₂, st₆, kES⟩
    refine Game.succProbability_bind_mono_on_support _ fun msg₃ _ => ?_
    cases S.aeadStatic.decrypt kES 1 st₆.handshakeHash msg₃.encStatic with
    | none =>
      simp [ProbOracleComp.runWith_pure, Game.succProbability, PMF.pure_apply, pmf_norm]
    | some sIPub =>
      by_cases heq : sIPub = sI • S.g
      · simp only [ne_eq, heq, not_true_eq_false, ↓reduceIte, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, memoize, List.lookup,
          pmf_norm]
        rw [← PMF.uniformOfFintype_prod]
        simp only [pmf_norm, Function.comp_def, PMF.bind_const]
        exact le_rfl
      · simp [ne_eq, heq, ProbOracleComp.runWith_pure, Game.succProbability, PMF.pure_apply,
          pmf_norm]
  rw [Experiment.succProbability, hReal]
  have hDual : Game.advantage (ProbComp.eval (ddhRandomExperiment q S.g (S.noiseXXKCIToDDH A)))
      (ProbComp.eval (PRF.idealExperiment (S.noiseXXKCIToDualPRF A))) ≤
      PRF.advantage (fun z ck => S.hkdf2 ck z) (S.noiseXXKCIToDualPRF A) := by
    rw [hRandEq]
  have hAdv : Game.advantage (ProbComp.eval (ddhRealExperiment q S.g (S.noiseXXKCIToDDH A)))
      (ProbComp.eval (PRF.idealExperiment (S.noiseXXKCIToDualPRF A))) ≤
      ddhAdvantage q S.g (S.noiseXXKCIToDDH A) +
      PRF.advantage (fun z ck => S.hkdf2 ck z) (S.noiseXXKCIToDualPRF A) := by
    game_trans [ProbComp.eval (ddhRandomExperiment q S.g (S.noiseXXKCIToDDH A))]
      using [le_rfl, hDual]
    exact le_rfl
  exact ((Game.succProbability_le_add_of_advantage_le hAdv).trans
    (add_le_add hIdealLe le_rfl)).trans_eq (by ac_rfl)

end KCI

end NoiseXXScheme

/-! ### 4. Concrete finite non-vacuity witness (`G = ZMod 7`) -/

private def noiseZMod7Scheme :
    NoiseXXScheme (ZMod 7) 7 (ZMod 7) (ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) where
  g := 1
  initChainingKey := 0
  initHash := 0
  mixHashOp h bs := h + (bs.length : ZMod 7)
  hkdf2 ck dh := (ck + dh + 1, ck + dh + 2)
  splitOp ck := (ck + 3, ck + 4)
  aeadStatic :=
    { encrypt := fun k n ad pt => (pt + k + (n : ZMod 7), k + (n : ZMod 7) + ad + pt)
      decrypt := fun k n ad ct =>
        let pt := ct.1 - k - (n : ZMod 7)
        if ct.2 = k + (n : ZMod 7) + ad + pt then some pt else none }
  aeadEmpty :=
    { encrypt := fun k n ad _ => (k + (n : ZMod 7) + ad, k + (n : ZMod 7) + ad + 1)
      decrypt := fun k n ad ct =>
        if ct = (k + (n : ZMod 7) + ad, k + (n : ZMod 7) + ad + 1) then some () else none }
  encodeGroup x := [⟨x.val, lt_trans x.val_lt (by decide)⟩]
  encodeCTStatic p :=
    [⟨p.1.val, lt_trans p.1.val_lt (by decide)⟩, ⟨p.2.val, lt_trans p.2.val_lt (by decide)⟩]
  encodeCTEmpty p :=
    [⟨p.1.val, lt_trans p.1.val_lt (by decide)⟩, ⟨p.2.val, lt_trans p.2.val_lt (by decide)⟩]

/-- Concrete non-vacuity witness on prime-order `G = ZMod 7` (`g = 1`): verifies nonce-indexed AEAD
correctness, `noiseXX_honest_agreement`, `honestExec_eq_buildFromEE`,
`noiseXX_forwardSecrecy_adv_le`, and `noiseXX_kci_impersonation_adv_le`. -/
private example :
    let S := noiseZMod7Scheme
    let A : NoiseXXScheme.NoiseXXFSAdversary (ZMod 7) 7 (ZMod 7) (ZMod 7)
        (ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) := fun _ => pure false
    let K : NoiseXXScheme.NoiseXXKCIAdversary (ZMod 7) 7 (ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7)
        Unit := ⟨fun _ _ => pure (0, ()), fun _ _ => pure ⟨(0, 0), (0, 0)⟩⟩
    S.aeadStatic.Correct ∧ S.aeadEmpty.Correct ∧
      (∀ sI sR eI eR, ∃ sessI sessR,
        (S.honestExec sI sR eI eR).initSession = some sessI ∧
        (S.honestExec sI sR eI eR).respSession = some sessR ∧
        sessI.handshakeHash = sessR.handshakeHash ∧
        sessI.transportKeys = sessR.transportKeys) ∧
      (∃ bound : ℝ≥0, S.noiseXXFSAdvantage A ≤ bound) ∧
      (∃ bound : ℝ≥0, Experiment.succProbability (S.noiseXXKCIExperiment K) ≤ bound) := by
  intro S A K
  have hS : S.aeadStatic.Correct := fun k n ad pt => by
    simp only [S, noiseZMod7Scheme]
    have hpt : pt + k + (n : ZMod 7) - k - (n : ZMod 7) = pt := by ring
    simp [hpt]
  have hE : S.aeadEmpty.Correct := fun k n ad pt => by
    cases pt
    simp [S, noiseZMod7Scheme]
  have hbi : Function.Bijective fun c : ZMod 7 => c • S.g :=
    ⟨fun _ _ h => by simpa [S, noiseZMod7Scheme] using h,
     fun y => ⟨y, by simp [S, noiseZMod7Scheme]⟩⟩
  refine ⟨hS, hE, fun sI sR eI eR => ?_, ⟨_, S.noiseXX_forwardSecrecy_adv_le hbi A⟩,
    ⟨_, S.noiseXX_kci_impersonation_adv_le hbi K⟩⟩
  obtain ⟨sessI, sessR, h1, h2, _, _, h5, h6⟩ := S.noiseXX_honest_agreement hS hE sI sR eI eR
  exact ⟨sessI, sessR, h1, h2, h5, h6⟩

end Cslib.Crypto.Protocols.Handshake
