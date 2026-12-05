/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Computational.ElGamal
public import CslibFrontier.Crypto.Protocols.BellareMicaliOT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Tactic.PPT

/-!
# Word-Level CRS Bellare–Micali 1-out-of-2 Oblivious Transfer

This module formalizes the two-message common-reference-string (CRS) Bellare–Micali 1-out-of-2
oblivious transfer protocol at the bit-string word level over any `DecodablePrimeOrderGroupFamily`
`F`, reusing the algebraic receiver-key construction `Cslib.Crypto.Protocols.MPC.ddhOTReceiverMsg`
(studied in `CslibFrontier/Crypto/Protocols/BellareMicaliOT.lean`) and the word-level ElGamal
operations (`encodeElGamalPublicKey`, `encodeElGamalEncrypt`, `decodeElGamal`) from
`CslibFrontier/Crypto/Computational/ElGamal.lean`:

1. **CRS generation (`bmOTSetup`):** sample `c ← F.sampleExp n d` and publish `C = c • g` as a
   word via `encodeElGamalPublicKey`. Neither party learns `c`.
2. **Receiver message (`bmOTReceiverQuery`):** given `(d, C, σ)`, sample `b ← F.sampleExp n d`,
   compute `v = b • g` and `other = C - v` (via `decodeElGamal` with exponent `1`), and output
   `pk_σ = v`, `pk_{1-σ} = C - v` (`BMOTReceiverMsg`) together with secret exponent `b`.
3. **Sender response (`bmOTSenderRespond`):** verify `bmOTValidQuery` (`F.isElem (d, pk₀)`,
   `F.isElem (d, pk₁)`, and `pk₀ + pk₁ = C`). If valid, sample one shared exponent
   `r ← F.sampleExp n d` and return `⟨true, r • g, r • pk₀ + m₀, r • pk₁ + m₁⟩`
   (`BMOTSenderResp`); otherwise abort with `⟨false, [], [], []⟩`.
4. **Receiver decryption (`bmOTReceiverDecrypt`):** if `resp.accepted`, recover
   `body_σ - b • ephemeral` via `decodeElGamal`.

Unlike `CslibFrontier/Crypto/Protocols/MPC/DDHOT.lean` (a three-message interactive protocol where
the sender samples and knows the discrete logarithm of its first message `u = a • g` and uses
independent per-branch coins `(rᵢ, sᵢ)`), here the CRS `C` has an unknown discrete logarithm and
the sender encrypts both branches under one shared ElGamal exponent `r`.

## Main definitions

* `Cslib.Crypto.BellareMicaliOT.BMOTReceiverMsg`, `Cslib.Crypto.BellareMicaliOT.BMOTSenderResp`:
  wire records for the receiver's public-key pair and sender's response, encoded via
  `encBMOTReceiverMsg` and `encBMOTSenderResp`.
* `Cslib.Crypto.BellareMicaliOT.BMOTQueryIn`, `Cslib.Crypto.BellareMicaliOT.BMOTRespondIn`,
  `Cslib.Crypto.BellareMicaliOT.BMOTDecryptIn`: structured algorithm inputs with `enc_structure`
  encodings.
* `Cslib.Crypto.BellareMicaliOT.bmOTSetup`, `Cslib.Crypto.BellareMicaliOT.bmOTReceiverMsgOf`,
  `Cslib.Crypto.BellareMicaliOT.bmOTReceiverQuery`,
  `Cslib.Crypto.BellareMicaliOT.bmOTValidQuery`,
  `Cslib.Crypto.BellareMicaliOT.bmOTSenderRespond`,
  `Cslib.Crypto.BellareMicaliOT.bmOTReceiverDecrypt`: word-level protocol algorithms.

## Main results

* `Cslib.Crypto.BellareMicaliOT.isPPTOn_bmOTSetup`,
  `Cslib.Crypto.BellareMicaliOT.computableInPolyTime_bmOTReceiverMsgOf`,
  `Cslib.Crypto.BellareMicaliOT.isPPTOn_bmOTReceiverQuery`,
  `Cslib.Crypto.BellareMicaliOT.computableInPolyTime_bmOTValidQuery`,
  `Cslib.Crypto.BellareMicaliOT.isPPTOn_bmOTSenderRespond`,
  `Cslib.Crypto.BellareMicaliOT.computableInPolyTime_bmOTReceiverDecrypt`: uniform strict-PPT and
  polynomial-time certificates for every protocol algorithm.
* `Cslib.Crypto.BellareMicaliOT.bmOTReceiverMsgOf_encode`,
  `Cslib.Crypto.BellareMicaliOT.bmOTValidQuery_eq_true_iff`,
  `Cslib.Crypto.BellareMicaliOT.bmOT_correct`: algebraic correspondence with `ddhOTReceiverMsg`,
  canonical query-check characterization, and protocol correctness.

## Scope

The protocol is inspired by M. Bellare and S. Micali, "Non-Interactive Oblivious Transfer and
Applications" (CRYPTO 1989); the primary paper was not consulted at source, and the definitions
and security theorems in `Security.lean` are standalone results for this word-level CRS Diffie–
Hellman OT construction.
-/

public section

namespace Cslib.Crypto.BellareMicaliOT

open Cslib.Probability Cslib.Crypto.Protocols.MPC Turing.MultiTapeTM

/-! ### Wire structures and algorithm inputs -/

/-- Receiver's Round 1 message: two encoded group elements `(pk₀, pk₁)` intended to satisfy
`pk₀ + pk₁ = C`. -/
@[ext] structure BMOTReceiverMsg where
  /-- Encoded public key for branch `false` (`0`). -/
  pk₀ : List Bool
  /-- Encoded public key for branch `true` (`1`). -/
  pk₁ : List Bool
deriving DecidableEq

/-- Canonical encoding for `BMOTReceiverMsg` (`pk₀` framed, `pk₁` unframed). -/
enc_structure encBMOTReceiverMsg : BMOTReceiverMsg where
  pk₀ : encBits,
  pk₁ : encBits

/-- Sender's Round 2 response: an acceptance flag, shared ElGamal ephemeral `r • g`, and masked
branch bodies `(r • pk₀ + m₀, r • pk₁ + m₁)`. -/
@[ext] structure BMOTSenderResp where
  /-- Whether the sender accepted the receiver's public-key pair as valid. -/
  accepted : Bool
  /-- Shared ephemeral group element `r • g` (empty when `accepted = false`). -/
  ephemeral : List Bool
  /-- Masked ciphertext body for branch `false` (empty when `accepted = false`). -/
  body₀ : List Bool
  /-- Masked ciphertext body for branch `true` (empty when `accepted = false`). -/
  body₁ : List Bool
deriving DecidableEq

/-- Canonical encoding for `BMOTSenderResp` (fields framed in declaration order except `body₁`). -/
enc_structure encBMOTSenderResp : BMOTSenderResp where
  accepted : encBool,
  ephemeral : encBits,
  body₀ : encBits,
  body₁ : encBits

/-- Input record for `bmOTReceiverQuery`. -/
structure BMOTQueryIn (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Encoded CRS group element `C`. -/
  crs : List Bool
  /-- Receiver's choice bit `σ`. -/
  choice : Bool

/-- Canonical encoding for `BMOTQueryIn` (`secParam` in unary, `desc` via `F.encDesc`). -/
enc_structure encBMOTQueryIn (F : PrimeOrderGroupFamily) : BMOTQueryIn F where
  secParam : encUnary,
  desc : (F.encDesc),
  crs : encBits,
  choice : encBool

/-- Input record for `bmOTSenderRespond`. -/
structure BMOTRespondIn (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Encoded CRS group element `C`. -/
  crs : List Bool
  /-- Encoded branch-`false` message `m₀`. -/
  msg₀ : List Bool
  /-- Encoded branch-`true` message `m₁`. -/
  msg₁ : List Bool
  /-- Receiver's public-key pair `(pk₀, pk₁)`. -/
  query : BMOTReceiverMsg

/-- Canonical encoding for `BMOTRespondIn` (`secParam` in unary, `desc` via `F.encDesc`). -/
enc_structure encBMOTRespondIn (F : PrimeOrderGroupFamily) : BMOTRespondIn F where
  secParam : encUnary,
  desc : (F.encDesc),
  crs : encBits,
  msg₀ : encBits,
  msg₁ : encBits,
  query : encBMOTReceiverMsg

/-- Input record for `bmOTReceiverDecrypt`. -/
structure BMOTDecryptIn (F : PrimeOrderGroupFamily) where
  /-- Group description. -/
  desc : F.Desc
  /-- Receiver's choice bit `σ`. -/
  choice : Bool
  /-- Receiver's secret exponent `b` (binary natural number). -/
  secret : ℕ
  /-- Sender's response. -/
  resp : BMOTSenderResp

/-- Canonical encoding for `BMOTDecryptIn` (`secret` in binary `encNat`). -/
enc_structure encBMOTDecryptIn (F : PrimeOrderGroupFamily) : BMOTDecryptIn F where
  desc : (F.encDesc),
  choice : encBool,
  secret : encNat,
  resp : encBMOTSenderResp

/-! ### Word-level protocol algorithms and efficiency certificates -/

/-- Sample the CRS group element `C = c • g` as an encoded word using `F.sampleExp n d`. -/
@[expose] noncomputable def bmOTSetup (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ProbComp (List Bool) := do
  let c ← F.sampleExp n d
  return F.encodeElGamalPublicKey (d, c)

/-- Uniform strict-PPT certificate for `bmOTSetup`. -/
@[program_certificate] theorem isPPTOn_bmOTSetup (F : PrimeOrderGroupFamily) :
    IsPPTOn (encProd encUnary F.encDesc) encBits (fun p : ℕ × F.Desc => bmOTSetup F p.1 p.2) := by
  have hsamp : IsPPTOn (encProd encUnary F.encDesc) encNat
      (fun p : ℕ × F.Desc => F.sampleExp p.1 p.2) :=
    F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × ℕ => F.encodeElGamalPublicKey (p.1.2, p.2))
      (encProd (encProd encUnary F.encDesc) encNat) encBits :=
    F.computableInPolyTime_encodeElGamalPublicKey.comp
      ((ComputableInPolyTime.snd encUnary F.encDesc).comp (ComputableInPolyTime.fst _ _) |>.prod
        (ComputableInPolyTime.snd _ _))
  exact hsamp.bind_with hpost.isPPTOn

/-- Deterministic construction of the receiver's message `(pk₀, pk₁)` from group parameters `d`,
CRS word `cWord`, choice bit `σ`, and exponent `b : ℕ`: `pk_σ = b • g` and
`pk_{1-σ} = C - b • g`. -/
@[expose] def bmOTReceiverMsgOf (F : PrimeOrderGroupFamily) (d : F.Desc) (cWord : List Bool)
    (σ : Bool) (b : ℕ) : BMOTReceiverMsg :=
  let vWord := F.encodeElGamalPublicKey (d, b)
  let otherWord := F.decodeElGamal (d, 1, vWord, cWord)
  if σ then ⟨otherWord, vWord⟩ else ⟨vWord, otherWord⟩

/-- Polynomial-time certificate for `bmOTReceiverMsgOf`. -/
@[fun_prop] theorem computableInPolyTime_bmOTReceiverMsgOf (F : PrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {cWord : α → List Bool} {σ : α → Bool}
    {b : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hc : ComputableInPolyTime cWord enc encBits)
    (hσ : ComputableInPolyTime σ enc encBool) (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun a => bmOTReceiverMsgOf F (d a) (cWord a) (σ a) (b a))
      enc encBMOTReceiverMsg := by
  have hv : ComputableInPolyTime (fun a => F.encodeElGamalPublicKey (d a, b a)) enc encBits :=
    F.computableInPolyTime_encodeElGamalPublicKey.comp (hd.prod hb)
  have hother : ComputableInPolyTime
      (fun a => F.decodeElGamal (d a, 1, F.encodeElGamalPublicKey (d a, b a), cWord a))
      enc encBits :=
    F.computableInPolyTime_decodeElGamal.comp
      (hd.prod ((ComputableInPolyTime.const 1).prod (hv.prod hc)))
  have htrue := encBMOTReceiverMsg_mk_polyTime hother hv
  have hfalse := encBMOTReceiverMsg_mk_polyTime hv hother
  exact (ComputableInPolyTime.ite hσ htrue hfalse).of_enc_eq fun _ => rfl

/-- Receiver Round 1 query algorithm: samples `b ← F.sampleExp n d` and outputs
`(bmOTReceiverMsgOf F d cWord σ b, b)`. -/
@[expose] noncomputable def bmOTReceiverQuery (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (cWord : List Bool) (σ : Bool) : ProbComp (BMOTReceiverMsg × ℕ) := do
  let b ← F.sampleExp n d
  return (bmOTReceiverMsgOf F d cWord σ b, b)

/-- Uniform strict-PPT certificate for `bmOTReceiverQuery`. -/
@[program_certificate] theorem isPPTOn_bmOTReceiverQuery (F : PrimeOrderGroupFamily) :
    IsPPTOn (encBMOTQueryIn F) (encProd encBMOTReceiverMsg encNat)
      (fun q : BMOTQueryIn F => bmOTReceiverQuery F q.secParam q.desc q.crs q.choice) := by
  have hsamp : IsPPTOn (encBMOTQueryIn F) encNat
      (fun q : BMOTQueryIn F => F.sampleExp q.secParam q.desc) :=
    F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
  have hmsg := computableInPolyTime_bmOTReceiverMsgOf F
    (enc := encProd (encBMOTQueryIn F) encNat)
    (d := fun p : BMOTQueryIn F × ℕ => p.1.desc) (cWord := fun p => p.1.crs)
    (σ := fun p => p.1.choice) (b := fun p => p.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  exact hsamp.bind_with (hmsg.prod (ComputableInPolyTime.snd _ _)).isPPTOn

/-- Sender's validity check on a receiver message: both components are canonical group encodings
and sum to the CRS word `cWord`. -/
@[expose] def bmOTValidQuery (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cWord : List Bool) (msg : BMOTReceiverMsg) : Bool :=
  F.isElem (d, msg.pk₀) && F.isElem (d, msg.pk₁) && (F.add (d, msg.pk₀, msg.pk₁) == cWord)

/-- Polynomial-time certificate for `bmOTValidQuery`. -/
@[fun_prop] theorem computableInPolyTime_bmOTValidQuery (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {cWord : α → List Bool}
    {msg : α → BMOTReceiverMsg}
    (hd : ComputableInPolyTime d enc F.encDesc) (hc : ComputableInPolyTime cWord enc encBits)
    (hmsg : ComputableInPolyTime msg enc encBMOTReceiverMsg) :
    ComputableInPolyTime (fun a => bmOTValidQuery F (d a) (cWord a) (msg a)) enc encBool := by
  have hp0 : ComputableInPolyTime (fun a => (msg a).pk₀) enc encBits :=
    (by fun_prop : ComputableInPolyTime BMOTReceiverMsg.pk₀ encBMOTReceiverMsg encBits).comp hmsg
  have hp1 : ComputableInPolyTime (fun a => (msg a).pk₁) enc encBits :=
    (by fun_prop : ComputableInPolyTime BMOTReceiverMsg.pk₁ encBMOTReceiverMsg encBits).comp hmsg
  have he0 := F.computableInPolyTime_isElem_app hd hp0
  have he1 := F.computableInPolyTime_isElem_app hd hp1
  have hsum : ComputableInPolyTime (fun a => F.add (d a, (msg a).pk₀, (msg a).pk₁)) enc encBits :=
    F.toPrimeOrderGroupFamily.computableInPolyTime_add_comp hd hp0 hp1
  exact ((he0.bool_and' he1).bool_and' (hsum.beq hc)).of_enc_eq fun _ => rfl

/-- Sender Round 2 response algorithm: checks `bmOTValidQuery` and, when valid, samples a shared
exponent `r ← F.sampleExp n d` and ElGamal-encrypts `(m₀Word, m₁Word)` under `(pk₀, pk₁)`. -/
@[expose] noncomputable def bmOTSenderRespond (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (cWord m₀Word m₁Word : List Bool) (msg : BMOTReceiverMsg) :
    ProbComp BMOTSenderResp :=
  if bmOTValidQuery F d cWord msg then do
    let r ← F.sampleExp n d
    let eph := F.encodeElGamalPublicKey (d, r)
    let body₀ := (F.encodeElGamalEncrypt (d, msg.pk₀, m₀Word, r)).2
    let body₁ := (F.encodeElGamalEncrypt (d, msg.pk₁, m₁Word, r)).2
    return ⟨true, eph, body₀, body₁⟩
  else
    pure ⟨false, [], [], []⟩

/-- Uniform strict-PPT certificate for `bmOTSenderRespond`. -/
@[program_certificate] theorem isPPTOn_bmOTSenderRespond (F : DecodablePrimeOrderGroupFamily) :
    IsPPTOn (encBMOTRespondIn F.toPrimeOrderGroupFamily) encBMOTSenderResp
      (fun inp : BMOTRespondIn F.toPrimeOrderGroupFamily =>
        bmOTSenderRespond F inp.secParam inp.desc inp.crs inp.msg₀ inp.msg₁ inp.query) := by
  let EIn := encBMOTRespondIn F.toPrimeOrderGroupFamily
  have hguard := computableInPolyTime_bmOTValidQuery F (enc := EIn)
    (d := fun x : BMOTRespondIn F.toPrimeOrderGroupFamily => x.desc)
    (cWord := fun x => x.crs) (msg := fun x => x.query)
    (by fun_prop) (by fun_prop) (by fun_prop)
  have hsamp : IsPPTOn EIn encNat
      (fun x : BMOTRespondIn F.toPrimeOrderGroupFamily => F.sampleExp x.secParam x.desc) :=
    F.toPrimeOrderGroupFamily.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
  have hpost : ComputableInPolyTime
      (fun p : BMOTRespondIn F.toPrimeOrderGroupFamily × ℕ =>
        (⟨true, F.encodeElGamalPublicKey (p.1.desc, p.2),
          (F.encodeElGamalEncrypt (p.1.desc, p.1.query.pk₀, p.1.msg₀, p.2)).2,
          (F.encodeElGamalEncrypt (p.1.desc, p.1.query.pk₁, p.1.msg₁, p.2)).2⟩ : BMOTSenderResp))
      (encProd EIn encNat) encBMOTSenderResp := by
    let EP := encProd EIn encNat
    have hd : ComputableInPolyTime
        (fun p : BMOTRespondIn F.toPrimeOrderGroupFamily × ℕ => p.1.desc) EP F.encDesc := by
      fun_prop
    have hr : ComputableInPolyTime
        (fun p : BMOTRespondIn F.toPrimeOrderGroupFamily × ℕ => p.2) EP encNat := by fun_prop
    have hp0 : ComputableInPolyTime
        (fun p : BMOTRespondIn F.toPrimeOrderGroupFamily × ℕ => p.1.query.pk₀) EP encBits := by
      fun_prop
    have hp1 : ComputableInPolyTime
        (fun p : BMOTRespondIn F.toPrimeOrderGroupFamily × ℕ => p.1.query.pk₁) EP encBits := by
      fun_prop
    have hm0 : ComputableInPolyTime
        (fun p : BMOTRespondIn F.toPrimeOrderGroupFamily × ℕ => p.1.msg₀) EP encBits := by
      fun_prop
    have hm1 : ComputableInPolyTime
        (fun p : BMOTRespondIn F.toPrimeOrderGroupFamily × ℕ => p.1.msg₁) EP encBits := by
      fun_prop
    have heph := F.toPrimeOrderGroupFamily.computableInPolyTime_encodeElGamalPublicKey.comp
      (hd.prod hr)
    have hb0 := (F.toPrimeOrderGroupFamily.computableInPolyTime_encodeElGamalEncrypt.comp
      (hd.prod (hp0.prod (hm0.prod hr)))).snd'
    have hb1 := (F.toPrimeOrderGroupFamily.computableInPolyTime_encodeElGamalEncrypt.comp
      (hd.prod (hp1.prod (hm1.prod hr)))).snd'
    exact encBMOTSenderResp_mk_polyTime (ComputableInPolyTime.const true) heph hb0 hb1
  exact IsPPTOn.cond hguard (hsamp.bind_with hpost.isPPTOn)
    (ComputableInPolyTime.const (⟨false, [], [], []⟩ : BMOTSenderResp)).isPPTOn

/-- Receiver output extraction: if the sender accepted, ElGamal-decrypt the chosen branch
ciphertext with secret exponent `b`; otherwise return `[]`. -/
@[expose] def bmOTReceiverDecrypt (F : PrimeOrderGroupFamily) (d : F.Desc) (σ : Bool) (b : ℕ)
    (resp : BMOTSenderResp) : List Bool :=
  if resp.accepted then
    F.decodeElGamal (d, b, resp.ephemeral, if σ then resp.body₁ else resp.body₀)
  else
    []

/-- Polynomial-time certificate for `bmOTReceiverDecrypt`. -/
@[program_certificate, fun_prop] theorem computableInPolyTime_bmOTReceiverDecrypt
    (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun inp : BMOTDecryptIn F => bmOTReceiverDecrypt F inp.desc inp.choice inp.secret inp.resp)
      (encBMOTDecryptIn F) encBits := by
  let E := encBMOTDecryptIn F
  have hacc : ComputableInPolyTime (fun x : BMOTDecryptIn F => x.resp.accepted) E encBool := by
    fun_prop
  have hσ : ComputableInPolyTime (fun x : BMOTDecryptIn F => x.choice) E encBool := by fun_prop
  have hb0 : ComputableInPolyTime (fun x : BMOTDecryptIn F => x.resp.body₀) E encBits := by
    fun_prop
  have hb1 : ComputableInPolyTime (fun x : BMOTDecryptIn F => x.resp.body₁) E encBits := by
    fun_prop
  have hbody := ComputableInPolyTime.ite hσ hb1 hb0
  have hd : ComputableInPolyTime (fun x : BMOTDecryptIn F => x.desc) E F.encDesc := by fun_prop
  have hb : ComputableInPolyTime (fun x : BMOTDecryptIn F => x.secret) E encNat := by fun_prop
  have heph : ComputableInPolyTime (fun x : BMOTDecryptIn F => x.resp.ephemeral) E encBits := by
    fun_prop
  have hdec := F.computableInPolyTime_decodeElGamal.comp (hd.prod (hb.prod (heph.prod hbody)))
  exact (ComputableInPolyTime.ite hacc hdec (ComputableInPolyTime.const [])).of_enc_eq fun _ => rfl

/-! ### Algebraic correspondence and protocol correctness -/

/-- `bmOTReceiverMsgOf` encodes `Cslib.Crypto.Protocols.MPC.ddhOTReceiverMsg` componentwise. -/
theorem bmOTReceiverMsgOf_encode (F : PrimeOrderGroupFamily) (d : F.Desc) (C : F.Carrier d)
    (σ : Bool) (b : ℕ) :
    bmOTReceiverMsgOf F d (F.encode d C) σ b =
      ⟨F.encode d (ddhOTReceiverMsg (F.generator d) σ (b : ZMod (F.order d)) C).1,
        F.encode d (ddhOTReceiverMsg (F.generator d) σ (b : ZMod (F.order d)) C).2⟩ := by
  have hother : F.decodeElGamal (d, 1, F.encode d ((b : ZMod (F.order d)) • F.generator d),
      F.encode d C) = F.encode d (C - (b : ZMod (F.order d)) • F.generator d) := by
    rw [F.decodeElGamal_encode]
    simp [PrimeOrderGroupFamily.elGamalDecrypt, ElGamal.decrypt]
  cases σ <;>
    simp [bmOTReceiverMsgOf, ddhOTReceiverMsg, F.encodeElGamalPublicKey_eq_encode, hother]

/-- Canonical characterization of `bmOTValidQuery`: it returns `true` on `F.encode d C` if and only
if `msg.pk₀` and `msg.pk₁` encode group elements summing to `C`. -/
theorem bmOTValidQuery_eq_true_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (C : F.Carrier d) (msg : BMOTReceiverMsg) :
    bmOTValidQuery F d (F.encode d C) msg = true ↔
      ∃ pk₀ pk₁ : F.Carrier d,
        msg.pk₀ = F.encode d pk₀ ∧ msg.pk₁ = F.encode d pk₁ ∧ pk₀ + pk₁ = C := by
  constructor
  · intro h
    simp only [bmOTValidQuery, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨he0, he1⟩, hadd⟩ := h
    obtain ⟨pk₀, _, h0⟩ := F.exists_decode_eq_some_of_isElem he0
    obtain ⟨pk₁, _, h1⟩ := F.exists_decode_eq_some_of_isElem he1
    refine ⟨pk₀, pk₁, h0.symm, h1.symm, ?_⟩
    rw [← h0, ← h1, F.add_encode] at hadd
    exact F.encode_injective d hadd
  · rintro ⟨pk₀, pk₁, h0, h1, hsum⟩
    simp [bmOTValidQuery, h0, h1, F.add_encode, hsum]

/-- Every honest receiver query built by `bmOTReceiverMsgOf` passes `bmOTValidQuery`. -/
theorem bmOTValidQuery_bmOTReceiverMsgOf (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (C : F.Carrier d) (σ : Bool) (b : ℕ) :
    bmOTValidQuery F d (F.encode d C)
      (bmOTReceiverMsgOf F.toPrimeOrderGroupFamily d (F.encode d C) σ b) = true := by
  rw [bmOTValidQuery_eq_true_iff, bmOTReceiverMsgOf_encode]
  exact ⟨_, _, rfl, rfl, ddhOTReceiverMsg_add (F.generator d) σ (b : ZMod (F.order d)) C⟩

/-- **Protocol correctness**: for every group element CRS `C`, messages `m₀, m₁`, and choice bit
`σ`, every honest execution of `bmOTReceiverQuery`, `bmOTSenderRespond`, and `bmOTReceiverDecrypt`
succeeds (`resp.accepted = true`) and outputs `F.encode d (if σ then m₁ else m₀)`. -/
theorem bmOT_correct (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (C m₀ m₁ : F.Carrier d) (σ : Bool) {msg : BMOTReceiverMsg} {b : ℕ} {resp : BMOTSenderResp}
    (hq : (msg, b) ∈
      (ProbComp.eval (bmOTReceiverQuery F.toPrimeOrderGroupFamily n d (F.encode d C) σ)).support)
    (hs : resp ∈ (ProbComp.eval (bmOTSenderRespond F n d (F.encode d C)
      (F.encode d m₀) (F.encode d m₁) msg)).support) :
    resp.accepted = true ∧
      bmOTReceiverDecrypt F.toPrimeOrderGroupFamily d σ b resp =
        F.encode d (if σ then m₁ else m₀) := by
  simp only [bmOTReceiverQuery, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hq
  obtain ⟨b', _, rfl, rfl⟩ := hq
  have hvalid := bmOTValidQuery_bmOTReceiverMsgOf F d C σ b
  simp only [bmOTSenderRespond, hvalid, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
  obtain ⟨r, _, rfl⟩ := hs
  refine ⟨rfl, ?_⟩
  simp only [bmOTReceiverDecrypt, ↓reduceIte, bmOTReceiverMsgOf_encode]
  cases σ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, ddhOTReceiverMsg,
      F.encodeElGamalPublicKey_eq_encode, F.encodeElGamalEncrypt_encode,
      PrimeOrderGroupFamily.elGamalEncrypt, ElGamal.encrypt, F.decodeElGamal_encode,
      PrimeOrderGroupFamily.elGamalDecrypt, ElGamal.decrypt]
  · congr 1
    rw [smul_comm]
    abel
  · congr 1
    rw [smul_comm]
    abel

end Cslib.Crypto.BellareMicaliOT
