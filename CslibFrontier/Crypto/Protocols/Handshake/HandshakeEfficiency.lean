/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Crypto.Protocols.Handshake.NoiseXX
public import CslibFrontier.Crypto.Protocols.Handshake.TLS13Core
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Efficiency Certificates for TLS 1.3 and Noise XX Reductions

Fixed-parameter strict-PPT (`IsPPTOn`) and strict oracle-PPT (`IsOraclePPTOn`, lowered to word
oracles via `Cslib.OracleCodec.toWord`) efficiency certificates for every explicit security
reduction defined in `CslibFrontier.Crypto.Protocols.Handshake.TLS13Core` and
`CslibFrontier.Crypto.Protocols.Handshake.NoiseXX`, together with concrete power-of-2 non-vacuity
witnesses (`G = ZMod 2`, `K = Bool`) verifying joint satisfiability of the encoding and sampling
hypotheses.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.TLS13EncCtx`: fixed-parameter encoding and PPT primitive
  context for TLS 1.3 reductions.
* `Cslib.Crypto.Protocols.Handshake.NoiseXXEncCtx`: fixed-parameter encoding and PPT primitive
  context for Noise XX reductions.

## Main results

* Strict-PPT and strict oracle-PPT certificates for all 14 TLS 1.3 reductions
  (`isPPTOn_tls13FSCont`, `isPPTOn_tls13FSIdealCont`, `isPPTOn_tls13BindCont`,
  `isOraclePPTOn_tls13ToSigForger`, `isPPTOn_tls13ToCVCRHF`, `isPPTOn_tls13ToBindCRHF`,
  `isPPTOn_tls13ToDDH`, `isPPTOn_tls13ToHsExtractKDF`,
  `isOraclePPTOn_tls13ToHsExpandPRF`, `isPPTOn_tls13FSToMsExtractKDF`,
  `isOraclePPTOn_tls13FSToApExpandPRF`, `isPPTOn_tls13BindToFkKDF`,
  `isPPTOn_tls13BindToMACChoose`, `isPPTOn_tls13BindToMACGuess`).
* Strict-PPT and strict oracle-PPT certificates for all 12 Noise XX reductions
  (`isPPTOn_noiseXXFSToDDH`, `isPPTOn_noiseXXFSToEeKDF`, `isOraclePPTOn_noiseXXFSToEsPRF`,
  `isOraclePPTOn_noiseXXFSToSePRF`, `isPPTOn_noiseXXFSToSplitKDF`,
  `isPPTOn_noiseXXFSIdealToDDH`, `isPPTOn_noiseXXFSIdealToEeKDF`,
  `isOraclePPTOn_noiseXXFSIdealToEsPRF`, `isOraclePPTOn_noiseXXFSIdealToSePRF`,
  `isPPTOn_noiseXXKCIToDDH`, `isOraclePPTOn_noiseXXKCIToDualPRF`,
  `isPPTOn_noiseXXKCIToAEADForge`).
-/

public section

namespace Cslib.Crypto.Protocols.Handshake

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Structure/inductive encodings and word-oracle query helper -/

private theorem isOraclePPTOn_queryWord_const {Op Q R : Type} [DecidableEq Op] [Finite Op]
    (c : OracleCodec Op Q fun _ => R) {opEncoding : Op ↪ List Bool}
    {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    (hEncQ : ComputableInPolyTime c.encodeQuery encQ (encProd opEncoding encBits))
    {decR : List Bool → R} (hDecR : ComputableInPolyTime decR encBits encR) (maxReply : ℕ) :
    IsOraclePPTOn encQ encR (c.queryWord (fun _ => maxReply) (fun _ => decR)) :=
  IsOraclePPTOn.queryWord c (opEncoding := opEncoding) hEncQ
    (ComputableInPolyTime.const maxReply) (by realize_ppt)

section Encodings

variable {G R Aux K D PK SK Sig St₁ St₂ CTStatic CTEmpty : Type} {q : ℕ}

/-- Polynomial-time encoding of `TLS13Label`. -/
abbrev encTLS13Label : TLS13Label ↪ List Bool :=
  encFinEnum TLS13Label

/-- Polynomial-time encoding of `TLS13ClientHello`. -/
enc_structure encTLS13ClientHello (encG : G ↪ List Bool) (encR : R ↪ List Bool) :
    TLS13ClientHello G R where
  clientRandom : encR, ephemeralShare : encG

/-- Polynomial-time encoding of `TLS13ServerHello`. -/
enc_structure encTLS13ServerHello (encG : G ↪ List Bool) (encR : R ↪ List Bool) :
    TLS13ServerHello G R where
  serverRandom : encR, ephemeralShare : encG

/-- Polynomial-time encoding of `TLS13ServerFlight`. -/
enc_structure encTLS13ServerFlight (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encAux : Aux ↪ List Bool) (encSig : Sig ↪ List Bool) (encK : K ↪ List Bool) :
    TLS13ServerFlight G R Aux Sig K where
  sh : (encTLS13ServerHello encG encR), ee : encAux, cert : encAux,
  certVerify : encSig, finished : encK

/-- Polynomial-time encoding of `TLS13CVTranscript`. -/
enc_structure encTLS13CVTranscript (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encAux : Aux ↪ List Bool) :
    TLS13CVTranscript G R Aux where
  ch : (encTLS13ClientHello encG encR), sh : (encTLS13ServerHello encG encR),
  ee : encAux, cert : encAux

/-- Polynomial-time encoding of `TLS13FinTranscript`. -/
enc_structure encTLS13FinTranscript (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encAux : Aux ↪ List Bool) (encSig : Sig ↪ List Bool) :
    TLS13FinTranscript G R Aux Sig where
  cv : (encTLS13CVTranscript encG encR encAux), certVerify : encSig

/-- Polynomial-time encoding of `TLS13FullTranscript`. -/
enc_structure encTLS13FullTranscript (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encAux : Aux ↪ List Bool) (encSig : Sig ↪ List Bool) (encK : K ↪ List Bool) :
    TLS13FullTranscript G R Aux Sig K where
  fin : (encTLS13FinTranscript encG encR encAux encSig), finished : encK

/-- Polynomial-time encoding of `TLS13Scheme.TLS13MatchedInput`. -/
enc_structure encTLS13MatchedInput (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encAux : Aux ↪ List Bool) (encSig : Sig ↪ List Bool) (encK : K ↪ List Bool)
    (encSK : SK ↪ List Bool) (encSt₂ : St₂ ↪ List Bool) :
    TLS13Scheme.TLS13MatchedInput G R Aux Sig K SK St₂ where
  state : encSt₂, sk : encSK,
  serverTranscript : (encTLS13FullTranscript encG encR encAux encSig encK),
  clientTranscript : (encTLS13FullTranscript encG encR encAux encSig encK),
  sigValid : encBool, finishedKey : encK, derivedHandshake : encK

/-- Polynomial-time encoding of `TLS13Scheme.TLS13BindMACState`. -/
enc_structure encTLS13BindMACState (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encSig : Sig ↪ List Bool) (encSt₁ : St₁ ↪ List Bool) :
    TLS13Scheme.TLS13BindMACState G R Sig St₁ where
  ch : (encTLS13ClientHello encG encR), sh : (encTLS13ServerHello encG encR),
  sig : encSig, st₁ : encSt₁

/-- Polynomial-time encoding of `NoiseXXMsg1`. -/
enc_structure encNoiseXXMsg1 (encG : G ↪ List Bool) :
    NoiseXXMsg1 G where
  ephemeral : encG

/-- Polynomial-time encoding of `NoiseXXMsg2`. -/
enc_structure encNoiseXXMsg2 (encG : G ↪ List Bool) (encS : CTStatic ↪ List Bool)
    (encE : CTEmpty ↪ List Bool) :
    NoiseXXMsg2 G CTStatic CTEmpty where
  ephemeral : encG, encStatic : encS, encPayload : encE

/-- Polynomial-time encoding of `NoiseXXMsg3`. -/
enc_structure encNoiseXXMsg3 (encS : CTStatic ↪ List Bool) (encE : CTEmpty ↪ List Bool) :
    NoiseXXMsg3 CTStatic CTEmpty where
  encStatic : encS, encPayload : encE

/-- Polynomial-time encoding of `NoiseXXTranscript`. -/
enc_structure encNoiseXXTranscript (encG : G ↪ List Bool) (encS : CTStatic ↪ List Bool)
    (encE : CTEmpty ↪ List Bool) :
    NoiseXXTranscript G CTStatic CTEmpty where
  msg1 : (encNoiseXXMsg1 encG), msg2 : (encNoiseXXMsg2 encG encS encE),
  msg3 : (encNoiseXXMsg3 encS encE)

/-- Polynomial-time encoding of `NoiseXXScheme.NoiseXXFSView`. -/
enc_structure encNoiseXXFSView (encExp : ZMod q ↪ List Bool) (encG : G ↪ List Bool)
    (encK : K ↪ List Bool) (encD : D ↪ List Bool) (encS : CTStatic ↪ List Bool)
    (encE : CTEmpty ↪ List Bool) :
    NoiseXXScheme.NoiseXXFSView G q K D CTStatic CTEmpty where
  initStaticPriv : encExp, respStaticPriv : encExp,
  transcript : (encNoiseXXTranscript encG encS encE),
  handshakeHash : encD, challengeKeys : (encProd encK encK)

/-- Polynomial-time encoding of byte lists (`List Byte`). -/
abbrev encByteList : List Byte ↪ List Bool :=
  encList (encFinEnum Byte)

/-- Polynomial-time encoding of a DDH group-element triple `(X, Y, Z)`. -/
abbrev encDDHTriple (encG : G ↪ List Bool) : (G × G × G) ↪ List Bool :=
  encProd encG (encProd encG encG)

/-- Polynomial-time encoding of a 4-argument nonce-bearing AEAD input `(k, nonce, ad, x)`. -/
abbrev encAEADNonceIn {X : Type} (encK : K ↪ List Bool) (encD : D ↪ List Bool)
    (encX : X ↪ List Bool) : (K × ℕ × D × X) ↪ List Bool :=
  encProd encK (encProd encNat (encProd encD encX))

end Encodings

/-! ### 2. Fixed-parameter TLS 1.3 PPT reduction certificates -/

/-- Fixed-parameter encoding and primitive-PPT context for a `TLS13Scheme`. -/
structure TLS13EncCtx {G R Aux K D PK SK Sig : Type} {q : ℕ} [NeZero q]
    [AddCommGroup G] [Module (ZMod q) G] [Fintype R] [Nonempty R] [Fintype K] [Nonempty K]
    (S : TLS13Scheme G q R Aux K D PK SK Sig) (St₁ St₂ : Type) where
  /-- Encoding of group elements. -/
  encG : G ↪ List Bool
  /-- Encoding of scalars in `ZMod q`. -/
  encExp : ZMod q ↪ List Bool
  /-- Encoding of handshake nonces. -/
  encR : R ↪ List Bool
  /-- Encoding of `EncryptedExtensions`/`Certificate` payloads. -/
  encAux : Aux ↪ List Bool
  /-- Encoding of symmetric keys and MAC tags. -/
  encK : K ↪ List Bool
  /-- Encoding of transcript digests. -/
  encD : D ↪ List Bool
  /-- Encoding of server verification keys. -/
  encPK : PK ↪ List Bool
  /-- Encoding of server signing keys. -/
  encSK : SK ↪ List Bool
  /-- Encoding of signatures. -/
  encSig : Sig ↪ List Bool
  /-- Encoding of adversary phase-1 state. -/
  encSt₁ : St₁ ↪ List Bool
  /-- Encoding of adversary phase-2 state. -/
  encSt₂ : St₂ ↪ List Bool
  /-- Strict-PPT uniform scalar sampler. -/
  hUnifExp : IsPPTOn encUnit encExp (fun _ => ProbComp.uniform (ZMod q))
  /-- Strict-PPT uniform nonce sampler. -/
  hUnifR : IsPPTOn encUnit encR (fun _ => ProbComp.uniform R)
  /-- Strict-PPT uniform key sampler. -/
  hUnifK : IsPPTOn encUnit encK (fun _ => ProbComp.uniform K)
  /-- Poly-time arbitrary scalar multiplication `(y, X) ↦ y • X`. -/
  hSmul2 : ComputableInPolyTime (fun (y, X) => y • X) (encProd encExp encG) encG
  /-- Poly-time `extractDH derivedEarly`. -/
  hExtractDH : ComputableInPolyTime (fun z : G => S.extractDH S.derivedEarly z) encG encK
  /-- Poly-time `extractZero`. -/
  hExtractZero : ComputableInPolyTime S.extractZero encK encK
  /-- Poly-time `expand`. -/
  hExpand : ComputableInPolyTime (fun (k, lbl, d) => S.expand k lbl d)
    (encProd encK (encProd encTLS13Label encD)) encK
  /-- Poly-time `hsHash`. -/
  hHsHash : ComputableInPolyTime
    (fun (ch, sh) => S.hsHash ch sh)
    (encProd (encTLS13ClientHello encG encR) (encTLS13ServerHello encG encR)) encD
  /-- Poly-time `cvSignMsg`. -/
  hCVSignMsg : ComputableInPolyTime S.cvSignMsg
    (encTLS13CVTranscript encG encR encAux) encByteList
  /-- Poly-time `finHash`. -/
  hFinHash : ComputableInPolyTime S.finHash
    (encTLS13FinTranscript encG encR encAux encSig) encD
  /-- Poly-time `apHash`. -/
  hApHash : ComputableInPolyTime S.apHash
    (encTLS13FullTranscript encG encR encAux encSig encK) encD
  /-- Poly-time `encodeCVTranscript`. -/
  hEncodeCV : ComputableInPolyTime S.wire.encodeCVTranscript
    (encTLS13CVTranscript encG encR encAux) encByteList
  /-- Poly-time `encodeFinTranscript`. -/
  hEncodeFin : ComputableInPolyTime S.wire.encodeFinTranscript
    (encTLS13FinTranscript encG encR encAux encSig) encByteList
  /-- Poly-time `Finished` MAC. -/
  hMac : ComputableInPolyTime (fun (k, d) => S.mac k d) (encProd encK encD) encK
  /-- Strict-PPT signature key generation. -/
  hSigKeyGen : IsPPTOn encUnit (encProd encPK encSK) (fun _ => S.sigKeyGen)
  /-- Strict-PPT signing algorithm. -/
  hSigSign : IsPPTOn (encProd encSK encByteList) encSig (fun (sk, m) => S.sigSign sk m)
  /-- Poly-time signature verification. -/
  hSigVerify : ComputableInPolyTime (fun (pk, m, σ) => S.sigVerify pk m σ)
    (encProd encPK (encProd encByteList encSig)) encBool

section TLS13Certs

variable {G R Aux K D PK SK Sig St₁ St₂ : Type}

private structure TLS13StageArgs (G R K PK SK : Type) where
  pk : PK
  sk : SK
  rC : R
  rS : R
  shareC : G
  shareS : G
  fk : K
  dHS : K

private enc_structure encTLS13StageArgs
    (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encK : K ↪ List Bool) (encPK : PK ↪ List Bool) (encSK : SK ↪ List Bool) :
    TLS13StageArgs G R K PK SK where
  pk : encPK, sk : encSK, rC : encR, rS : encR,
  shareC : encG, shareS : encG, fk : encK, dHS : encK

variable {q : ℕ} [NeZero q]
  [AddCommGroup G] [Module (ZMod q) G] [Fintype R] [Nonempty R] [Fintype K] [Nonempty K]
  {S : TLS13Scheme G q R Aux K D PK SK Sig} (ctx : TLS13EncCtx S St₁ St₂)

/-- ClientHello encoding shorthand for `ctx`. -/
abbrev TLS13EncCtx.encCH := encTLS13ClientHello ctx.encG ctx.encR
/-- ServerFlight encoding shorthand for `ctx`. -/
abbrev TLS13EncCtx.encFl := encTLS13ServerFlight ctx.encG ctx.encR ctx.encAux ctx.encSig ctx.encK
/-- MatchedInput encoding shorthand for `ctx`. -/
abbrev TLS13EncCtx.encMI :=
  encTLS13MatchedInput ctx.encG ctx.encR ctx.encAux ctx.encSig ctx.encK ctx.encSK ctx.encSt₂
/-- BindMACState encoding shorthand for `ctx`. -/
abbrev TLS13EncCtx.encMS :=
  encTLS13BindMACState ctx.encG ctx.encR ctx.encSig ctx.encSt₁
/-- Forward-secrecy adversary phase-3 input encoding for `ctx`. -/
abbrev TLS13EncCtx.encFSPhase3In :=
  encProd ctx.encSt₂ (encProd ctx.encSK (encOption (encProd ctx.encK ctx.encK)))
/-- Stage-arguments encoding shorthand for `ctx`. -/
private abbrev encStage :=
  encTLS13StageArgs ctx.encG ctx.encR ctx.encK ctx.encPK ctx.encSK

private theorem computable_tls13Smul :
    ComputableInPolyTime (fun x : ZMod q => x • S.g) ctx.encExp ctx.encG := by
  have := ctx.hSmul2
  realize_ppt

/-- **Strict-PPT certificate for `tls13FSCont`**. -/
theorem isPPTOn_tls13FSCont [DecidableEq K]
    (A : TLS13Scheme.TLS13FSAdversary G R Aux Sig K PK SK St₁ St₂)
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool (fun (st₂, sk, out) => A.phase3 st₂ sk out)) :
    IsPPTOn ctx.encMI encBool (S.tls13FSCont A) := by
  have := ctx.hExtractZero
  have := ctx.hExpand
  have := ctx.hFinHash
  have := ctx.hApHash
  have := ctx.hMac
  unfold TLS13Scheme.tls13FSCont
  realize_ppt

/-- **Strict-PPT certificate for `tls13FSIdealCont`**. -/
theorem isPPTOn_tls13FSIdealCont [DecidableEq K]
    (A : TLS13Scheme.TLS13FSAdversary G R Aux Sig K PK SK St₁ St₂)
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool (fun (st₂, sk, out) => A.phase3 st₂ sk out)) :
    IsPPTOn ctx.encMI encBool (S.tls13FSIdealCont A) := by
  have := ctx.hUnifK
  have := ctx.hFinHash
  have := ctx.hMac
  unfold TLS13Scheme.tls13FSIdealCont
  realize_ppt

/-- **Strict-PPT certificate for `tls13BindCont`**. -/
theorem isPPTOn_tls13BindCont [DecidableEq K] [DecidableEq D] :
    IsPPTOn ctx.encMI encBool S.tls13BindCont := by
  have := ctx.hFinHash
  have := ctx.hMac
  unfold TLS13Scheme.tls13BindCont
  realize_ppt

private def tls13RunMatchedInputArgs
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (S : TLS13Scheme G q R Aux K D PK SK Sig)
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (a : TLS13StageArgs G R K PK SK) :
    ProbComp (Option (TLS13Scheme.TLS13MatchedInput G R Aux Sig K SK St₂)) :=
  S.tls13RunMatchedInput M a.pk a.sk a.rC a.rS a.shareC a.shareS a.fk a.dHS

private def tls13MkMatchedOpt
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (S : TLS13Scheme G q R Aux K D PK SK Sig)
    (x : TLS13StageArgs G R K PK SK × TLS13CVTranscript G R Aux ×
      TLS13FullTranscript G R Aux Sig K × TLS13ServerFlight G R Aux Sig K × St₂) :
    Option (TLS13Scheme.TLS13MatchedInput G R Aux Sig K SK St₂) :=
  let (a, tCV_S, tFull_S, flightC, st₂) := x
  let tCV_C : TLS13CVTranscript G R Aux := ⟨⟨a.rC, a.shareC⟩, flightC.sh, flightC.ee, flightC.cert⟩
  if tCV_C ≠ tCV_S then none
  else
    let tFin_C : TLS13FinTranscript G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
    some ⟨st₂, a.sk, tFull_S, ⟨tFin_C, flightC.finished⟩,
      S.sigVerify a.pk (S.cvSignMsg tCV_C) flightC.certVerify, a.fk, a.dHS⟩

private theorem isPPTOn_tls13RunMatchedInput
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn (encStage ctx) (encOption ctx.encMI)
      (tls13RunMatchedInputArgs S M) := by
  have := ctx.hCVSignMsg
  have := ctx.hFinHash
  have := ctx.hMac
  have := ctx.hSigSign
  have := ctx.hSigVerify
  have hMkOpt : ComputableInPolyTime (tls13MkMatchedOpt S)
      (encProd (encStage ctx)
        (encProd (encTLS13CVTranscript ctx.encG ctx.encR ctx.encAux)
          (encProd (encTLS13FullTranscript ctx.encG ctx.encR ctx.encAux ctx.encSig ctx.encK)
            (encProd ctx.encFl ctx.encSt₂))))
      (encOption ctx.encMI) := by
    unfold tls13MkMatchedOpt
    realize_ppt
  have heq : tls13RunMatchedInputArgs S M = (fun a => do
      let ch : TLS13ClientHello G R := ⟨a.rC, a.shareC⟩
      let (ch', st₁) ← M.phase1 a.pk ch
      if ch' ≠ ch then pure none
      else
        let sh : TLS13ServerHello G R := ⟨a.rS, a.shareS⟩
        let tCV_S : TLS13CVTranscript G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
        let sig ← S.sigSign a.sk (S.cvSignMsg tCV_S)
        let tFin_S : TLS13FinTranscript G R Aux Sig := ⟨tCV_S, sig⟩
        let fin := S.mac a.fk (S.finHash tFin_S)
        let tFull_S : TLS13FullTranscript G R Aux Sig K := ⟨tFin_S, fin⟩
        let (flightC, st₂) ← M.phase2 st₁ ⟨sh, S.serverEE, S.serverCert, sig, fin⟩
        pure (tls13MkMatchedOpt S (a, tCV_S, tFull_S, flightC, st₂))) := by
    funext a
    simp only [tls13RunMatchedInputArgs, TLS13Scheme.tls13RunMatchedInput, tls13MkMatchedOpt]
    refine congrArg (Bind.bind _) (funext fun p₁ => ?_)
    split_ifs
    · rfl
    · refine congrArg (Bind.bind _) (funext fun sig =>
        congrArg (Bind.bind _) (funext fun p₂ => ?_))
      split_ifs <;> rfl
  rw [heq]
  realize_ppt

private theorem isPPTOn_tls13RunMatchedStage_env
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    {Env : Type} (encEnv : Env ↪ List Bool)
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl))
    (cont : Env → TLS13Scheme.TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment)
    (hCont : IsPPTOn (encProd encEnv ctx.encMI) encBool (fun (e, inp) => cont e inp)) :
    IsPPTOn (encProd encEnv (encStage ctx)) encBool
      (fun (e, a) => S.tls13RunMatchedStage M (cont e)
        a.pk a.sk a.rC a.rS a.shareC a.shareS a.fk a.dHS) := by
  have := isPPTOn_tls13RunMatchedInput ctx M hP1 hP2
  have heq : (fun (e, a) => S.tls13RunMatchedStage M (cont e)
        a.pk a.sk a.rC a.rS a.shareC a.shareS a.fk a.dHS) =
      (fun (e, a) => do
        match ← tls13RunMatchedInputArgs S M a with
        | none => return false
        | some inp => cont e inp) := rfl
  rw [heq]
  realize_ppt

private theorem isPPTOn_tls13RunMatchedStage
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl))
    (cont : TLS13Scheme.TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment)
    (hCont : IsPPTOn ctx.encMI encBool cont) :
    IsPPTOn (encStage ctx) encBool
      (fun a => S.tls13RunMatchedStage M cont
        a.pk a.sk a.rC a.rS a.shareC a.shareS a.fk a.dHS) := by
  have hEnv := isPPTOn_tls13RunMatchedStage_env ctx encUnit M hP1 hP2 (fun _ => cont)
    (by realize_ppt)
  realize_ppt

/-- **Strict-PPT certificate for `tls13ToDDH`**. -/
theorem isPPTOn_tls13ToDDH
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl))
    (cont : TLS13Scheme.TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment)
    (hCont : IsPPTOn ctx.encMI encBool cont) :
    IsPPTOn (encDDHTriple ctx.encG) encBool
      (fun (X, Y, Z) => S.tls13ToDDH M cont X Y Z) := by
  have := ctx.hSigKeyGen
  have := ctx.hUnifR
  have := ctx.hExtractDH
  have := ctx.hHsHash
  have := ctx.hExpand
  have hStage := isPPTOn_tls13RunMatchedStage ctx M hP1 hP2 cont hCont
  have heq : (fun (X, Y, Z) => S.tls13ToDDH M cont X Y Z) = (fun (X, Y, Z) => do
      let (pk, sk) ← S.sigKeyGen
      let rC ← $ᵗ R
      let rS ← $ᵗ R
      let hs := S.extractDH S.derivedEarly Z
      let thHs := S.hsHash ⟨rC, X⟩ ⟨rS, Y⟩
      let sHTS := S.expand hs .sHsTraffic thHs
      let a : TLS13StageArgs G R K PK SK :=
        ⟨pk, sk, rC, rS, X, Y, S.expand sHTS .finished S.emptyHash,
          S.expand hs .derived S.emptyHash⟩
      S.tls13RunMatchedStage M cont a.pk a.sk a.rC a.rS a.shareC a.shareS a.fk a.dHS) := rfl
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `tls13ToHsExtractKDF`**. -/
theorem isPPTOn_tls13ToHsExtractKDF
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl))
    (cont : TLS13Scheme.TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment)
    (hCont : IsPPTOn ctx.encMI encBool cont) :
    IsPPTOn ctx.encK encBool (S.tls13ToHsExtractKDF M cont) := by
  have := ctx.hSigKeyGen
  have := ctx.hUnifExp
  have := ctx.hUnifR
  have := computable_tls13Smul ctx
  have := ctx.hHsHash
  have := ctx.hExpand
  have hStage := isPPTOn_tls13RunMatchedStage ctx M hP1 hP2 cont hCont
  have heq : S.tls13ToHsExtractKDF M cont = (fun hs => do
      let (pk, sk) ← S.sigKeyGen
      let x ← $ᵗ ZMod q
      let y ← $ᵗ ZMod q
      let rC ← $ᵗ R
      let rS ← $ᵗ R
      let X := x • S.g
      let Y := y • S.g
      let thHs := S.hsHash ⟨rC, X⟩ ⟨rS, Y⟩
      let sHTS := S.expand hs .sHsTraffic thHs
      let a : TLS13StageArgs G R K PK SK :=
        ⟨pk, sk, rC, rS, X, Y, S.expand sHTS .finished S.emptyHash,
          S.expand hs .derived S.emptyHash⟩
      S.tls13RunMatchedStage M cont a.pk a.sk a.rC a.rS a.shareC a.shareS a.fk a.dHS) := rfl
  rw [heq]
  realize_ppt

/-- **Strict oracle-PPT certificate for `tls13ToHsExpandPRF`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_tls13ToHsExpandPRF
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl))
    (cont : TLS13Scheme.TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment)
    (hCont : IsPPTOn ctx.encMI encBool cont)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (TLS13Label × D) fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery
      (encProd encTLS13Label ctx.encD) (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK) (S.tls13ToHsExpandPRF M cont)) := by
  have := ctx.hSigKeyGen
  have := ctx.hUnifExp
  have := ctx.hUnifR
  have := computable_tls13Smul ctx
  have := ctx.hHsHash
  have := ctx.hExpand
  have := isOraclePPTOn_queryWord_const c hEncQ hDecK maxReply
  have hStage := isPPTOn_tls13RunMatchedStage ctx M hP1 hP2 cont hCont
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.tls13ToHsExpandPRF M cont)) = (fun _ => do
      let (pk, sk) ← ProbOracleComp.sample S.sigKeyGen
      let x ← ProbOracleComp.sample ($ᵗ ZMod q)
      let y ← ProbOracleComp.sample ($ᵗ ZMod q)
      let rC ← ProbOracleComp.sample ($ᵗ R)
      let rS ← ProbOracleComp.sample ($ᵗ R)
      let X := x • S.g
      let Y := y • S.g
      let thHs := S.hsHash ⟨rC, X⟩ ⟨rS, Y⟩
      let sHTS ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.sHsTraffic, thHs)
      let dHS ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.derived, S.emptyHash)
      let a : TLS13StageArgs G R K PK SK :=
        ⟨pk, sk, rC, rS, X, Y, S.expand sHTS .finished S.emptyHash, dHS⟩
      ProbOracleComp.sample (S.tls13RunMatchedStage M cont
        a.pk a.sk a.rC a.rS a.shareC a.shareS a.fk a.dHS)) := by
    funext _
    simp only [TLS13Scheme.tls13ToHsExpandPRF, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, OracleCodec.toWord_query]
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `tls13FSToMsExtractKDF`**. -/
theorem isPPTOn_tls13FSToMsExtractKDF
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux] [DecidableEq K]
    (A : TLS13Scheme.TLS13FSAdversary G R Aux Sig K PK SK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => A.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => A.phase2 st₁ fl))
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool (fun (st₂, sk, out) => A.phase3 st₂ sk out)) :
    IsPPTOn ctx.encK encBool (S.tls13FSToMsExtractKDF A) := by
  have := ctx.hSigKeyGen
  have := ctx.hUnifExp
  have := ctx.hUnifR
  have := ctx.hUnifK
  have := computable_tls13Smul ctx
  have := ctx.hExpand
  have := ctx.hFinHash
  have := ctx.hApHash
  have := ctx.hMac
  let cont : K → TLS13Scheme.TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment :=
    fun ms inp =>
      if inp.sigValid && decide (inp.clientTranscript.finished =
          S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)) then
        let thAp := S.apHash inp.clientTranscript
        A.phase3 inp.state inp.sk
          (some (S.expand ms .cApTraffic thAp, S.expand ms .sApTraffic thAp))
      else
        A.phase3 inp.state inp.sk none
  have hCont : IsPPTOn (encProd ctx.encK ctx.encMI) encBool (fun (ms, inp) => cont ms inp) := by
    dsimp only [cont]
    realize_ppt
  have hStage := isPPTOn_tls13RunMatchedStage_env ctx ctx.encK A.toTLS13Mitm hP1 hP2 cont hCont
  have heq : S.tls13FSToMsExtractKDF A = (fun ms => do
      let (pk, sk) ← S.sigKeyGen
      let x ← $ᵗ ZMod q
      let y ← $ᵗ ZMod q
      let rC ← $ᵗ R
      let rS ← $ᵗ R
      let sHTS ← $ᵗ K
      let a : TLS13StageArgs G R K PK SK :=
        ⟨pk, sk, rC, rS, x • S.g, y • S.g, S.expand sHTS .finished S.emptyHash, S.earlySecret⟩
      S.tls13RunMatchedStage A.toTLS13Mitm (cont ms)
        a.pk a.sk a.rC a.rS a.shareC a.shareS a.fk a.dHS) := rfl
  rw [heq]
  realize_ppt

/-- **Strict oracle-PPT certificate for `tls13FSToApExpandPRF`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_tls13FSToApExpandPRF
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux] [DecidableEq K]
    (A : TLS13Scheme.TLS13FSAdversary G R Aux Sig K PK SK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => A.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => A.phase2 st₁ fl))
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool (fun (st₂, sk, out) => A.phase3 st₂ sk out))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (TLS13Label × D) fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery
      (encProd encTLS13Label ctx.encD) (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK) (S.tls13FSToApExpandPRF A)) := by
  have := ctx.hSigKeyGen
  have := ctx.hUnifExp
  have := ctx.hUnifR
  have := ctx.hUnifK
  have := computable_tls13Smul ctx
  have := ctx.hExpand
  have := ctx.hFinHash
  have := ctx.hApHash
  have := ctx.hMac
  have := isOraclePPTOn_queryWord_const c hEncQ hDecK maxReply
  have := isPPTOn_tls13RunMatchedInput ctx A.toTLS13Mitm hP1 hP2
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.tls13FSToApExpandPRF A)) = (fun _ => do
      let (pk, sk) ← ProbOracleComp.sample S.sigKeyGen
      let x ← ProbOracleComp.sample ($ᵗ ZMod q)
      let y ← ProbOracleComp.sample ($ᵗ ZMod q)
      let rC ← ProbOracleComp.sample ($ᵗ R)
      let rS ← ProbOracleComp.sample ($ᵗ R)
      let sHTS ← ProbOracleComp.sample ($ᵗ K)
      let a : TLS13StageArgs G R K PK SK :=
        ⟨pk, sk, rC, rS, x • S.g, y • S.g, S.expand sHTS .finished S.emptyHash, S.earlySecret⟩
      match ← ProbOracleComp.sample (tls13RunMatchedInputArgs S A.toTLS13Mitm a) with
      | none => return false
      | some inp =>
        if inp.sigValid && decide (inp.clientTranscript.finished =
            S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)) then
          let thAp := S.apHash inp.clientTranscript
          let kc ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.cApTraffic, thAp)
          let ks ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.sApTraffic, thAp)
          ProbOracleComp.sample (A.phase3 inp.state inp.sk (some (kc, ks)))
        else
          ProbOracleComp.sample (A.phase3 inp.state inp.sk none)) := by
    funext _
    simp only [TLS13Scheme.tls13FSToApExpandPRF, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample]
    refine congrArg (Bind.bind _) (funext fun _ =>
      congrArg (Bind.bind _) (funext fun _ =>
        congrArg (Bind.bind _) (funext fun _ =>
          congrArg (Bind.bind _) (funext fun _ =>
            congrArg (Bind.bind _) (funext fun _ =>
              congrArg (Bind.bind _) (funext fun _ =>
                congrArg (Bind.bind _) (funext fun inp => ?_)))))))
    cases inp with
    | none => rfl
    | some inp =>
      simp only [apply_ite (c.toWord _ _), OracleCodec.toWord_bind, OracleCodec.toWord_query,
        OracleCodec.toWord_sample]
  rw [heq]
  realize_ppt

/-- **Strict oracle-PPT certificate for `tls13ToSigForger`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_tls13ToSigForger
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (List Byte) fun _ => Sig)
    (hEncQ : ComputableInPolyTime c.encodeQuery encByteList (encProd opEncoding encBits))
    (decSig : List Bool → Sig)
    (hDecSig : ComputableInPolyTime decSig encBits ctx.encSig) (maxReply : ℕ) :
    IsOraclePPTOn ctx.encPK (encProd encByteList ctx.encSig) (fun pk =>
      c.toWord (fun _ => maxReply) (fun _ => decSig) (S.tls13ToSigForger M pk)) := by
  have := ctx.hUnifExp
  have := ctx.hUnifR
  have := computable_tls13Smul ctx
  have := ctx.hSmul2
  have := ctx.hExtractDH
  have := ctx.hHsHash
  have := ctx.hExpand
  have := ctx.hCVSignMsg
  have := ctx.hFinHash
  have := ctx.hMac
  have := isOraclePPTOn_queryWord_const c hEncQ hDecSig maxReply
  have heq : (fun pk : PK =>
        c.toWord (fun _ => maxReply) (fun _ => decSig) (S.tls13ToSigForger M pk)) =
      (fun pk => do
        let x ← ProbOracleComp.sample ($ᵗ ZMod q)
        let y ← ProbOracleComp.sample ($ᵗ ZMod q)
        let rC ← ProbOracleComp.sample ($ᵗ R)
        let rS ← ProbOracleComp.sample ($ᵗ R)
        let ch := S.clientInit rC x
        let (ch', st₁) ← ProbOracleComp.sample (M.phase1 pk ch)
        let sh : TLS13ServerHello G R := ⟨rS, y • S.g⟩
        let tCV_S : TLS13CVTranscript G R Aux := ⟨ch', sh, S.serverEE, S.serverCert⟩
        let sig ← c.queryWord (fun _ => maxReply) (fun _ => decSig) (S.cvSignMsg tCV_S)
        let tFin_S : TLS13FinTranscript G R Aux Sig := ⟨tCV_S, sig⟩
        let hs := S.extractDH S.derivedEarly (y • ch'.ephemeralShare)
        let sHTS := S.expand hs .sHsTraffic (S.hsHash ch' sh)
        let fk := S.expand sHTS .finished S.emptyHash
        let fin := S.mac fk (S.finHash tFin_S)
        let flightS : TLS13ServerFlight G R Aux Sig K := ⟨sh, S.serverEE, S.serverCert, sig, fin⟩
        let (flightC, _) ← ProbOracleComp.sample (M.phase2 st₁ flightS)
        let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
        return (S.cvSignMsg tCV_C, flightC.certVerify)) := by
    funext pk
    simp only [TLS13Scheme.tls13ToSigForger, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, OracleCodec.toWord_query, OracleCodec.toWord_pure]
  rw [heq]
  unfold TLS13Scheme.clientInit
  realize_ppt

private noncomputable def serverRespondPair (S : TLS13Scheme G q R Aux K D PK SK Sig)
    (sk : SK) (rS : R) (y : ZMod q) (ch' : TLS13ClientHello G R) :
    ProbComp (TLS13ServerFlight G R Aux Sig K × TLS13FullTranscript G R Aux Sig K) := do
  let sh : TLS13ServerHello G R := ⟨rS, y • S.g⟩
  let tCV : TLS13CVTranscript G R Aux := ⟨ch', sh, S.serverEE, S.serverCert⟩
  let sig ← S.sigSign sk (S.cvSignMsg tCV)
  let tFin : TLS13FinTranscript G R Aux Sig := ⟨tCV, sig⟩
  let hs := S.extractDH S.derivedEarly (y • ch'.ephemeralShare)
  let sHTS := S.expand hs .sHsTraffic (S.hsHash ch' sh)
  let fk := S.expand sHTS .finished S.emptyHash
  let fin := S.mac fk (S.finHash tFin)
  return (⟨sh, S.serverEE, S.serverCert, sig, fin⟩, ⟨tFin, fin⟩)

private theorem isPPTOn_serverRespondPair :
    IsPPTOn (encProd ctx.encSK (encProd ctx.encR (encProd ctx.encExp ctx.encCH)))
      (encProd ctx.encFl
        (encTLS13FullTranscript ctx.encG ctx.encR ctx.encAux ctx.encSig ctx.encK))
      (fun (sk, rS, y, ch') => serverRespondPair S sk rS y ch') := by
  have := computable_tls13Smul ctx
  have := ctx.hSmul2
  have := ctx.hExtractDH
  have := ctx.hHsHash
  have := ctx.hExpand
  have := ctx.hCVSignMsg
  have := ctx.hFinHash
  have := ctx.hMac
  have := ctx.hSigSign
  unfold serverRespondPair
  realize_ppt

/-- **Strict-PPT certificate for `tls13ToCVCRHF`**. -/
theorem isPPTOn_tls13ToCVCRHF
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn encUnit (encProd encByteList encByteList)
      (fun _ => S.tls13ToCVCRHF M) := by
  have := ctx.hSigKeyGen
  have := ctx.hUnifExp
  have := ctx.hUnifR
  have := computable_tls13Smul ctx
  have := ctx.hEncodeCV
  have := isPPTOn_serverRespondPair ctx
  have hProg : IsPPTOn encUnit (encProd encByteList encByteList) (fun _ => do
      let (pk, sk) ← S.sigKeyGen
      let x ← $ᵗ ZMod q
      let y ← $ᵗ ZMod q
      let rC ← $ᵗ R
      let rS ← $ᵗ R
      let ch : TLS13ClientHello G R := ⟨rC, x • S.g⟩
      let (ch', st₁) ← M.phase1 pk ch
      let (flightS, tS) ← serverRespondPair S sk rS y ch'
      let (flightC, _) ← M.phase2 st₁ flightS
      let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
      return (S.wire.encodeCVTranscript tCV_C, S.wire.encodeCVTranscript tS.fin.cv)) := by
    realize_ppt
  refine hProg.congr fun _ => ?_
  simp only [TLS13Scheme.tls13ToCVCRHF, TLS13Scheme.serverRespond, TLS13Scheme.clientInit,
    TLS13Scheme.deriveKeySchedule, serverRespondPair, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]

/-- **Strict-PPT certificate for `tls13ToBindCRHF`**. -/
theorem isPPTOn_tls13ToBindCRHF
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn encUnit (encProd encByteList encByteList)
      (fun _ => S.tls13ToBindCRHF M) := by
  have := ctx.hSigKeyGen
  have := ctx.hUnifExp
  have := ctx.hUnifR
  have := computable_tls13Smul ctx
  have := ctx.hEncodeCV
  have := ctx.hEncodeFin
  have := isPPTOn_serverRespondPair ctx
  have hProg : IsPPTOn encUnit (encProd encByteList encByteList) (fun _ => do
      let (pk, sk) ← S.sigKeyGen
      let x ← $ᵗ ZMod q
      let y ← $ᵗ ZMod q
      let rC ← $ᵗ R
      let rS ← $ᵗ R
      let ch : TLS13ClientHello G R := ⟨rC, x • S.g⟩
      let (ch', st₁) ← M.phase1 pk ch
      let (flightS, tS) ← serverRespondPair S sk rS y ch'
      let (flightC, _) ← M.phase2 st₁ flightS
      let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
      let tFin_C : TLS13FinTranscript G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
      if tCV_C ≠ tS.fin.cv then
        return (S.wire.encodeCVTranscript tCV_C, S.wire.encodeCVTranscript tS.fin.cv)
      else
        return (S.wire.encodeFinTranscript tFin_C, S.wire.encodeFinTranscript tS.fin)) := by
    realize_ppt
  refine hProg.congr fun _ => ?_
  simp only [TLS13Scheme.tls13ToBindCRHF, TLS13Scheme.serverRespond, TLS13Scheme.clientInit,
    TLS13Scheme.deriveKeySchedule, serverRespondPair, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  congr!

/-- **Strict-PPT certificate for `tls13BindToFkKDF`**. -/
theorem isPPTOn_tls13BindToFkKDF
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux] [DecidableEq K] [DecidableEq D]
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn ctx.encK encBool (S.tls13BindToFkKDF M) := by
  have := ctx.hSigKeyGen
  have := ctx.hUnifExp
  have := ctx.hUnifR
  have := computable_tls13Smul ctx
  have hStage := isPPTOn_tls13RunMatchedStage ctx M hP1 hP2 S.tls13BindCont
    (isPPTOn_tls13BindCont ctx)
  have heq : S.tls13BindToFkKDF M = (fun fk => do
      let (pk, sk) ← S.sigKeyGen
      let x ← $ᵗ ZMod q
      let y ← $ᵗ ZMod q
      let rC ← $ᵗ R
      let rS ← $ᵗ R
      let a : TLS13StageArgs G R K PK SK :=
        ⟨pk, sk, rC, rS, x • S.g, y • S.g, fk, S.earlySecret⟩
      S.tls13RunMatchedStage M S.tls13BindCont
        a.pk a.sk a.rC a.rS a.shareC a.shareS a.fk a.dHS) := rfl
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `tls13BindToMACChoose`**. -/
theorem isPPTOn_tls13BindToMACChoose
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch)) :
    IsPPTOn encUnit (encProd ctx.encD ctx.encMS) (fun _ => S.tls13BindToMACChoose M) := by
  have := ctx.hSigKeyGen
  have := ctx.hUnifExp
  have := ctx.hUnifR
  have := computable_tls13Smul ctx
  have := ctx.hCVSignMsg
  have := ctx.hFinHash
  have := ctx.hSigSign
  unfold TLS13Scheme.tls13BindToMACChoose
  realize_ppt

/-- **Strict-PPT certificate for `tls13BindToMACGuess`**. -/
theorem isPPTOn_tls13BindToMACGuess
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn (encProd ctx.encMS ctx.encK) (encProd ctx.encD ctx.encK)
      (fun (st, tag) => S.tls13BindToMACGuess M st tag) := by
  have := ctx.hFinHash
  unfold TLS13Scheme.tls13BindToMACGuess
  realize_ppt

end TLS13Certs

/-! ### 3. Fixed-parameter `Noise_XX` PPT reduction certificates -/

/-- Fixed-parameter encoding and primitive-PPT context for a `NoiseXXScheme`. -/
structure NoiseXXEncCtx {G K D CTStatic CTEmpty : Type} {q : ℕ} [NeZero q]
    [AddCommGroup G] [Module (ZMod q) G] [Fintype K] [Nonempty K]
    (S : NoiseXXScheme G q K D CTStatic CTEmpty) (St₁ : Type) where
  /-- Encoding of group elements. -/
  encG : G ↪ List Bool
  /-- Encoding of scalars in `ZMod q`. -/
  encExp : ZMod q ↪ List Bool
  /-- Encoding of symmetric keys. -/
  encK : K ↪ List Bool
  /-- Encoding of handshake digests. -/
  encD : D ↪ List Bool
  /-- Encoding of encrypted static-key ciphertexts. -/
  encS : CTStatic ↪ List Bool
  /-- Encoding of encrypted empty-payload ciphertexts. -/
  encE : CTEmpty ↪ List Bool
  /-- Encoding of KCI adversary phase-1 state. -/
  encSt₁ : St₁ ↪ List Bool
  /-- Strict-PPT uniform scalar sampler. -/
  hUnifExp : IsPPTOn encUnit encExp (fun _ => ProbComp.uniform (ZMod q))
  /-- Strict-PPT uniform key sampler. -/
  hUnifK : IsPPTOn encUnit encK (fun _ => ProbComp.uniform K)
  /-- Poly-time arbitrary scalar multiplication `(y, X) ↦ y • X`. -/
  hSmul2 : ComputableInPolyTime (fun p : ZMod q × G => p.1 • p.2) (encProd encExp encG) encG
  /-- Poly-time `hkdf2`. -/
  hHkdf2 : ComputableInPolyTime (fun p : K × G => S.hkdf2 p.1 p.2)
    (encProd encK encG) (encProd encK encK)
  /-- Poly-time `splitOp`. -/
  hSplitOp : ComputableInPolyTime S.splitOp encK (encProd encK encK)
  /-- Poly-time `mixHashOp` on encoded group elements. -/
  hMixHashG : ComputableInPolyTime (fun p : D × G => S.mixHashOp p.1 (S.encodeGroup p.2))
    (encProd encD encG) encD
  /-- Poly-time `mixHashOp` on encoded static ciphertexts. -/
  hMixHashS : ComputableInPolyTime (fun p : D × CTStatic => S.mixHashOp p.1 (S.encodeCTStatic p.2))
    (encProd encD encS) encD
  /-- Poly-time `mixHashOp` on encoded empty-payload ciphertexts. -/
  hMixHashE : ComputableInPolyTime (fun p : D × CTEmpty => S.mixHashOp p.1 (S.encodeCTEmpty p.2))
    (encProd encD encE) encD
  /-- Poly-time `aeadStatic.encrypt`. -/
  hEncStatic : ComputableInPolyTime (fun (k, n, ad, pt) => S.aeadStatic.encrypt k n ad pt)
    (encAEADNonceIn encK encD encG) encS
  /-- Poly-time `aeadStatic.decrypt`. -/
  hDecStatic : ComputableInPolyTime (fun (k, n, ad, ct) => S.aeadStatic.decrypt k n ad ct)
    (encAEADNonceIn encK encD encS) (encOption encG)
  /-- Poly-time `aeadEmpty.encrypt` on `()`. -/
  hEncEmpty : ComputableInPolyTime (fun (k, n, ad) => S.aeadEmpty.encrypt k n ad ())
    (encProd encK (encProd encNat encD)) encE
  /-- Poly-time `aeadEmpty.decrypt.isSome`. -/
  hDecEmpty : ComputableInPolyTime (fun (k, n, ad, ct) => (S.aeadEmpty.decrypt k n ad ct).isSome)
    (encAEADNonceIn encK encD encE) encBool

section NoiseXXCerts

variable {G K D CTStatic CTEmpty St₁ : Type}

private enc_structure encNoiseSymmetricState
    (encK : K ↪ List Bool) (encD : D ↪ List Bool) :
    NoiseSymmetricState K D where
  chainingKey : encK, handshakeHash : encD

variable {q : ℕ} [NeZero q]
  [AddCommGroup G] [Module (ZMod q) G] [Fintype K] [Nonempty K]
  {S : NoiseXXScheme G q K D CTStatic CTEmpty} (ctx : NoiseXXEncCtx S St₁)

/-- Forward-secrecy view encoding shorthand for `ctx`. -/
abbrev NoiseXXEncCtx.encFS :=
  encNoiseXXFSView ctx.encExp ctx.encG ctx.encK ctx.encD ctx.encS ctx.encE
private abbrev encTr := encNoiseXXTranscript ctx.encG ctx.encS ctx.encE
/-- Noise message-2 encoding shorthand for `ctx`. -/
abbrev NoiseXXEncCtx.encM2 := encNoiseXXMsg2 ctx.encG ctx.encS ctx.encE
/-- Noise message-3 encoding shorthand for `ctx`. -/
abbrev NoiseXXEncCtx.encM3 := encNoiseXXMsg3 ctx.encS ctx.encE

private theorem computable_noiseSmul :
    ComputableInPolyTime (fun x : ZMod q => x • S.g) ctx.encExp ctx.encG := by
  have := ctx.hSmul2
  realize_ppt

private theorem isPPTOn_noiseUnifKK :
    IsPPTOn encUnit (encProd ctx.encK ctx.encK) (fun _ => ProbComp.uniform (K × K)) := by
  have hPair : IsPPTOn encUnit (encProd ctx.encK ctx.encK) (fun _ => do
      let a ← $ᵗ K
      let b ← $ᵗ K
      return (a, b)) := by
    have := ctx.hUnifK
    realize_ppt
  refine hPair.congr fun _ => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
  rw [← PMF.uniformOfFintype_prod]
  simp only [← _root_.PMF.bind_pure_comp, Function.comp_def]

private def noisePrefix (S : NoiseXXScheme G q K D CTStatic CTEmpty)
    (sR : ZMod q) (eIPub eRPub : G) (kEE : K) : CTStatic × D :=
  let h₁ := S.mixHashOp S.initHash (S.encodeGroup eIPub)
  let h₂ := S.mixHashOp h₁ (S.encodeGroup eRPub)
  let ctSR := S.aeadStatic.encrypt kEE 0 h₂ (sR • S.g)
  let h₄ := S.mixHashOp h₂ (S.encodeCTStatic ctSR)
  (ctSR, h₄)

private def noiseMid (S : NoiseXXScheme G q K D CTStatic CTEmpty)
    (sI : ZMod q) (h₄ : D) (kES : K) : CTEmpty × CTStatic × D :=
  let ctP₂ := S.aeadEmpty.encrypt kES 0 h₄ ()
  let h₆ := S.mixHashOp h₄ (S.encodeCTEmpty ctP₂)
  let ctSI := S.aeadStatic.encrypt kES 1 h₆ (sI • S.g)
  let h₇ := S.mixHashOp h₆ (S.encodeCTStatic ctSI)
  (ctP₂, ctSI, h₇)

private def noiseTail (S : NoiseXXScheme G q K D CTStatic CTEmpty)
    (h₇ : D) (ckSE kSE : K) : CTEmpty × D × K × K :=
  let ctP₃ := S.aeadEmpty.encrypt kSE 0 h₇ ()
  let h₉ := S.mixHashOp h₇ (S.encodeCTEmpty ctP₃)
  (ctP₃, h₉, S.splitOp ckSE)

private theorem computable_noisePrefix :
    ComputableInPolyTime
      (fun (sR, eIPub, eRPub, kEE) => noisePrefix S sR eIPub eRPub kEE)
      (encProd ctx.encExp (encProd ctx.encG (encProd ctx.encG ctx.encK)))
      (encProd ctx.encS ctx.encD) := by
  have := computable_noiseSmul ctx
  have := ctx.hMixHashG
  have := ctx.hMixHashS
  have := ctx.hEncStatic
  unfold noisePrefix
  realize_ppt

private theorem computable_noiseMid :
    ComputableInPolyTime
      (fun (sI, h₄, kES) => noiseMid S sI h₄ kES)
      (encProd ctx.encExp (encProd ctx.encD ctx.encK))
      (encProd ctx.encE (encProd ctx.encS ctx.encD)) := by
  have := computable_noiseSmul ctx
  have := ctx.hMixHashS
  have := ctx.hMixHashE
  have := ctx.hEncStatic
  have := ctx.hEncEmpty
  unfold noiseMid
  realize_ppt

private theorem computable_noiseTail :
    ComputableInPolyTime
      (fun (h₇, ckSE, kSE) => noiseTail S h₇ ckSE kSE)
      (encProd ctx.encD (encProd ctx.encK ctx.encK))
      (encProd ctx.encE (encProd ctx.encD (encProd ctx.encK ctx.encK))) := by
  have := ctx.hSplitOp
  have := ctx.hMixHashE
  have := ctx.hEncEmpty
  unfold noiseTail
  realize_ppt

private theorem computable_noiseMid_snd :
    ComputableInPolyTime
      (fun (sI, h₄, kES) => (noiseMid S sI h₄ kES).2)
      (encProd ctx.encExp (encProd ctx.encD ctx.encK))
      (encProd ctx.encS ctx.encD) := by
  have := computable_noiseMid ctx
  realize_ppt

private theorem computable_noiseTail_snd :
    ComputableInPolyTime
      (fun (h₇, ckSE, kSE) => (noiseTail S h₇ ckSE kSE).2)
      (encProd ctx.encD (encProd ctx.encK ctx.encK))
      (encProd ctx.encD (encProd ctx.encK ctx.encK)) := by
  have := computable_noiseTail ctx
  realize_ppt

private theorem computable_buildFromEE :
    ComputableInPolyTime
      (fun (sI, sR, eIPub, eRPub, ckEE, kEE) =>
        S.buildFromEE sI sR eIPub eRPub ckEE kEE)
      (encProd ctx.encExp (encProd ctx.encExp
        (encProd ctx.encG (encProd ctx.encG (encProd ctx.encK ctx.encK)))))
      (encProd (encTr ctx) (encProd ctx.encD (encProd ctx.encK ctx.encK))) := by
  have := ctx.hSmul2
  have := ctx.hHkdf2
  have := computable_noisePrefix ctx
  have := computable_noiseMid ctx
  have := computable_noiseMid_snd ctx
  have := computable_noiseTail ctx
  have := computable_noiseTail_snd ctx
  have heq : (fun (sI, sR, eIPub, eRPub, ckEE, kEE) =>
        S.buildFromEE sI sR eIPub eRPub ckEE kEE) =
      (fun (sI, sR, eIPub, eRPub, ckEE, kEE) =>
        let (ctSR, h₄) := noisePrefix S sR eIPub eRPub kEE
        let (ckES, kES) := S.hkdf2 ckEE (sR • eIPub)
        let (ctP₂, ctSI, h₇) := noiseMid S sI h₄ kES
        let (ckSE, kSE) := S.hkdf2 ckES (sI • eRPub)
        let (ctP₃, h₉, keys) := noiseTail S h₇ ckSE kSE
        (⟨⟨eIPub⟩, ⟨eRPub, ctSR, ctP₂⟩, ⟨ctSI, ctP₃⟩⟩, h₉, keys)) := rfl
  rw [heq]
  realize_ppt

private theorem computable_buildFromEE_snd :
    ComputableInPolyTime
      (fun (sI, sR, eIPub, eRPub, ckEE, kEE) =>
        (S.buildFromEE sI sR eIPub eRPub ckEE kEE).2)
      (encProd ctx.encExp (encProd ctx.encExp
        (encProd ctx.encG (encProd ctx.encG (encProd ctx.encK ctx.encK)))))
      (encProd ctx.encD (encProd ctx.encK ctx.encK)) := by
  have := computable_buildFromEE ctx
  realize_ppt

private theorem computable_buildFromES :
    ComputableInPolyTime
      (fun (sI, sR, eIPub, eRPub, kEE, ckES, kES) =>
        S.buildFromES sI sR eIPub eRPub kEE ckES kES)
      (encProd ctx.encExp (encProd ctx.encExp
        (encProd ctx.encG (encProd ctx.encG (encProd ctx.encK (encProd ctx.encK ctx.encK))))))
      (encProd (encTr ctx) (encProd ctx.encD (encProd ctx.encK ctx.encK))) := by
  have := ctx.hSmul2
  have := ctx.hHkdf2
  have := computable_noisePrefix ctx
  have := computable_noiseMid ctx
  have := computable_noiseMid_snd ctx
  have := computable_noiseTail ctx
  have := computable_noiseTail_snd ctx
  have heq : (fun (sI, sR, eIPub, eRPub, kEE, ckES, kES) =>
        S.buildFromES sI sR eIPub eRPub kEE ckES kES) =
      (fun (sI, sR, eIPub, eRPub, kEE, ckES, kES) =>
        let (ctSR, h₄) := noisePrefix S sR eIPub eRPub kEE
        let (ctP₂, ctSI, h₇) := noiseMid S sI h₄ kES
        let (ckSE, kSE) := S.hkdf2 ckES (sI • eRPub)
        let (ctP₃, h₉, keys) := noiseTail S h₇ ckSE kSE
        (⟨⟨eIPub⟩, ⟨eRPub, ctSR, ctP₂⟩, ⟨ctSI, ctP₃⟩⟩, h₉, keys)) := rfl
  rw [heq]
  realize_ppt

private theorem computable_buildFromSE :
    ComputableInPolyTime
      (fun (sI, sR, eIPub, eRPub, kEE, kES, ckSE, kSE) =>
        S.buildFromSE sI sR eIPub eRPub kEE kES ckSE kSE)
      (encProd ctx.encExp (encProd ctx.encExp
        (encProd ctx.encG (encProd ctx.encG
          (encProd ctx.encK (encProd ctx.encK (encProd ctx.encK ctx.encK)))))))
      (encProd (encTr ctx) (encProd ctx.encD (encProd ctx.encK ctx.encK))) := by
  have := computable_noisePrefix ctx
  have := computable_noiseMid ctx
  have := computable_noiseMid_snd ctx
  have := computable_noiseTail ctx
  have := computable_noiseTail_snd ctx
  have heq : (fun (sI, sR, eIPub, eRPub, kEE, kES, ckSE, kSE) =>
        S.buildFromSE sI sR eIPub eRPub kEE kES ckSE kSE) =
      (fun (sI, sR, eIPub, eRPub, kEE, kES, ckSE, kSE) =>
        let (ctSR, h₄) := noisePrefix S sR eIPub eRPub kEE
        let (ctP₂, ctSI, h₇) := noiseMid S sI h₄ kES
        let (ctP₃, h₉, keys) := noiseTail S h₇ ckSE kSE
        (⟨⟨eIPub⟩, ⟨eRPub, ctSR, ctP₂⟩, ⟨ctSI, ctP₃⟩⟩, h₉, keys)) := rfl
  rw [heq]
  realize_ppt

private theorem computable_resp1FromScalar :
    ComputableInPolyTime
      (fun (sR, eA, eRPub) => S.resp1FromScalar sR eA eRPub)
      (encProd ctx.encExp (encProd ctx.encExp ctx.encG))
      (encProd ctx.encM2 (encProd (encNoiseSymmetricState ctx.encK ctx.encD) ctx.encK)) := by
  have := computable_noiseSmul ctx
  have := ctx.hSmul2
  have := ctx.hHkdf2
  have := ctx.hMixHashG
  have := ctx.hMixHashS
  have := ctx.hMixHashE
  have := ctx.hEncStatic
  have := ctx.hEncEmpty
  unfold NoiseXXScheme.resp1FromScalar NoiseXXScheme.mixKey NoiseXXScheme.mixHash
    NoiseXXScheme.initState
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `noiseXXFSToDDH`**. -/
theorem isPPTOn_noiseXXFSToDDH
    (A : NoiseXXScheme.NoiseXXFSAdversary G q K D CTStatic CTEmpty)
    (hA : IsPPTOn ctx.encFS encBool A) :
    IsPPTOn (encDDHTriple ctx.encG) encBool
      (fun (X, Y, Z) => S.noiseXXFSToDDH A X Y Z) := by
  have := ctx.hUnifExp
  have := ctx.hHkdf2
  have := computable_buildFromEE ctx
  have := computable_buildFromEE_snd ctx
  unfold NoiseXXScheme.noiseXXFSToDDH
  realize_ppt

/-- **Strict-PPT certificate for `noiseXXFSToEeKDF`**. -/
theorem isPPTOn_noiseXXFSToEeKDF
    (A : NoiseXXScheme.NoiseXXFSAdversary G q K D CTStatic CTEmpty)
    (hA : IsPPTOn ctx.encFS encBool A) :
    IsPPTOn (encProd ctx.encK ctx.encK) encBool (S.noiseXXFSToEeKDF A) := by
  have := ctx.hUnifExp
  have := computable_noiseSmul ctx
  have := computable_buildFromEE ctx
  unfold NoiseXXScheme.noiseXXFSToEeKDF
  realize_ppt

/-- **Strict oracle-PPT certificate for `noiseXXFSToEsPRF`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_noiseXXFSToEsPRF
    (A : NoiseXXScheme.NoiseXXFSAdversary G q K D CTStatic CTEmpty)
    (hA : IsPPTOn ctx.encFS encBool A)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op G fun _ => K × K)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encG (encProd opEncoding encBits))
    (decKK : List Bool → K × K)
    (hDecKK : ComputableInPolyTime decKK encBits (encProd ctx.encK ctx.encK)) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decKK) (S.noiseXXFSToEsPRF A)) := by
  have := ctx.hUnifExp
  have := ctx.hUnifK
  have := computable_noiseSmul ctx
  have := ctx.hSmul2
  have := computable_buildFromES ctx
  have := isOraclePPTOn_queryWord_const c hEncQ hDecKK maxReply
  have heq : (fun _ : Unit =>
        c.toWord (fun _ => maxReply) (fun _ => decKK) (S.noiseXXFSToEsPRF A)) =
      (fun _ => do
        let sI ← ProbOracleComp.sample ($ᵗ ZMod q)
        let sR ← ProbOracleComp.sample ($ᵗ ZMod q)
        let eI ← ProbOracleComp.sample ($ᵗ ZMod q)
        let eR ← ProbOracleComp.sample ($ᵗ ZMod q)
        let kEE ← ProbOracleComp.sample ($ᵗ K)
        let (ckES, kES) ← c.queryWord (fun _ => maxReply) (fun _ => decKK) (sR • (eI • S.g))
        let (tr, h, keys) := S.buildFromES sI sR (eI • S.g) (eR • S.g) kEE ckES kES
        ProbOracleComp.sample (A ⟨sI, sR, tr, h, keys⟩)) := by
    funext _
    simp only [NoiseXXScheme.noiseXXFSToEsPRF, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, OracleCodec.toWord_query]
  rw [heq]
  realize_ppt

/-- **Strict oracle-PPT certificate for `noiseXXFSToSePRF`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_noiseXXFSToSePRF
    (A : NoiseXXScheme.NoiseXXFSAdversary G q K D CTStatic CTEmpty)
    (hA : IsPPTOn ctx.encFS encBool A)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op G fun _ => K × K)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encG (encProd opEncoding encBits))
    (decKK : List Bool → K × K)
    (hDecKK : ComputableInPolyTime decKK encBits (encProd ctx.encK ctx.encK)) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decKK) (S.noiseXXFSToSePRF A)) := by
  have := ctx.hUnifExp
  have := ctx.hUnifK
  have := computable_noiseSmul ctx
  have := ctx.hSmul2
  have := computable_buildFromSE ctx
  have := isOraclePPTOn_queryWord_const c hEncQ hDecKK maxReply
  have heq : (fun _ : Unit =>
        c.toWord (fun _ => maxReply) (fun _ => decKK) (S.noiseXXFSToSePRF A)) =
      (fun _ => do
        let sI ← ProbOracleComp.sample ($ᵗ ZMod q)
        let sR ← ProbOracleComp.sample ($ᵗ ZMod q)
        let eI ← ProbOracleComp.sample ($ᵗ ZMod q)
        let eR ← ProbOracleComp.sample ($ᵗ ZMod q)
        let kEE ← ProbOracleComp.sample ($ᵗ K)
        let kES ← ProbOracleComp.sample ($ᵗ K)
        let (ckSE, kSE) ← c.queryWord (fun _ => maxReply) (fun _ => decKK) (sI • (eR • S.g))
        let (tr, h, keys) := S.buildFromSE sI sR (eI • S.g) (eR • S.g) kEE kES ckSE kSE
        ProbOracleComp.sample (A ⟨sI, sR, tr, h, keys⟩)) := by
    funext _
    simp only [NoiseXXScheme.noiseXXFSToSePRF, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, OracleCodec.toWord_query]
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `noiseXXFSToSplitKDF`**. -/
theorem isPPTOn_noiseXXFSToSplitKDF
    (A : NoiseXXScheme.NoiseXXFSAdversary G q K D CTStatic CTEmpty)
    (hA : IsPPTOn ctx.encFS encBool A) :
    IsPPTOn (encProd ctx.encK ctx.encK) encBool (S.noiseXXFSToSplitKDF A) := by
  have := ctx.hUnifExp
  have := ctx.hUnifK
  have := computable_noiseSmul ctx
  have := computable_buildFromSE ctx
  unfold NoiseXXScheme.noiseXXFSToSplitKDF
  realize_ppt

/-- **Strict-PPT certificate for `noiseXXFSIdealToDDH`**. -/
theorem isPPTOn_noiseXXFSIdealToDDH
    (A : NoiseXXScheme.NoiseXXFSAdversary G q K D CTStatic CTEmpty)
    (hA : IsPPTOn ctx.encFS encBool A) :
    IsPPTOn (encDDHTriple ctx.encG) encBool
      (fun (X, Y, Z) => S.noiseXXFSIdealToDDH A X Y Z) := by
  have := ctx.hUnifExp
  have := isPPTOn_noiseUnifKK ctx
  have := ctx.hHkdf2
  have := computable_buildFromEE ctx
  have := computable_buildFromEE_snd ctx
  unfold NoiseXXScheme.noiseXXFSIdealToDDH
  realize_ppt

/-- **Strict-PPT certificate for `noiseXXFSIdealToEeKDF`**. -/
theorem isPPTOn_noiseXXFSIdealToEeKDF
    (A : NoiseXXScheme.NoiseXXFSAdversary G q K D CTStatic CTEmpty)
    (hA : IsPPTOn ctx.encFS encBool A) :
    IsPPTOn (encProd ctx.encK ctx.encK) encBool (S.noiseXXFSIdealToEeKDF A) := by
  have := ctx.hUnifExp
  have := isPPTOn_noiseUnifKK ctx
  have := computable_noiseSmul ctx
  have := computable_buildFromEE ctx
  unfold NoiseXXScheme.noiseXXFSIdealToEeKDF
  realize_ppt

/-- **Strict oracle-PPT certificate for `noiseXXFSIdealToEsPRF`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_noiseXXFSIdealToEsPRF
    (A : NoiseXXScheme.NoiseXXFSAdversary G q K D CTStatic CTEmpty)
    (hA : IsPPTOn ctx.encFS encBool A)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op G fun _ => K × K)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encG (encProd opEncoding encBits))
    (decKK : List Bool → K × K)
    (hDecKK : ComputableInPolyTime decKK encBits (encProd ctx.encK ctx.encK)) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decKK) (S.noiseXXFSIdealToEsPRF A)) := by
  have := ctx.hUnifExp
  have := ctx.hUnifK
  have := isPPTOn_noiseUnifKK ctx
  have := computable_noiseSmul ctx
  have := ctx.hSmul2
  have := computable_buildFromES ctx
  have := isOraclePPTOn_queryWord_const c hEncQ hDecKK maxReply
  have heq : (fun _ : Unit =>
        c.toWord (fun _ => maxReply) (fun _ => decKK) (S.noiseXXFSIdealToEsPRF A)) =
      (fun _ => do
        let sI ← ProbOracleComp.sample ($ᵗ ZMod q)
        let sR ← ProbOracleComp.sample ($ᵗ ZMod q)
        let eI ← ProbOracleComp.sample ($ᵗ ZMod q)
        let eR ← ProbOracleComp.sample ($ᵗ ZMod q)
        let kEE ← ProbOracleComp.sample ($ᵗ K)
        let (ckES, kES) ← c.queryWord (fun _ => maxReply) (fun _ => decKK) (sR • (eI • S.g))
        let (tr, h, _) := S.buildFromES sI sR (eI • S.g) (eR • S.g) kEE ckES kES
        let kRand ← ProbOracleComp.sample ($ᵗ (K × K))
        ProbOracleComp.sample (A ⟨sI, sR, tr, h, kRand⟩)) := by
    funext _
    simp only [NoiseXXScheme.noiseXXFSIdealToEsPRF, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, OracleCodec.toWord_query]
  rw [heq]
  realize_ppt

/-- **Strict oracle-PPT certificate for `noiseXXFSIdealToSePRF`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_noiseXXFSIdealToSePRF
    (A : NoiseXXScheme.NoiseXXFSAdversary G q K D CTStatic CTEmpty)
    (hA : IsPPTOn ctx.encFS encBool A)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op G fun _ => K × K)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encG (encProd opEncoding encBits))
    (decKK : List Bool → K × K)
    (hDecKK : ComputableInPolyTime decKK encBits (encProd ctx.encK ctx.encK)) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decKK) (S.noiseXXFSIdealToSePRF A)) := by
  have := ctx.hUnifExp
  have := ctx.hUnifK
  have := isPPTOn_noiseUnifKK ctx
  have := computable_noiseSmul ctx
  have := ctx.hSmul2
  have := computable_buildFromSE ctx
  have := isOraclePPTOn_queryWord_const c hEncQ hDecKK maxReply
  have heq : (fun _ : Unit =>
        c.toWord (fun _ => maxReply) (fun _ => decKK) (S.noiseXXFSIdealToSePRF A)) =
      (fun _ => do
        let sI ← ProbOracleComp.sample ($ᵗ ZMod q)
        let sR ← ProbOracleComp.sample ($ᵗ ZMod q)
        let eI ← ProbOracleComp.sample ($ᵗ ZMod q)
        let eR ← ProbOracleComp.sample ($ᵗ ZMod q)
        let kEE ← ProbOracleComp.sample ($ᵗ K)
        let kES ← ProbOracleComp.sample ($ᵗ K)
        let (ckSE, kSE) ← c.queryWord (fun _ => maxReply) (fun _ => decKK) (sI • (eR • S.g))
        let (tr, h, _) := S.buildFromSE sI sR (eI • S.g) (eR • S.g) kEE kES ckSE kSE
        let kRand ← ProbOracleComp.sample ($ᵗ (K × K))
        ProbOracleComp.sample (A ⟨sI, sR, tr, h, kRand⟩)) := by
    funext _
    simp only [NoiseXXScheme.noiseXXFSIdealToSePRF, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, OracleCodec.toWord_query]
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `noiseXXKCIToDDH`**. -/
theorem isPPTOn_noiseXXKCIToDDH [DecidableEq G]
    (A : NoiseXXScheme.NoiseXXKCIAdversary G q CTStatic CTEmpty St₁)
    (hP1 : IsPPTOn (encProd ctx.encG ctx.encExp) (encProd ctx.encExp ctx.encSt₁)
      (fun (sI, sR) => A.phase1 sI sR))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encM2) ctx.encM3
      (fun (st₁, m₂) => A.phase2 st₁ m₂)) :
    IsPPTOn (encDDHTriple ctx.encG) encBool
      (fun (X, Y, Z) => S.noiseXXKCIToDDH A X Y Z) := by
  have := ctx.hUnifExp
  have := ctx.hHkdf2
  have := ctx.hMixHashS
  have := ctx.hDecStatic
  have := ctx.hDecEmpty
  have := computable_resp1FromScalar ctx
  unfold NoiseXXScheme.noiseXXKCIToDDH NoiseXXScheme.mixKey NoiseXXScheme.mixHash
  realize_ppt

/-- **Strict oracle-PPT certificate for `noiseXXKCIToDualPRF`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_noiseXXKCIToDualPRF [DecidableEq G]
    (A : NoiseXXScheme.NoiseXXKCIAdversary G q CTStatic CTEmpty St₁)
    (hP1 : IsPPTOn (encProd ctx.encG ctx.encExp) (encProd ctx.encExp ctx.encSt₁)
      (fun (sI, sR) => A.phase1 sI sR))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encM2) ctx.encM3
      (fun (st₁, m₂) => A.phase2 st₁ m₂))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op K fun _ => K × K)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encK (encProd opEncoding encBits))
    (decKK : List Bool → K × K)
    (hDecKK : ComputableInPolyTime decKK encBits (encProd ctx.encK ctx.encK)) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decKK) (S.noiseXXKCIToDualPRF A)) := by
  have := ctx.hUnifExp
  have := computable_noiseSmul ctx
  have := ctx.hMixHashS
  have := ctx.hDecStatic
  have := ctx.hDecEmpty
  have := computable_resp1FromScalar ctx
  have := isOraclePPTOn_queryWord_const c hEncQ hDecKK maxReply
  have heq : (fun _ : Unit =>
        c.toWord (fun _ => maxReply) (fun _ => decKK) (S.noiseXXKCIToDualPRF A)) =
      (fun _ => do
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
            let (_, kSE) ← c.queryWord (fun _ => maxReply) (fun _ => decKK) st₇.chainingKey
            return (S.aeadEmpty.decrypt kSE 0 st₇.handshakeHash msg₃.encPayload).isSome) := by
    funext _
    simp only [NoiseXXScheme.noiseXXKCIToDualPRF, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample]
    refine congrArg (Bind.bind _) (funext fun _ =>
      congrArg (Bind.bind _) (funext fun _ =>
        congrArg (Bind.bind _) (funext fun _ =>
          congrArg (Bind.bind _) (funext fun _ =>
            congrArg (Bind.bind _) (funext fun msg₃ => ?_)))))
    cases S.aeadStatic.decrypt _ _ _ msg₃.encStatic
    · rfl
    · simp only [apply_ite (c.toWord _ _), OracleCodec.toWord_bind,
        OracleCodec.toWord_query, OracleCodec.toWord_pure]
  rw [heq]
  unfold NoiseXXScheme.mixHash
  realize_ppt

/-- **Strict-PPT certificate for `noiseXXKCIToAEADForge`**. -/
theorem isPPTOn_noiseXXKCIToAEADForge
    (A : NoiseXXScheme.NoiseXXKCIAdversary G q CTStatic CTEmpty St₁)
    (hP1 : IsPPTOn (encProd ctx.encG ctx.encExp) (encProd ctx.encExp ctx.encSt₁)
      (fun (sI, sR) => A.phase1 sI sR))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encM2) ctx.encM3
      (fun (st₁, m₂) => A.phase2 st₁ m₂)) :
    IsPPTOn encUnit (encProd ctx.encD ctx.encE) (fun _ => S.noiseXXKCIToAEADForge A) := by
  have := ctx.hUnifExp
  have := computable_noiseSmul ctx
  have := ctx.hMixHashS
  have := computable_resp1FromScalar ctx
  unfold NoiseXXScheme.noiseXXKCIToAEADForge NoiseXXScheme.mixHash
  realize_ppt

end NoiseXXCerts

/-! ### 4. Concrete power-of-2 non-vacuity witness for `TLS13EncCtx` and `NoiseXXEncCtx` -/

private def encZMod2 : ZMod 2 ↪ List Bool where
  toFun x := encBool (decide (x = 1))
  inj' a b h := by
    have hb := encBool.injective h
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hb (by decide)

private theorem isPPTOn_uniform_zmod2 :
    IsPPTOn encUnit encZMod2 (fun _ => ProbComp.uniform (ZMod 2)) := by
  refine ((isPPTOn_uniform_bool encUnit).map
    (f := fun b : Bool => if b then (1 : ZMod 2) else 0) (by realize_ppt)).congr fun _ => ?_
  ext x
  simp only [ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_apply, PMF.uniformOfFintype_apply,
    tsum_fintype, Fintype.univ_bool, Finset.sum_insert, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_singleton, ↓reduceIte, ZMod.card, Fintype.card_bool,
    Nat.cast_ofNat]
  have hne : (0 : ZMod 2) ≠ 1 := by decide
  have hx : x = 0 ∨ x = 1 := match x with
    | ⟨0, _⟩ => Or.inl rfl
    | ⟨1, _⟩ => Or.inr rfl
  rcases hx with rfl | rfl
  · simp [hne]
  · simp [hne.symm]

private def tls13ZMod2Scheme :
    TLS13Scheme (ZMod 2) 2 Bool Unit Bool Bool Unit Unit Bool where
  g := 1
  earlySecret := false
  emptyHash := false
  extractDH _ z := decide (z = 1)
  extractZero k := k
  expand k _ d := xor k d
  hash bs := decide (bs.length % 2 = 1)
  digestBytes d := [if d then 1 else 0]
  digestBytes_injective a b h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  mac fk d := xor fk d
  sigKeyGen := pure ((), ())
  sigSign _ m := pure (decide (m.length % 2 = 1))
  sigVerify _ m σ := decide (σ = decide (m.length % 2 = 1))
  serverEE := ()
  serverCert := ()
  wire :=
    { encodeCH := fun ch =>
        [if ch.clientRandom then 1 else 0, if ch.ephemeralShare = 1 then 1 else 0]
      encodeSH := fun sh =>
        [if sh.serverRandom then 1 else 0, if sh.ephemeralShare = 1 then 1 else 0]
      encodeAux := fun _ => []
      encodeSig := fun s => [if s then 1 else 0]
      encodeTag := fun k => [if k then 1 else 0]
      encodeCH_injective := fun a b h => by
        cases a
        cases b
        rename_i r₁ g₁ r₂ g₂
        cases r₁ <;> cases r₂ <;> fin_cases g₁ <;> fin_cases g₂ <;>
          first | rfl | exact absurd h (by decide)
      encodeSH_injective := fun a b h => by
        cases a
        cases b
        rename_i r₁ g₁ r₂ g₂
        cases r₁ <;> cases r₂ <;> fin_cases g₁ <;> fin_cases g₂ <;>
          first | rfl | exact absurd h (by decide)
      encodeAux_injective := fun _ _ _ => rfl
      encodeSig_injective := fun a b h => by
        cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
      encodeTag_injective := fun a b h => by
        cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
      encodeCH_lt := fun _ => by simp
      encodeSH_lt := fun _ => by simp
      encodeAux_lt := fun _ => by simp
      encodeSig_lt := fun _ => by simp
      encodeTag_lt := fun _ => by simp }

private def noiseZMod2Scheme :
    NoiseXXScheme (ZMod 2) 2 Bool Bool Bool Bool where
  g := 1
  initChainingKey := false
  initHash := false
  mixHashOp h bs := xor h (decide (bs.length % 2 = 1))
  hkdf2 ck dh := (xor ck (decide (dh = 1)), ck)
  splitOp ck := (ck, !ck)
  aeadStatic :=
    { encrypt := fun k n _ pt => xor k (xor (decide (n = 1)) (decide (pt = 1)))
      decrypt := fun k n _ ct => some (if xor (xor k (decide (n = 1))) ct then 1 else 0) }
  aeadEmpty :=
    { encrypt := fun k n ad _ => xor k (xor (decide (n = 1)) ad)
      decrypt := fun k n ad ct =>
        if ct = xor k (xor (decide (n = 1)) ad) then some () else none }
  encodeGroup x := [if x = 1 then 1 else 0]
  encodeCTStatic c := [if c then 1 else 0]
  encodeCTEmpty c := [if c then 1 else 0]

private theorem tls13ZMod2_encodeCV_eq :
    tls13ZMod2Scheme.wire.encodeCVTranscript = fun t =>
      [1, 0, 0, 2, if t.ch.clientRandom then 1 else 0,
        if t.ch.ephemeralShare = 1 then 1 else 0,
       2, 0, 0, 2, if t.sh.serverRandom then 1 else 0,
        if t.sh.ephemeralShare = 1 then 1 else 0,
       8, 0, 0, 0, 11, 0, 0, 0] := by
  have hi0 : i2osp 3 0 = some [0, 0, 0] := by decide
  have hi2 : i2osp 3 2 = some [0, 0, 2] := by decide
  funext t
  simp [tls13ZMod2Scheme, TLS13WireFormat.encodeCVTranscript, TLS13WireFormat.encodeHsTranscript,
    frameHandshakeMessageBytes, frameHandshakeMessage, TLS13HandshakeType.toByte, hi0, hi2]

private theorem tls13ZMod2_encodeFin_eq :
    tls13ZMod2Scheme.wire.encodeFinTranscript = fun t =>
      tls13ZMod2Scheme.wire.encodeCVTranscript t.cv ++
        [15, 0, 0, 1, if t.certVerify then 1 else 0] := by
  have hi1 : i2osp 3 1 = some [0, 0, 1] := by decide
  funext t
  simp [TLS13WireFormat.encodeFinTranscript, frameHandshakeMessageBytes, frameHandshakeMessage,
    TLS13HandshakeType.toByte, tls13ZMod2Scheme, hi1]

private def tls13ZMod2Ctx : TLS13EncCtx tls13ZMod2Scheme Unit Unit where
  encG := encZMod2
  encExp := encZMod2
  encR := encBool
  encAux := encUnit
  encK := encBool
  encD := encBool
  encPK := encUnit
  encSK := encUnit
  encSig := encBool
  encSt₁ := encUnit
  encSt₂ := encUnit
  hUnifExp := isPPTOn_uniform_zmod2
  hUnifR := isPPTOn_uniform_bool encUnit
  hUnifK := isPPTOn_uniform_bool encUnit
  hSmul2 := by realize_ppt
  hExtractDH := by realize_ppt
  hExtractZero := by realize_ppt
  hExpand := by realize_ppt
  hHsHash := by
    have hi2 : i2osp 3 2 = some [0, 0, 2] := by decide
    have hHs : (fun (ch, sh) => tls13ZMod2Scheme.hsHash ch sh) = fun _ => false := by
      funext ⟨ch, sh⟩
      simp [tls13ZMod2Scheme, TLS13Scheme.hsHash, TLS13WireFormat.encodeHsTranscript,
        frameHandshakeMessageBytes, frameHandshakeMessage, hi2]
    rw [hHs]
    realize_ppt
  hCVSignMsg := by
    have hCVMsg : tls13ZMod2Scheme.cvSignMsg = fun _ => certVerifyInput [0] := by
      funext t
      rw [TLS13Scheme.cvSignMsg, TLS13Scheme.cvHash, tls13ZMod2_encodeCV_eq]
      simp [tls13ZMod2Scheme]
    rw [hCVMsg]
    realize_ppt
  hFinHash := by
    have hFin : tls13ZMod2Scheme.finHash = fun _ => true := by
      funext t
      rw [TLS13Scheme.finHash, tls13ZMod2_encodeFin_eq, tls13ZMod2_encodeCV_eq]
      simp [tls13ZMod2Scheme]
    rw [hFin]
    realize_ppt
  hApHash := by
    have hi1 : i2osp 3 1 = some [0, 0, 1] := by decide
    have hAp : tls13ZMod2Scheme.apHash = fun _ => false := by
      funext t
      rw [TLS13Scheme.apHash, TLS13WireFormat.encodeFullTranscript, tls13ZMod2_encodeFin_eq,
        tls13ZMod2_encodeCV_eq]
      simp [tls13ZMod2Scheme, frameHandshakeMessageBytes, frameHandshakeMessage, hi1]
    rw [hAp]
    realize_ppt
  hEncodeCV := by
    rw [tls13ZMod2_encodeCV_eq]
    realize_ppt
  hEncodeFin := by
    rw [tls13ZMod2_encodeFin_eq, tls13ZMod2_encodeCV_eq]
    realize_ppt
  hMac := by realize_ppt
  hSigKeyGen := by realize_ppt [tls13ZMod2Scheme]
  hSigSign := by realize_ppt [tls13ZMod2Scheme]
  hSigVerify := by realize_ppt [tls13ZMod2Scheme]

private def noiseZMod2Ctx : NoiseXXEncCtx noiseZMod2Scheme Unit where
  encG := encZMod2
  encExp := encZMod2
  encK := encBool
  encD := encBool
  encS := encBool
  encE := encBool
  encSt₁ := encUnit
  hUnifExp := isPPTOn_uniform_zmod2
  hUnifK := isPPTOn_uniform_bool encUnit
  hSmul2 := by realize_ppt
  hHkdf2 := by realize_ppt
  hSplitOp := by realize_ppt
  hMixHashG := by realize_ppt
  hMixHashS := by realize_ppt
  hMixHashE := by realize_ppt
  hEncStatic := by realize_ppt [noiseZMod2Scheme]
  hDecStatic := by realize_ppt [noiseZMod2Scheme]
  hEncEmpty := by realize_ppt [noiseZMod2Scheme]
  hDecEmpty := by
    have heq : (fun (k, n, ad, ct) => (noiseZMod2Scheme.aeadEmpty.decrypt k n ad ct).isSome) =
        fun (k, n, ad, ct) => decide (ct = xor k (xor (decide (n = 1)) ad)) := by
      funext ⟨k, n, ad, ct⟩
      simp only [noiseZMod2Scheme]
      split_ifs with h <;> simp [h]
    rw [heq]
    realize_ppt

private def zmod2PairCodec : OracleCodec Unit (ZMod 2) fun _ => Bool × Bool where
  encodeQuery x := ((), [decide (x = 1)])
  decodeQuery req := match req.2 with
    | [b] => some (if b then 1 else 0)
    | _ => none
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, w⟩ x
    cases w with
    | nil => simp
    | cons b t =>
      cases t with
      | nil =>
        fin_cases x <;> cases b <;> decide
      | cons _ _ => simp
  encodeReply _ := ⟨fun p => [p.1, p.2], fun a b h => by
    cases a
    cases b
    simpa using h⟩

private def decBoolPair (w : List Bool) : Bool × Bool :=
  (w.getD 0 false, w.getD 1 false)

/-- Concrete power-of-2 non-vacuity witness instantiating `TLS13EncCtx`, `NoiseXXEncCtx`, and
`OracleCodec.toWord` + `OracleCodec.run_functionOracle_toWord` on `G = ZMod 2`, `K = Bool`. -/
private example :
    IsPPTOn (encDDHTriple tls13ZMod2Ctx.encG) encBool
      (fun (X, Y, Z) => tls13ZMod2Scheme.tls13ToDDH
        ⟨fun _ ch => pure (ch, ()), fun _ fl => pure (fl, ())⟩
        tls13ZMod2Scheme.tls13BindCont X Y Z) ∧
    IsPPTOn (encDDHTriple noiseZMod2Ctx.encG) encBool
      (fun (X, Y, Z) => noiseZMod2Scheme.noiseXXFSToDDH (fun _ => pure false) X Y Z) ∧
    IsOraclePPTOn encUnit encBool (fun _ =>
      zmod2PairCodec.toWord (fun _ => 2) (fun _ => decBoolPair)
        (noiseZMod2Scheme.noiseXXFSToEsPRF (fun _ => pure false))) ∧
    ∀ oracle : ZMod 2 → ProbComp (Bool × Bool),
      ProbComp.eval ((zmod2PairCodec.toWord (fun _ => 2) (fun _ => decBoolPair)
        (noiseZMod2Scheme.noiseXXFSToEsPRF (fun _ => pure false))).run
        (zmod2PairCodec.functionOracle oracle)) =
      ProbComp.eval ((noiseZMod2Scheme.noiseXXFSToEsPRF (fun _ => pure false)).run oracle) := by
  refine ⟨
    isPPTOn_tls13ToDDH tls13ZMod2Ctx _ (by realize_ppt) (by realize_ppt) _
      (isPPTOn_tls13BindCont tls13ZMod2Ctx),
    isPPTOn_noiseXXFSToDDH noiseZMod2Ctx _ (by realize_ppt),
    isOraclePPTOn_noiseXXFSToEsPRF noiseZMod2Ctx _ (by realize_ppt) encUnit zmod2PairCodec
      (by realize_ppt [zmod2PairCodec]) decBoolPair (by realize_ppt [decBoolPair]) 2,
    fun oracle => zmod2PairCodec.run_functionOracle_toWord oracle
      (fun _ _ _ => le_rfl) (fun _ ⟨_, _⟩ => rfl) _⟩

end Cslib.Crypto.Protocols.Handshake
