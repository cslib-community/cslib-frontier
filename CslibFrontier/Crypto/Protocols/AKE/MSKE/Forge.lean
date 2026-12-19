/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.MSKE.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Protocols.AKE.BR93.Hop1
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Certified EUF-CMA forgery reductions for `twoStageSignedDH` (`MSKE`)

Constructs the explicit EUF-CMA forgers `mskeToEUFCMAA` and `mskeToEUFCMAB` against
`twoStageSignedDH F S`, together with their uniform strict oracle-PPT efficiency certificates
`isOraclePPT_mskeToEUFCMAA` and `isOraclePPT_mskeToEUFCMAB`.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Certified EUF-CMA forgery reductions (`mskeToEUFCMAA`, `mskeToEUFCMAB`) -/

/-- Context carried by the EUF-CMA forgery reductions against `twoStageSignedDH`. -/
structure MSKEForgeCtx (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter `n`. -/
  n : ℕ
  /-- Public group parameters `d`. -/
  d : F.Desc
  /-- Public key under attack (behind the EUF-CMA signing oracle). -/
  pkSelf : List Bool
  /-- Honest peer's public key. -/
  pkOther : List Bool
  /-- Honest peer's secret signing key. -/
  skOther : List Bool

/-- Framing encoding of `MSKEForgeCtx F`. -/
enc_structure encMSKEForgeCtx (F : PrimeOrderGroupFamily) : MSKEForgeCtx F where
  n : encUnary, d : F.encDesc, pkSelf : encBits, pkOther : encBits, skOther : encBits

/-- State carried by `mskeForgeHandler`. -/
@[ext]
structure MSKEForgeState where
  /-- Underlying `MSKEState`. -/
  st : MSKEState := {}
  /-- Whether a forgery against `pkSelf` has been captured. -/
  forged : Bool := false
  /-- Forged payload (once `forged = true`). -/
  forgeMsg : List Bool := []
  /-- Forged signature (once `forged = true`). -/
  forgeSig : List Bool := []
  /-- Whether the simulator aborted because the signing-oracle party was corrupted. -/
  aborted : Bool := false
  deriving DecidableEq, Repr

/-- Framing encoding of `MSKEForgeState`. -/
enc_structure encMSKEForgeState : MSKEForgeState where
  st : encMSKEState, forged : encBool, forgeMsg : encBits, forgeSig : encBits, aborted : encBool

/-- Stage-0 sub-handler of `mskeForgeHandler` (`getParams`, `sendStage0Init`, `sendStage0Respond`,
`sendStage0Finish`). -/
@[expose] noncomputable def mskeForgeStage0Handler (F : PrimeOrderGroupFamily)
    (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ) (forBob : Bool) (ctx : MSKEForgeCtx F)
    (q : MSKEOp × List Bool) (fs : MSKEForgeState) :
    FunctionOracleComp Unit (List Bool × MSKEForgeState) :=
  let pkA := if forBob then ctx.pkOther else ctx.pkSelf
  let pkB := if forBob then ctx.pkSelf else ctx.pkOther
  let op := q.1
  let req := q.2
  if op == .getParams then pure (encMSKEPublic F ⟨ctx.d, pkA, pkB⟩, fs)
  else if op == .sendStage0Init then
    if fs.st.a0Init then pure ([], fs)
    else do
      let x ← ProbOracleComp.sample (F.sampleExp ctx.n ctx.d)
      let shX := F.smul (ctx.d, x, F.encode ctx.d (F.generator ctx.d))
      let payload := encMSKEAuthPayload ⟨.stage0Init, pkA, pkB, [], shX, []⟩
      (if forBob then ProbOracleComp.sample (S.sign ctx.skOther payload)
       else (List.take (sigBound ctx.n payload.length)) <$> ProbOracleComp.query ((), payload))
        >>= fun sig =>
          let msg := encMSKEWireMsg ⟨shX, sig⟩
          pure (msg,
            { fs with st := { fs.st with a0Init := true, a0Eph := encNat x, a0Sent := msg } })
  else if op == .sendStage0Respond then
    if fs.st.b0Fin then pure (encMSKERespondReply ⟨[], false⟩, fs)
    else
      let w := decMSKEWireMsg.decode req
      let payloadA := encMSKEAuthPayload ⟨.stage0Init, pkA, pkB, [], w.share, []⟩
      if encMSKEWireMsg w == req && S.verify pkA payloadA w.sig then
        let a0A := (decMSKEWireMsg.decode fs.st.a0Sent).share
        if !fs.st.corruptA && (!fs.st.a0Init || w.share != a0A) then
          if forBob then pure (encMSKERespondReply ⟨[], false⟩, fs)
          else
            pure (encMSKERespondReply ⟨[], false⟩,
              { fs with forged := true, forgeMsg := payloadA, forgeSig := w.sig })
        else do
          let y ← ProbOracleComp.sample (F.sampleExp ctx.n ctx.d)
          let shY := F.smul (ctx.d, y, F.encode ctx.d (F.generator ctx.d))
          let payloadB := encMSKEAuthPayload ⟨.stage0Respond, pkA, pkB, [], w.share, shY⟩
          (if forBob then
              (List.take (sigBound ctx.n payloadB.length)) <$> ProbOracleComp.query ((), payloadB)
           else ProbOracleComp.sample (S.sign ctx.skOther payloadB)) >>= fun sig =>
            let msg := encMSKEWireMsg ⟨shY, sig⟩
            pure (encMSKERespondReply ⟨msg, true⟩,
              { fs with
                st :=
                  { fs.st with
                    b0Fin := true, b0Recv := req, b0Sent := msg,
                    b0Key := F.smul (ctx.d, y, w.share),
                    b0CorruptAtAccept := fs.st.corruptA || fs.st.corruptB } })
      else pure (encMSKERespondReply ⟨[], false⟩, fs)
  else
    if !fs.st.a0Init || fs.st.a0Fin then pure (encBool false, fs)
    else
      let w1 := decMSKEWireMsg.decode fs.st.a0Sent
      let w2 := decMSKEWireMsg.decode req
      let payloadB := encMSKEAuthPayload ⟨.stage0Respond, pkA, pkB, [], w1.share, w2.share⟩
      if encMSKEWireMsg w2 == req && S.verify pkB payloadB w2.sig then
        let b0A := (decMSKEWireMsg.decode fs.st.b0Recv).share
        let b0B := (decMSKEWireMsg.decode fs.st.b0Sent).share
        if forBob && !fs.st.corruptB && (!fs.st.b0Fin || w1.share != b0A || w2.share != b0B) then
          pure (encBool false,
            { fs with forged := true, forgeMsg := payloadB, forgeSig := w2.sig })
        else
          pure (encBool true,
            { fs with
              st :=
                { fs.st with
                  a0Fin := true, a0Recv := req,
                  a0Key := F.smul (ctx.d, ofBits fs.st.a0Eph, w2.share),
                  a0CorruptAtAccept := fs.st.corruptA || fs.st.corruptB } })
      else pure (encBool false, fs)

/-- Stage-1 sub-handler of `mskeForgeHandler` (`sendStage1Init`, `sendStage1Respond`,
`sendStage1Finish`). -/
@[expose] noncomputable def mskeForgeStage1Handler (F : PrimeOrderGroupFamily)
    (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ) (forBob : Bool) (ctx : MSKEForgeCtx F)
    (q : MSKEOp × List Bool) (fs : MSKEForgeState) :
    FunctionOracleComp Unit (List Bool × MSKEForgeState) :=
  let pkA := if forBob then ctx.pkOther else ctx.pkSelf
  let pkB := if forBob then ctx.pkSelf else ctx.pkOther
  let op := q.1
  let req := q.2
  if op == .sendStage1Init then
    if !fs.st.a0Fin || fs.st.a1Init then pure ([], fs)
    else do
      let w0A := decMSKEWireMsg.decode fs.st.a0Sent
      let x ← ProbOracleComp.sample (F.sampleExp ctx.n ctx.d)
      let shX := F.smul (ctx.d, x, F.encode ctx.d (F.generator ctx.d))
      let payload := encMSKEAuthPayload ⟨.stage1Init, pkA, pkB, w0A.share, shX, []⟩
      (if forBob then ProbOracleComp.sample (S.sign ctx.skOther payload)
       else (List.take (sigBound ctx.n payload.length)) <$> ProbOracleComp.query ((), payload))
        >>= fun sig =>
          let msg := encMSKEWireMsg ⟨shX, sig⟩
          pure (msg,
            { fs with st := { fs.st with a1Init := true, a1Eph := encNat x, a1Sent := msg } })
  else if op == .sendStage1Respond then
    if !fs.st.b0Fin || fs.st.b1Fin then pure (encMSKERespondReply ⟨[], false⟩, fs)
    else
      let w0A := decMSKEWireMsg.decode fs.st.b0Recv
      let w0B := decMSKEWireMsg.decode fs.st.b0Sent
      let w1 := decMSKEWireMsg.decode req
      let payloadA := encMSKEAuthPayload ⟨.stage1Init, pkA, pkB, w0A.share, w1.share, []⟩
      if encMSKEWireMsg w1 == req && S.verify pkA payloadA w1.sig then
        let a0A := (decMSKEWireMsg.decode fs.st.a0Sent).share
        let a1A := (decMSKEWireMsg.decode fs.st.a1Sent).share
        if !fs.st.corruptA && (!fs.st.a1Init || w0A.share != a0A || w1.share != a1A) then
          if forBob then pure (encMSKERespondReply ⟨[], false⟩, fs)
          else
            pure (encMSKERespondReply ⟨[], false⟩,
              { fs with forged := true, forgeMsg := payloadA, forgeSig := w1.sig })
        else do
          let y ← ProbOracleComp.sample (F.sampleExp ctx.n ctx.d)
          let shY := F.smul (ctx.d, y, F.encode ctx.d (F.generator ctx.d))
          let payloadB :=
            encMSKEAuthPayload ⟨.stage1Respond, pkA, pkB, w0B.share, w1.share, shY⟩
          (if forBob then
              (List.take (sigBound ctx.n payloadB.length)) <$> ProbOracleComp.query ((), payloadB)
           else ProbOracleComp.sample (S.sign ctx.skOther payloadB)) >>= fun sig =>
            let msg := encMSKEWireMsg ⟨shY, sig⟩
            pure (encMSKERespondReply ⟨msg, true⟩,
              { fs with
                st :=
                  { fs.st with
                    b1Fin := true, b1Recv := req, b1Sent := msg,
                    b1Key := F.smul (ctx.d, y, w1.share),
                    b1CorruptAtAccept := fs.st.corruptA || fs.st.corruptB } })
      else pure (encMSKERespondReply ⟨[], false⟩, fs)
  else
    if !fs.st.a1Init || fs.st.a1Fin then pure (encBool false, fs)
    else
      let w0B := decMSKEWireMsg.decode fs.st.a0Recv
      let w1 := decMSKEWireMsg.decode fs.st.a1Sent
      let w2 := decMSKEWireMsg.decode req
      let payloadB :=
        encMSKEAuthPayload ⟨.stage1Respond, pkA, pkB, w0B.share, w1.share, w2.share⟩
      if encMSKEWireMsg w2 == req && S.verify pkB payloadB w2.sig then
        let b0B := (decMSKEWireMsg.decode fs.st.b0Sent).share
        let b1A := (decMSKEWireMsg.decode fs.st.b1Recv).share
        let b1B := (decMSKEWireMsg.decode fs.st.b1Sent).share
        if forBob && !fs.st.corruptB &&
            (!fs.st.b1Fin || w0B.share != b0B || w1.share != b1A || w2.share != b1B) then
          pure (encBool false,
            { fs with forged := true, forgeMsg := payloadB, forgeSig := w2.sig })
        else
          pure (encBool true,
            { fs with
              st :=
                { fs.st with
                  a1Fin := true, a1Recv := req,
                  a1Key := F.smul (ctx.d, ofBits fs.st.a1Eph, w2.share),
                  a1CorruptAtAccept := fs.st.corruptA || fs.st.corruptB } })
      else pure (encBool false, fs)

/-- Oracle sub-handler of `mskeForgeHandler` (`revealStage`, `corrupt`, `testStage`). -/
@[expose] noncomputable def mskeForgeOracleHandler (F : PrimeOrderGroupFamily)
    (forBob ideal : Bool) (ctx : MSKEForgeCtx F)
    (q : MSKEOp × List Bool) (fs : MSKEForgeState) :
    FunctionOracleComp Unit (List Bool × MSKEForgeState) :=
  let op := q.1
  let req := q.2
  if op == .revealStage then
    let sq := decMSKEStageQuery.decode req
    if sq.stage == 0 then
      if sq.role == .left then
        if fs.st.a0Fin then pure (fs.st.a0Key, { fs with st := { fs.st with revA0 := true } })
        else pure ([], fs)
      else
        if fs.st.b0Fin then pure (fs.st.b0Key, { fs with st := { fs.st with revB0 := true } })
        else pure ([], fs)
    else
      if sq.role == .left then
        if fs.st.a1Fin then pure (fs.st.a1Key, { fs with st := { fs.st with revA1 := true } })
        else pure ([], fs)
      else
        if fs.st.b1Fin then pure (fs.st.b1Key, { fs with st := { fs.st with revB1 := true } })
        else pure ([], fs)
  else if op == .corrupt then
    if decRole.decode req == .left then
      if !forBob then pure ([], { fs with aborted := true })
      else pure (ctx.skOther, { fs with st := { fs.st with corruptA := true } })
    else
      if forBob then pure ([], { fs with aborted := true })
      else pure (ctx.skOther, { fs with st := { fs.st with corruptB := true } })
  else
    if fs.st.tested then pure ([], fs)
    else
      let sq := decMSKEStageQuery.decode req
      let ready :=
        if sq.stage == 0 then (if sq.role == .left then fs.st.a0Fin else fs.st.b0Fin)
        else (if sq.role == .left then fs.st.a1Fin else fs.st.b1Fin)
      let realKey :=
        if sq.stage == 0 then (if sq.role == .left then fs.st.a0Key else fs.st.b0Key)
        else (if sq.role == .left then fs.st.a1Key else fs.st.b1Key)
      if ready then
        let st' := { fs.st with tested := true, testRole := sq.role, testStage := sq.stage }
        if ideal then do
          let c ← ProbOracleComp.sample (F.sampleExp ctx.n ctx.d)
          let k := F.smul (ctx.d, c, F.encode ctx.d (F.generator ctx.d))
          pure (encSilentOption encBits (some k), { fs with st := st' })
        else pure (encSilentOption encBits (some realKey), { fs with st := st' })
      else pure ([], fs)

/-- Unified EUF-CMA simulation handler for `twoStageSignedDH` (`forBob = false` attacks Alice's
key; `forBob = true` rejects uncorrupted Alice forgeries and attacks Bob's key). -/
@[expose] noncomputable def mskeForgeHandler (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool) (ctx : MSKEForgeCtx F)
    (q : MSKEOp × List Bool) (fs : MSKEForgeState) :
    FunctionOracleComp Unit (List Bool × MSKEForgeState) :=
  if fs.aborted || fs.forged then pure ([], fs)
  else if q.1 == .getParams || q.1 == .sendStage0Init || q.1 == .sendStage0Respond ||
      q.1 == .sendStage0Finish then
    mskeForgeStage0Handler F S sigBound forBob ctx q fs
  else if q.1 == .sendStage1Init || q.1 == .sendStage1Respond || q.1 == .sendStage1Finish then
    mskeForgeStage1Handler F S sigBound forBob ctx q fs
  else
    mskeForgeOracleHandler F forBob ideal ctx q fs

/-- Unified EUF-CMA forger for `twoStageSignedDH` (`forBob = false` attacks Alice's key;
`forBob = true` rejects uncorrupted Alice forgeries and attacks Bob's key). -/
@[expose] noncomputable def mskeToEUFCMA (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool)
    (adversary : MSKEAdversary) : Forger :=
  fun n pkSelf => do
    let d ← ProbOracleComp.sample (setupComp n)
    let keysOther ← ProbOracleComp.sample (S.keyGen n)
    let ctx : MSKEForgeCtx F := ⟨n, d, pkSelf, keysOther.1, keysOther.2⟩
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (mskeForgeHandler F S sigBound forBob ideal ctx))
      (adversary n [])).run {}
    return (out.2.forgeMsg, out.2.forgeSig)

/-- Explicit EUF-CMA forger against Alice's signing key in `twoStageSignedDH` (`forBob = false`). -/
@[expose] noncomputable def mskeToEUFCMAA (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (ideal : Bool)
    (adversary : MSKEAdversary) : Forger :=
  mskeToEUFCMA F S setupComp sigBound false ideal adversary

/-- Explicit EUF-CMA forger against Bob's signing key in `twoStageSignedDH` (`forBob = true`). -/
@[expose] noncomputable def mskeToEUFCMAB (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (ideal : Bool)
    (adversary : MSKEAdversary) : Forger :=
  mskeToEUFCMA F S setupComp sigBound true ideal adversary

/-! ### Uniform strict oracle-PPT certificates (`isOraclePPT_mskeToEUFCMAA/B`) -/

private theorem computableInPolyTime_mskeOp_beq (o : MSKEOp) :
    ComputableInPolyTime (fun b : MSKEOp => b == o) (encFinEnum MSKEOp) encBool :=
  ComputableInPolyTime.beq (encA := encFinEnum MSKEOp) ComputableInPolyTime.id'
    (ComputableInPolyTime.const o)

private theorem computableInPolyTime_fin2_beq (k : Fin 2) :
    ComputableInPolyTime (fun s : Fin 2 => s == k) encFin2 encBool :=
  ComputableInPolyTime.beq (encA := encFin2) ComputableInPolyTime.id'
    (ComputableInPolyTime.const k)

private theorem computableInPolyTime_bits_bne :
    ComputableInPolyTime (fun p : List Bool × List Bool => p.1 != p.2)
      (encProd encBits encBits) encBool := by
  have hEq : (fun p : List Bool × List Bool => p.1 != p.2) = fun p => !(p.1 == p.2) := by
    funext p; simp [bne]
  rw [hEq]
  exact (ComputableInPolyTime.of_finite Bool.not).comp
    (ComputableInPolyTime.beq (encA := encProd encBits encBits)
      (ComputableInPolyTime.fst encBits encBits) (ComputableInPolyTime.snd encBits encBits))

private theorem length_encFin2 (k : Fin 2) : (encFin2 k).length = 1 := by
  fin_cases k <;> simp [encFin2, fin2EquivBool]

private theorem length_encMSKEState_eq (s : MSKEState) :
    (encMSKEState s).length =
      2 * (s.a0Eph.length + s.a0Sent.length + s.a0Recv.length + s.a0Key.length +
        s.b0Recv.length + s.b0Sent.length + s.b0Key.length +
        s.a1Eph.length + s.a1Sent.length + s.a1Recv.length + s.a1Key.length +
        s.b1Recv.length + s.b1Sent.length + s.b1Key.length) + 69 := by
  have hb : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
  have hr : ∀ r : Role, (encRole r).length = 1 := fun r => by cases r <;> rfl
  simp only [encMSKEState_apply, length_encProd, encBits_apply, hb, hr, length_encFin2]
  omega

private theorem length_encMSKEForgeState_eq (fs : MSKEForgeState) :
    (encMSKEForgeState fs).length =
      2 * (encMSKEState fs.st).length + 2 * fs.forgeMsg.length + 2 * fs.forgeSig.length + 7 := by
  have hb : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
  simp only [encMSKEForgeState_apply, length_encProd, encBits_apply, hb]
  omega

private theorem length_encMSKEAuthPayload_le (p : MSKEAuthPayload) :
    (encMSKEAuthPayload p).length ≤
      2 * (p.pkA.length + p.pkB.length + p.bindShare.length + p.shareA.length + p.shareB.length) +
        32 := by
  have htag : (encFinEnum MSKEAuthTag p.tag).length ≤ 8 := by
    cases p.tag <;> decide
  simp only [encMSKEAuthPayload_apply, length_encProd, encBits_apply]
  omega

private theorem length_encMSKEWireMsg_eq (w : MSKEWireMsg) :
    (encMSKEWireMsg w).length = 2 * w.share.length + 1 + w.sig.length := by
  simp only [encMSKEWireMsg_apply, length_encProd, encBits_apply]

private theorem isOraclePPTOn_mskeForgeStage0Handler (F : PrimeOrderGroupFamily)
    (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ) (forBob : Bool)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn
      (encHandlerCall (encMSKEForgeCtx F) (encFinEnum MSKEOp) encMSKEForgeState)
      (encProd encBits encMSKEForgeState)
      (fun ⟨ctx, q, fs⟩ => mskeForgeStage0Handler F S sigBound forBob ctx q fs) := by
  have _ := decMSKEWireMsg.computableInPolyTime
  have _ := F.computableInPolyTime_smul
  have _ : ComputableInPolyTime (fun d : F.Desc => F.encode d (F.generator d))
      F.encDesc encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_generator ComputableInPolyTime.id'
  have _ : IsPPTOn (encProd encUnary F.encDesc) encNat fun p => F.sampleExp p.1 p.2 :=
    F.isPPTOn_sampleExp (ComputableInPolyTime.fst encUnary F.encDesc)
      (ComputableInPolyTime.snd encUnary F.encDesc)
  have _ := S.sign_ppt
  have _ := S.verify_polyTime
  have _ := hsigBound
  have _ := computableInPolyTime_mskeOp_beq .getParams
  have _ := computableInPolyTime_mskeOp_beq .sendStage0Init
  have _ := computableInPolyTime_mskeOp_beq .sendStage0Respond
  have _ := computableInPolyTime_bits_bne
  have _ : ComputableInPolyTime (fun w : List Bool => ofBits w) encBits encNat :=
    Decoder.nat.computableInPolyTime
  have _ : ComputableInPolyTime (fun x : ℕ => encNat x) encNat encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun b : Bool => encBool b) encBool encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun r : MSKERespondReply => encMSKERespondReply r)
      encMSKERespondReply encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun w : MSKEWireMsg => encMSKEWireMsg w)
      encMSKEWireMsg encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun p : MSKEAuthPayload => encMSKEAuthPayload p)
      encMSKEAuthPayload encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun p : F.Desc × List Bool × List Bool =>
      encMSKEPublic F ⟨p.1, p.2.1, p.2.2⟩)
      (encProd F.encDesc (encProd encBits encBits)) encBits :=
    ComputableInPolyTime.encoding_comp (output := encMSKEPublic F) (by realize_ppt)
  cases forBob <;> (unfold mskeForgeStage0Handler; realize_ppt)

private theorem isOraclePPTOn_mskeForgeStage1Handler (F : PrimeOrderGroupFamily)
    (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ) (forBob : Bool)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn
      (encHandlerCall (encMSKEForgeCtx F) (encFinEnum MSKEOp) encMSKEForgeState)
      (encProd encBits encMSKEForgeState)
      (fun ⟨ctx, q, fs⟩ => mskeForgeStage1Handler F S sigBound forBob ctx q fs) := by
  have _ := decMSKEWireMsg.computableInPolyTime
  have _ := F.computableInPolyTime_smul
  have _ : ComputableInPolyTime (fun d : F.Desc => F.encode d (F.generator d))
      F.encDesc encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_generator ComputableInPolyTime.id'
  have _ : IsPPTOn (encProd encUnary F.encDesc) encNat fun p => F.sampleExp p.1 p.2 :=
    F.isPPTOn_sampleExp (ComputableInPolyTime.fst encUnary F.encDesc)
      (ComputableInPolyTime.snd encUnary F.encDesc)
  have _ := S.sign_ppt
  have _ := S.verify_polyTime
  have _ := hsigBound
  have _ := computableInPolyTime_mskeOp_beq .sendStage1Init
  have _ := computableInPolyTime_mskeOp_beq .sendStage1Respond
  have _ := computableInPolyTime_bits_bne
  have _ : ComputableInPolyTime (fun w : List Bool => ofBits w) encBits encNat :=
    Decoder.nat.computableInPolyTime
  have _ : ComputableInPolyTime (fun x : ℕ => encNat x) encNat encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun b : Bool => encBool b) encBool encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun r : MSKERespondReply => encMSKERespondReply r)
      encMSKERespondReply encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun w : MSKEWireMsg => encMSKEWireMsg w)
      encMSKEWireMsg encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun p : MSKEAuthPayload => encMSKEAuthPayload p)
      encMSKEAuthPayload encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  cases forBob <;> (unfold mskeForgeStage1Handler; realize_ppt)

private theorem isOraclePPTOn_mskeForgeOracleHandler (F : PrimeOrderGroupFamily)
    (forBob ideal : Bool) :
    IsOraclePPTOn
      (encHandlerCall (encMSKEForgeCtx F) (encFinEnum MSKEOp) encMSKEForgeState)
      (encProd encBits encMSKEForgeState)
      (fun ⟨ctx, q, fs⟩ => mskeForgeOracleHandler F forBob ideal ctx q fs) := by
  have _ := decMSKEStageQuery.computableInPolyTime
  have _ := decRole.computableInPolyTime
  have _ := F.computableInPolyTime_smul
  have _ : ComputableInPolyTime (fun d : F.Desc => F.encode d (F.generator d))
      F.encDesc encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_generator ComputableInPolyTime.id'
  have _ : IsPPTOn (encProd encUnary F.encDesc) encNat fun p => F.sampleExp p.1 p.2 :=
    F.isPPTOn_sampleExp (ComputableInPolyTime.fst encUnary F.encDesc)
      (ComputableInPolyTime.snd encUnary F.encDesc)
  have _ := computableInPolyTime_mskeOp_beq .revealStage
  have _ := computableInPolyTime_mskeOp_beq .corrupt
  have _ := computableInPolyTime_fin2_beq 0
  have _ : ComputableInPolyTime (fun r : Role => r == .left) encRole encBool :=
    ComputableInPolyTime.beq (encA := encRole) ComputableInPolyTime.id'
      (ComputableInPolyTime.const _)
  have _ : ComputableInPolyTime (fun o : Option (List Bool) => encSilentOption encBits o)
      (encSilentOption encBits) encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  cases forBob <;> cases ideal <;> (unfold mskeForgeOracleHandler; realize_ppt)

private theorem isOraclePPTOn_mskeForgeHandler (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn
      (encHandlerCall (encMSKEForgeCtx F) (encFinEnum MSKEOp) encMSKEForgeState)
      (encProd encBits encMSKEForgeState)
      (fun ⟨ctx, q, fs⟩ => mskeForgeHandler F S sigBound forBob ideal ctx q fs) := by
  have _ := isOraclePPTOn_mskeForgeStage0Handler F S sigBound forBob hsigBound
  have _ := isOraclePPTOn_mskeForgeStage1Handler F S sigBound forBob hsigBound
  have _ := isOraclePPTOn_mskeForgeOracleHandler F forBob ideal
  have _ := computableInPolyTime_mskeOp_beq .getParams
  have _ := computableInPolyTime_mskeOp_beq .sendStage0Init
  have _ := computableInPolyTime_mskeOp_beq .sendStage0Respond
  have _ := computableInPolyTime_mskeOp_beq .sendStage0Finish
  have _ := computableInPolyTime_mskeOp_beq .sendStage1Init
  have _ := computableInPolyTime_mskeOp_beq .sendStage1Respond
  have _ := computableInPolyTime_mskeOp_beq .sendStage1Finish
  realize_ppt [mskeForgeHandler]

private def mskeForgeInv {F : PrimeOrderGroupFamily} (forBob : Bool)
    (expCap shareCap : MSKEForgeCtx F → ℕ) (ctx : MSKEForgeCtx F) (fs : MSKEForgeState) : Prop :=
  (fs.st.a0Init = true →
    fs.st.a0Eph.length ≤ expCap ctx ∧
    (decMSKEWireMsg.decode fs.st.a0Sent).share.length ≤ shareCap ctx) ∧
  (fs.st.a0Fin = true → fs.st.a0Init = true) ∧
  (fs.st.b0Fin = true → (decMSKEWireMsg.decode fs.st.b0Sent).share.length ≤ shareCap ctx) ∧
  (fs.st.a1Init = true →
    fs.st.a0Fin = true ∧
    fs.st.a1Eph.length ≤ expCap ctx ∧
    (decMSKEWireMsg.decode fs.st.a1Sent).share.length ≤ shareCap ctx) ∧
  (!forBob = true → fs.st.corruptA = false ∧
    (fs.st.b0Fin = true → (decMSKEWireMsg.decode fs.st.b0Recv).share.length ≤ shareCap ctx)) ∧
  (forBob = true → fs.st.corruptB = false ∧
    (fs.st.a0Fin = true → (decMSKEWireMsg.decode fs.st.a0Recv).share.length ≤ shareCap ctx))

private theorem mskeForge_preserve_stage0 {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {sigBound : ℕ → ℕ → ℕ} {forBob : Bool}
    (expCap ofExpCap genCap shareCap : MSKEForgeCtx F → ℕ)
    (smulCap : MSKEForgeCtx F → ℕ → ℕ → ℕ) (wireCap : ℕ → ℕ)
    (payCap sigCap : MSKEForgeCtx F → ℕ → ℕ) (growth : MSKEForgeCtx F → List Bool → ℕ)
    (hExp : ∀ ctx x, x ∈ (ProbComp.eval (F.sampleExp ctx.n ctx.d)).support →
      (encNat x).length ≤ expCap ctx)
    (hSmul : ∀ ctx e x {eLen xLen}, (encNat e).length ≤ eLen → x.length ≤ xLen →
      (F.smul (ctx.d, e, x)).length ≤ smulCap ctx eLen xLen)
    (hGen : ∀ ctx, (F.encode ctx.d (F.generator ctx.d)).length ≤ genCap ctx)
    (hShare : ∀ ctx, smulCap ctx (expCap ctx) (genCap ctx) ≤ shareCap ctx)
    (hWire : ∀ w, (decMSKEWireMsg.decode w).share.length ≤ wireCap w.length ∧
      (decMSKEWireMsg.decode w).sig.length ≤ wireCap w.length)
    (hSigTake : ∀ ctx (p : List Bool) {wLen}, p.length ≤ payCap ctx wLen →
      sigBound ctx.n p.length ≤ sigCap ctx wLen)
    (hSigOwn : ∀ ctx p sig {wLen}, p.length ≤ payCap ctx wLen →
      sig ∈ (ProbComp.eval (S.sign ctx.skOther p)).support → sig.length ≤ sigCap ctx wLen)
    (hOf : ∀ ctx bits, bits.length ≤ expCap ctx → (encNat (ofBits bits)).length ≤ ofExpCap ctx)
    (hPay : ∀ ctx wLen tag b sA sB, b.length ≤ shareCap ctx →
      sA.length ≤ shareCap ctx + wireCap wLen → sB.length ≤ shareCap ctx + wireCap wLen →
      (encMSKEAuthPayload ⟨tag, if forBob then ctx.pkOther else ctx.pkSelf,
        if forBob then ctx.pkSelf else ctx.pkOther, b, sA, sB⟩).length ≤ payCap ctx wLen)
    (hGrow : ∀ ctx w, 32 * (expCap ctx + shareCap ctx +
      smulCap ctx (expCap ctx + ofExpCap ctx) (wireCap w.length) +
      payCap ctx w.length + sigCap ctx w.length + wireCap w.length + w.length + 40) ≤
      growth ctx w)
    (ctx : MSKEForgeCtx F) (op : MSKEOp) (req : List Bool) (fs : MSKEForgeState)
    (hinv : mskeForgeInv forBob expCap shareCap ctx fs)
    (res : List Bool × MSKEForgeState)
    (hres : res ∈ (mskeForgeStage0Handler F S sigBound forBob ctx (op, req) fs).supportWith
      (fun _ => Set.univ)) :
    mskeForgeInv forBob expCap shareCap ctx res.2 ∧
      (encMSKEForgeState res.2).length ≤ (encMSKEForgeState fs).length + growth ctx req := by
  obtain ⟨hA0, hA0f, hB0, hA1, hNFB, hFB⟩ := hinv
  have hSame : mskeForgeInv forBob expCap shareCap ctx fs := ⟨hA0, hA0f, hB0, hA1, hNFB, hFB⟩
  have hG := hGrow ctx req
  have hSh := hShare ctx
  dsimp only [mskeForgeStage0Handler] at hres
  by_cases hop0 : (op == .getParams) = true
  · rw [ite_eq_left hop0] at hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    exact ⟨hSame, Nat.le_add_right _ _⟩
  · rw [ite_eq_right hop0] at hres
    by_cases hop1 : (op == .sendStage0Init) = true
    · rw [ite_eq_left hop1] at hres
      by_cases hi : fs.st.a0Init = true
      · rw [ite_eq_left hi] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        exact ⟨hSame, Nat.le_add_right _ _⟩
      · rw [ite_eq_right hi] at hres
        rw [OracleComp.mem_supportWith_bind_iff] at hres
        rcases hres with ⟨x, hx, hres⟩
        have hxL := hExp ctx x ((ProbOracleComp.support_sample _).subset hx)
        rw [OracleComp.mem_supportWith_bind_iff] at hres
        rcases hres with ⟨sig, hsig, hret⟩
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hret
        have hshL : (F.smul (ctx.d, x, F.encode ctx.d (F.generator ctx.d))).length ≤
            shareCap ctx := (hSmul ctx x _ hxL (hGen ctx)).trans hSh
        have hpL := hPay ctx req.length .stage0Init [] _ [] (by simp)
          (hshL.trans (Nat.le_add_right _ _)) (by simp)
        have hsigL : sig.length ≤ sigCap ctx req.length := by
          cases forBob
          · simp only [Bool.false_eq_true, ↓reduceIte, OracleComp.mem_supportWith_map_iff] at hsig
            rcases hsig with ⟨_, _, rfl⟩
            exact (List.length_take_le _ _).trans (hSigTake ctx _ hpL)
          · simp only [↓reduceIte] at hsig
            exact hSigOwn ctx _ sig hpL ((ProbOracleComp.support_sample _).subset hsig)
        refine ⟨⟨fun _ => ⟨hxL, by dsimp only; rw [decMSKEWireMsg.decode_enc]; exact hshL⟩,
          fun _ => rfl, hB0, hA1, hNFB, hFB⟩, ?_⟩
        simp only [length_encMSKEForgeState_eq, length_encMSKEState_eq, length_encMSKEWireMsg_eq]
        omega
    · rw [ite_eq_right hop1] at hres
      by_cases hop2 : (op == .sendStage0Respond) = true
      · rw [ite_eq_left hop2] at hres
        by_cases hb : fs.st.b0Fin = true
        · rw [ite_eq_left hb] at hres
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
          exact ⟨hSame, Nat.le_add_right _ _⟩
        · rw [ite_eq_right hb] at hres
          by_cases hv : (encMSKEWireMsg (decMSKEWireMsg.decode req) == req &&
              S.verify (if forBob then ctx.pkOther else ctx.pkSelf)
                (encMSKEAuthPayload ⟨.stage0Init, if forBob then ctx.pkOther else ctx.pkSelf,
                  if forBob then ctx.pkSelf else ctx.pkOther, [],
                  (decMSKEWireMsg.decode req).share, []⟩)
                (decMSKEWireMsg.decode req).sig) = true
          · rw [ite_eq_left hv] at hres
            have ⟨hwS, hwSig⟩ := hWire req
            by_cases hfg : (!fs.st.corruptA && (!fs.st.a0Init ||
                (decMSKEWireMsg.decode req).share !=
                  (decMSKEWireMsg.decode fs.st.a0Sent).share)) = true
            · rw [ite_eq_left hfg] at hres
              cases forBob
              · simp only [Bool.false_eq_true, ↓reduceIte] at hres
                obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
                have hpL := hPay ctx req.length .stage0Init []
                  (decMSKEWireMsg.decode req).share [] (by simp)
                  (hwS.trans (Nat.le_add_left _ _)) (by simp)
                simp only [Bool.false_eq_true, ↓reduceIte] at hpL
                refine ⟨hSame, ?_⟩
                simp only [length_encMSKEForgeState_eq, length_encMSKEState_eq]; omega
              · simp only [↓reduceIte] at hres
                obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
                exact ⟨hSame, Nat.le_add_right _ _⟩
            · rw [ite_eq_right hfg] at hres
              rw [OracleComp.mem_supportWith_bind_iff] at hres
              rcases hres with ⟨y, hy, hres⟩
              have hyL := hExp ctx y ((ProbOracleComp.support_sample _).subset hy)
              rw [OracleComp.mem_supportWith_bind_iff] at hres
              rcases hres with ⟨sig, hsig, hret⟩
              obtain rfl := OracleComp.eq_of_mem_supportWith_pure hret
              have hshL : (F.smul (ctx.d, y, F.encode ctx.d (F.generator ctx.d))).length ≤
                  shareCap ctx := (hSmul ctx y _ hyL (hGen ctx)).trans hSh
              have hkL : (F.smul (ctx.d, y, (decMSKEWireMsg.decode req).share)).length ≤
                  smulCap ctx (expCap ctx + ofExpCap ctx) (wireCap req.length) :=
                hSmul ctx y _ (hyL.trans (Nat.le_add_right _ _)) hwS
              have hpL := hPay ctx req.length .stage0Respond []
                (decMSKEWireMsg.decode req).share _ (by simp)
                (hwS.trans (Nat.le_add_left _ _)) (hshL.trans (Nat.le_add_right _ _))
              have hsigL : sig.length ≤ sigCap ctx req.length := by
                cases forBob
                · simp only [Bool.false_eq_true, ↓reduceIte] at hsig
                  exact hSigOwn ctx _ sig hpL ((ProbOracleComp.support_sample _).subset hsig)
                · simp only [↓reduceIte, OracleComp.mem_supportWith_map_iff] at hsig
                  rcases hsig with ⟨_, _, rfl⟩
                  exact (List.length_take_le _ _).trans (hSigTake ctx _ hpL)
              refine ⟨⟨hA0, hA0f,
                fun _ => by dsimp only; rw [decMSKEWireMsg.decode_enc]; exact hshL, hA1,
                fun hnf => ?_, hFB⟩, ?_⟩
              · obtain ⟨hncA, _⟩ := hNFB hnf
                refine ⟨hncA, fun _ => ?_⟩
                have hMatch : fs.st.a0Init = true ∧
                    (decMSKEWireMsg.decode req).share =
                      (decMSKEWireMsg.decode fs.st.a0Sent).share := by
                  simp only [hncA, Bool.not_false, Bool.true_and, Bool.or_eq_true,
                    Bool.not_eq_true', bne_iff_ne, not_or, not_ne_iff] at hfg
                  exact ⟨by cases h : fs.st.a0Init <;> simp_all, hfg.2⟩
                rw [hMatch.2]; exact (hA0 hMatch.1).2
              · simp only [length_encMSKEForgeState_eq, length_encMSKEState_eq,
                  length_encMSKEWireMsg_eq]; omega
          · rw [ite_eq_right hv] at hres
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
            exact ⟨hSame, Nat.le_add_right _ _⟩
      · rw [ite_eq_right hop2] at hres
        by_cases hg : (!fs.st.a0Init || fs.st.a0Fin) = true
        · rw [ite_eq_left hg] at hres
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
          exact ⟨hSame, Nat.le_add_right _ _⟩
        · rw [ite_eq_right hg] at hres
          have ha0i : fs.st.a0Init = true := by cases h : fs.st.a0Init <;> simp_all
          obtain ⟨heph0, hsh0⟩ := hA0 ha0i
          by_cases hv : (encMSKEWireMsg (decMSKEWireMsg.decode req) == req &&
              S.verify (if forBob then ctx.pkSelf else ctx.pkOther)
                (encMSKEAuthPayload ⟨.stage0Respond, if forBob then ctx.pkOther else ctx.pkSelf,
                  if forBob then ctx.pkSelf else ctx.pkOther, [],
                  (decMSKEWireMsg.decode fs.st.a0Sent).share,
                  (decMSKEWireMsg.decode req).share⟩)
                (decMSKEWireMsg.decode req).sig) = true
          · rw [ite_eq_left hv] at hres
            have ⟨hwS, hwSig⟩ := hWire req
            by_cases hfg : (forBob && !fs.st.corruptB && (!fs.st.b0Fin ||
                (decMSKEWireMsg.decode fs.st.a0Sent).share !=
                  (decMSKEWireMsg.decode fs.st.b0Recv).share ||
                (decMSKEWireMsg.decode req).share !=
                  (decMSKEWireMsg.decode fs.st.b0Sent).share)) = true
            · rw [ite_eq_left hfg] at hres
              obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
              have hpL := hPay ctx req.length .stage0Respond []
                (decMSKEWireMsg.decode fs.st.a0Sent).share (decMSKEWireMsg.decode req).share
                (by simp) (hsh0.trans (Nat.le_add_right _ _)) (hwS.trans (Nat.le_add_left _ _))
              refine ⟨hSame, ?_⟩
              simp only [length_encMSKEForgeState_eq, length_encMSKEState_eq]; omega
            · rw [ite_eq_right hfg] at hres
              obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
              have hkL : (F.smul (ctx.d, ofBits fs.st.a0Eph,
                  (decMSKEWireMsg.decode req).share)).length ≤
                  smulCap ctx (expCap ctx + ofExpCap ctx) (wireCap req.length) :=
                hSmul ctx _ _ ((hOf ctx _ heph0).trans (Nat.le_add_left _ _)) hwS
              refine ⟨⟨hA0, fun _ => ha0i, hB0, fun h => ⟨rfl, (hA1 h).2⟩, hNFB, fun hfb => ?_⟩, ?_⟩
              · obtain ⟨hncB, _⟩ := hFB hfb
                refine ⟨hncB, fun _ => ?_⟩
                have hMatch : fs.st.b0Fin = true ∧
                    (decMSKEWireMsg.decode req).share =
                      (decMSKEWireMsg.decode fs.st.b0Sent).share := by
                  simp only [hfb, hncB, Bool.not_false, Bool.true_and, Bool.or_eq_true,
                    Bool.not_eq_true', bne_iff_ne, not_or, not_ne_iff] at hfg
                  exact ⟨by cases h : fs.st.b0Fin <;> simp_all, hfg.2⟩
                rw [hMatch.2]; exact hB0 hMatch.1
              · simp only [length_encMSKEForgeState_eq, length_encMSKEState_eq]; omega
          · rw [ite_eq_right hv] at hres
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
            exact ⟨hSame, Nat.le_add_right _ _⟩

private theorem mskeForge_preserve_stage1 {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {sigBound : ℕ → ℕ → ℕ} {forBob : Bool}
    (expCap ofExpCap genCap shareCap : MSKEForgeCtx F → ℕ)
    (smulCap : MSKEForgeCtx F → ℕ → ℕ → ℕ) (wireCap : ℕ → ℕ)
    (payCap sigCap : MSKEForgeCtx F → ℕ → ℕ) (growth : MSKEForgeCtx F → List Bool → ℕ)
    (hExp : ∀ ctx x, x ∈ (ProbComp.eval (F.sampleExp ctx.n ctx.d)).support →
      (encNat x).length ≤ expCap ctx)
    (hSmul : ∀ ctx e x {eLen xLen}, (encNat e).length ≤ eLen → x.length ≤ xLen →
      (F.smul (ctx.d, e, x)).length ≤ smulCap ctx eLen xLen)
    (hGen : ∀ ctx, (F.encode ctx.d (F.generator ctx.d)).length ≤ genCap ctx)
    (hShare : ∀ ctx, smulCap ctx (expCap ctx) (genCap ctx) ≤ shareCap ctx)
    (hWire : ∀ w, (decMSKEWireMsg.decode w).share.length ≤ wireCap w.length ∧
      (decMSKEWireMsg.decode w).sig.length ≤ wireCap w.length)
    (hSigTake : ∀ ctx (p : List Bool) {wLen}, p.length ≤ payCap ctx wLen →
      sigBound ctx.n p.length ≤ sigCap ctx wLen)
    (hSigOwn : ∀ ctx p sig {wLen}, p.length ≤ payCap ctx wLen →
      sig ∈ (ProbComp.eval (S.sign ctx.skOther p)).support → sig.length ≤ sigCap ctx wLen)
    (hOf : ∀ ctx bits, bits.length ≤ expCap ctx → (encNat (ofBits bits)).length ≤ ofExpCap ctx)
    (hPay : ∀ ctx wLen tag b sA sB, b.length ≤ shareCap ctx →
      sA.length ≤ shareCap ctx + wireCap wLen → sB.length ≤ shareCap ctx + wireCap wLen →
      (encMSKEAuthPayload ⟨tag, if forBob then ctx.pkOther else ctx.pkSelf,
        if forBob then ctx.pkSelf else ctx.pkOther, b, sA, sB⟩).length ≤ payCap ctx wLen)
    (hGrow : ∀ ctx w, 32 * (expCap ctx + shareCap ctx +
      smulCap ctx (expCap ctx + ofExpCap ctx) (wireCap w.length) +
      payCap ctx w.length + sigCap ctx w.length + wireCap w.length + w.length + 40) ≤
      growth ctx w)
    (ctx : MSKEForgeCtx F) (op : MSKEOp) (req : List Bool) (fs : MSKEForgeState)
    (hinv : mskeForgeInv forBob expCap shareCap ctx fs)
    (res : List Bool × MSKEForgeState)
    (hres : res ∈ (mskeForgeStage1Handler F S sigBound forBob ctx (op, req) fs).supportWith
      (fun _ => Set.univ)) :
    mskeForgeInv forBob expCap shareCap ctx res.2 ∧
      (encMSKEForgeState res.2).length ≤ (encMSKEForgeState fs).length + growth ctx req := by
  obtain ⟨hA0, hA0f, hB0, hA1, hNFB, hFB⟩ := hinv
  have hSame : mskeForgeInv forBob expCap shareCap ctx fs := ⟨hA0, hA0f, hB0, hA1, hNFB, hFB⟩
  have hG := hGrow ctx req
  have hSh := hShare ctx
  dsimp only [mskeForgeStage1Handler] at hres
  by_cases hop0 : (op == .sendStage1Init) = true
  · rw [ite_eq_left hop0] at hres
    by_cases hg : (!fs.st.a0Fin || fs.st.a1Init) = true
    · rw [ite_eq_left hg] at hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
      exact ⟨hSame, Nat.le_add_right _ _⟩
    · rw [ite_eq_right hg] at hres
      have ha0f : fs.st.a0Fin = true := by cases h : fs.st.a0Fin <;> simp_all
      have hsh0 := (hA0 (hA0f ha0f)).2
      rw [OracleComp.mem_supportWith_bind_iff] at hres
      rcases hres with ⟨x, hx, hres⟩
      have hxL := hExp ctx x ((ProbOracleComp.support_sample _).subset hx)
      rw [OracleComp.mem_supportWith_bind_iff] at hres
      rcases hres with ⟨sig, hsig, hret⟩
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hret
      have hshL : (F.smul (ctx.d, x, F.encode ctx.d (F.generator ctx.d))).length ≤
          shareCap ctx := (hSmul ctx x _ hxL (hGen ctx)).trans hSh
      have hpL := hPay ctx req.length .stage1Init
        (decMSKEWireMsg.decode fs.st.a0Sent).share _ []
        hsh0 (hshL.trans (Nat.le_add_right _ _)) (by simp)
      have hsigL : sig.length ≤ sigCap ctx req.length := by
        cases forBob
        · simp only [Bool.false_eq_true, ↓reduceIte, OracleComp.mem_supportWith_map_iff] at hsig
          rcases hsig with ⟨_, _, rfl⟩
          exact (List.length_take_le _ _).trans (hSigTake ctx _ hpL)
        · simp only [↓reduceIte] at hsig
          exact hSigOwn ctx _ sig hpL ((ProbOracleComp.support_sample _).subset hsig)
      refine ⟨⟨hA0, hA0f, hB0,
        fun _ => ⟨ha0f, hxL, by dsimp only; rw [decMSKEWireMsg.decode_enc]; exact hshL⟩,
        hNFB, hFB⟩, ?_⟩
      simp only [length_encMSKEForgeState_eq, length_encMSKEState_eq, length_encMSKEWireMsg_eq]
      omega
  · rw [ite_eq_right hop0] at hres
    by_cases hop1 : (op == .sendStage1Respond) = true
    · rw [ite_eq_left hop1] at hres
      by_cases hg : (!fs.st.b0Fin || fs.st.b1Fin) = true
      · rw [ite_eq_left hg] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        exact ⟨hSame, Nat.le_add_right _ _⟩
      · rw [ite_eq_right hg] at hres
        have hb0f : fs.st.b0Fin = true := by cases h : fs.st.b0Fin <;> simp_all
        have hshB0 := hB0 hb0f
        by_cases hv : (encMSKEWireMsg (decMSKEWireMsg.decode req) == req &&
            S.verify (if forBob then ctx.pkOther else ctx.pkSelf)
              (encMSKEAuthPayload ⟨.stage1Init, if forBob then ctx.pkOther else ctx.pkSelf,
                if forBob then ctx.pkSelf else ctx.pkOther,
                (decMSKEWireMsg.decode fs.st.b0Recv).share,
                (decMSKEWireMsg.decode req).share, []⟩)
              (decMSKEWireMsg.decode req).sig) = true
        · rw [ite_eq_left hv] at hres
          have ⟨hwS, hwSig⟩ := hWire req
          by_cases hfg : (!fs.st.corruptA && (!fs.st.a1Init ||
              (decMSKEWireMsg.decode fs.st.b0Recv).share !=
                (decMSKEWireMsg.decode fs.st.a0Sent).share ||
              (decMSKEWireMsg.decode req).share !=
                (decMSKEWireMsg.decode fs.st.a1Sent).share)) = true
          · rw [ite_eq_left hfg] at hres
            cases forBob
            · simp only [Bool.false_eq_true, ↓reduceIte] at hres
              obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
              have hshB0R := (hNFB rfl).2 hb0f
              have hpL := hPay ctx req.length .stage1Init
                (decMSKEWireMsg.decode fs.st.b0Recv).share (decMSKEWireMsg.decode req).share []
                hshB0R (hwS.trans (Nat.le_add_left _ _)) (by simp)
              simp only [Bool.false_eq_true, ↓reduceIte] at hpL
              refine ⟨hSame, ?_⟩
              simp only [length_encMSKEForgeState_eq, length_encMSKEState_eq]; omega
            · simp only [↓reduceIte] at hres
              obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
              exact ⟨hSame, Nat.le_add_right _ _⟩
          · rw [ite_eq_right hfg] at hres
            rw [OracleComp.mem_supportWith_bind_iff] at hres
            rcases hres with ⟨y, hy, hres⟩
            have hyL := hExp ctx y ((ProbOracleComp.support_sample _).subset hy)
            rw [OracleComp.mem_supportWith_bind_iff] at hres
            rcases hres with ⟨sig, hsig, hret⟩
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure hret
            have hshL : (F.smul (ctx.d, y, F.encode ctx.d (F.generator ctx.d))).length ≤
                shareCap ctx := (hSmul ctx y _ hyL (hGen ctx)).trans hSh
            have hkL : (F.smul (ctx.d, y, (decMSKEWireMsg.decode req).share)).length ≤
                smulCap ctx (expCap ctx + ofExpCap ctx) (wireCap req.length) :=
              hSmul ctx y _ (hyL.trans (Nat.le_add_right _ _)) hwS
            have hpL := hPay ctx req.length .stage1Respond
              (decMSKEWireMsg.decode fs.st.b0Sent).share (decMSKEWireMsg.decode req).share _
              hshB0 (hwS.trans (Nat.le_add_left _ _)) (hshL.trans (Nat.le_add_right _ _))
            have hsigL : sig.length ≤ sigCap ctx req.length := by
              cases forBob
              · simp only [Bool.false_eq_true, ↓reduceIte] at hsig
                exact hSigOwn ctx _ sig hpL ((ProbOracleComp.support_sample _).subset hsig)
              · simp only [↓reduceIte, OracleComp.mem_supportWith_map_iff] at hsig
                rcases hsig with ⟨_, _, rfl⟩
                exact (List.length_take_le _ _).trans (hSigTake ctx _ hpL)
            refine ⟨hSame, ?_⟩
            simp only [length_encMSKEForgeState_eq, length_encMSKEState_eq,
              length_encMSKEWireMsg_eq]; omega
        · rw [ite_eq_right hv] at hres
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
          exact ⟨hSame, Nat.le_add_right _ _⟩
    · rw [ite_eq_right hop1] at hres
      by_cases hg : (!fs.st.a1Init || fs.st.a1Fin) = true
      · rw [ite_eq_left hg] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        exact ⟨hSame, Nat.le_add_right _ _⟩
      · rw [ite_eq_right hg] at hres
        have ha1i : fs.st.a1Init = true := by cases h : fs.st.a1Init <;> simp_all
        obtain ⟨ha0f, heph1, hsh1⟩ := hA1 ha1i
        by_cases hv : (encMSKEWireMsg (decMSKEWireMsg.decode req) == req &&
            S.verify (if forBob then ctx.pkSelf else ctx.pkOther)
              (encMSKEAuthPayload ⟨.stage1Respond, if forBob then ctx.pkOther else ctx.pkSelf,
                if forBob then ctx.pkSelf else ctx.pkOther,
                (decMSKEWireMsg.decode fs.st.a0Recv).share,
                (decMSKEWireMsg.decode fs.st.a1Sent).share,
                (decMSKEWireMsg.decode req).share⟩)
              (decMSKEWireMsg.decode req).sig) = true
        · rw [ite_eq_left hv] at hres
          have ⟨hwS, hwSig⟩ := hWire req
          by_cases hfg : (forBob && !fs.st.corruptB && (!fs.st.b1Fin ||
              (decMSKEWireMsg.decode fs.st.a0Recv).share !=
                (decMSKEWireMsg.decode fs.st.b0Sent).share ||
              (decMSKEWireMsg.decode fs.st.a1Sent).share !=
                (decMSKEWireMsg.decode fs.st.b1Recv).share ||
              (decMSKEWireMsg.decode req).share !=
                (decMSKEWireMsg.decode fs.st.b1Sent).share)) = true
          · rw [ite_eq_left hfg] at hres
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
            have hfb : forBob = true := by cases h : forBob <;> simp_all
            have hshA0R := (hFB hfb).2 ha0f
            have hpL := hPay ctx req.length .stage1Respond
              (decMSKEWireMsg.decode fs.st.a0Recv).share
              (decMSKEWireMsg.decode fs.st.a1Sent).share (decMSKEWireMsg.decode req).share
              hshA0R (hsh1.trans (Nat.le_add_right _ _)) (hwS.trans (Nat.le_add_left _ _))
            refine ⟨hSame, ?_⟩
            simp only [length_encMSKEForgeState_eq, length_encMSKEState_eq]; omega
          · rw [ite_eq_right hfg] at hres
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
            have hkL : (F.smul (ctx.d, ofBits fs.st.a1Eph,
                (decMSKEWireMsg.decode req).share)).length ≤
                smulCap ctx (expCap ctx + ofExpCap ctx) (wireCap req.length) :=
              hSmul ctx _ _ ((hOf ctx _ heph1).trans (Nat.le_add_left _ _)) hwS
            refine ⟨hSame, ?_⟩
            simp only [length_encMSKEForgeState_eq, length_encMSKEState_eq]; omega
        · rw [ite_eq_right hv] at hres
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
          exact ⟨hSame, Nat.le_add_right _ _⟩

/-- Unified `mskeToEUFCMA` is uniform strict oracle-PPT whenever `setupComp`, `sigBound`, and
`adversary` are. -/
theorem isOraclePPT_mskeToEUFCMA (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool)
    (adversary : MSKEAdversary)
    (hsetup : IsPPTOn encUnary F.encDesc setupComp)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hadv : IsOraclePPT encBool adversary) :
    IsOraclePPT (encProd encBits encBits)
      (mskeToEUFCMA F S setupComp sigBound forBob ideal adversary) := by
  have hhandler := isOraclePPTOn_mskeForgeHandler F S sigBound forBob ideal hsigBound
  have hSampleExp : IsPPTOn (encProd encUnary F.encDesc) encNat fun p => F.sampleExp p.1 p.2 :=
    F.isPPTOn_sampleExp (ComputableInPolyTime.fst encUnary F.encDesc)
      (ComputableInPolyTime.snd encUnary F.encDesc)
  have hGen : ComputableInPolyTime (fun d : F.Desc => F.encode d (F.generator d))
      F.encDesc encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_generator ComputableInPolyTime.id'
  obtain ⟨cE, dE, hExpLen⟩ := hSampleExp.length_le
  obtain ⟨cG, dG, hGenLen⟩ := hGen.isPPTOn.length_le
  obtain ⟨cM, dM, hSmulLen⟩ := F.computableInPolyTime_smul.isPPTOn.length_le
  obtain ⟨cS, dS, hSignLen⟩ := S.sign_ppt.length_le
  obtain ⟨cB, dB, hSigBndLen⟩ := hsigBound.isPPTOn.length_le
  obtain ⟨cW, dW, hWireLen⟩ := decMSKEWireMsg.computableInPolyTime.isPPTOn.length_le
  obtain ⟨cN, dN, hOfLen⟩ := Decoder.nat.computableInPolyTime.isPPTOn.length_le
  let expCap (ctx : MSKEForgeCtx F) : ℕ :=
    cE * (2 * ctx.n + 1 + (F.encDesc ctx.d).length + 1) ^ dE
  let ofExpCap (ctx : MSKEForgeCtx F) : ℕ := cN * (expCap ctx + 1) ^ dN
  let genCap (ctx : MSKEForgeCtx F) : ℕ := cG * ((F.encDesc ctx.d).length + 1) ^ dG
  let smulCap (ctx : MSKEForgeCtx F) (eLen xLen : ℕ) : ℕ :=
    cM * (2 * (F.encDesc ctx.d).length + 2 * eLen + xLen + 4) ^ dM
  let shareCap (ctx : MSKEForgeCtx F) : ℕ := smulCap ctx (expCap ctx) (genCap ctx)
  let wireCap (L : ℕ) : ℕ := cW * (L + 1) ^ dW
  let pkCap (ctx : MSKEForgeCtx F) : ℕ :=
    ctx.pkSelf.length + ctx.pkOther.length + ctx.skOther.length
  let payCap (ctx : MSKEForgeCtx F) (wLen : ℕ) : ℕ :=
    2 * (pkCap ctx + 3 * shareCap ctx + 2 * wireCap wLen) + 64
  let sigCap (ctx : MSKEForgeCtx F) (wLen : ℕ) : ℕ :=
    cS * (2 * pkCap ctx + payCap ctx wLen + 4) ^ dS +
      cB * (2 * ctx.n + payCap ctx wLen + 4) ^ dB
  let growth (ctx : MSKEForgeCtx F) (w : List Bool) : ℕ :=
    32 * (expCap ctx + shareCap ctx +
      smulCap ctx (expCap ctx + ofExpCap ctx) (wireCap w.length) +
      payCap ctx w.length + sigCap ctx w.length + wireCap w.length + w.length + 40)
  have hExp : ∀ ctx x, x ∈ (ProbComp.eval (F.sampleExp ctx.n ctx.d)).support →
      (encNat x).length ≤ expCap ctx := fun ctx x hx => by
    have h := hExpLen (ctx.n, ctx.d) x hx
    simpa only [length_encProd, encUnary_apply, List.length_replicate] using h
  have hSmul : ∀ ctx e x {eLen xLen}, (encNat e).length ≤ eLen → x.length ≤ xLen →
      (F.smul (ctx.d, e, x)).length ≤ smulCap ctx eLen xLen := fun ctx e x _ _ he hx => by
    have h1 := hSmulLen (ctx.d, e, x) (F.smul (ctx.d, e, x)) (by simp)
    refine h1.trans (Nat.mul_le_mul_left cM (Nat.pow_le_pow_left ?_ dM))
    enc_len
  have hGenB : ∀ ctx, (F.encode ctx.d (F.generator ctx.d)).length ≤ genCap ctx := fun ctx =>
    hGenLen ctx.d (F.encode ctx.d (F.generator ctx.d)) (by simp)
  have hWire : ∀ w, (decMSKEWireMsg.decode w).share.length ≤ wireCap w.length ∧
      (decMSKEWireMsg.decode w).sig.length ≤ wireCap w.length := fun w => by
    have h1 := hWireLen w (decMSKEWireMsg.decode w) (by simp)
    simp only [encBits_apply, length_encMSKEWireMsg_eq] at h1
    dsimp only [wireCap]; exact ⟨by omega, by omega⟩
  have hSigTake : ∀ ctx (p : List Bool) {wLen}, p.length ≤ payCap ctx wLen →
      sigBound ctx.n p.length ≤ sigCap ctx wLen := fun ctx p _ hp => by
    have h1 := hSigBndLen (ctx.n, p.length) (sigBound ctx.n p.length) (by simp)
    simp only [encUnary_apply, List.length_replicate, length_encProd] at h1
    exact (h1.trans (Nat.mul_le_mul_left cB (Nat.pow_le_pow_left (by omega) dB))).trans
      (Nat.le_add_left _ _)
  have hSigOwn : ∀ ctx p sig {wLen}, p.length ≤ payCap ctx wLen →
      sig ∈ (ProbComp.eval (S.sign ctx.skOther p)).support → sig.length ≤ sigCap ctx wLen :=
    fun ctx p sig _ hp hsig => by
      have h1 := hSignLen (ctx.skOther, p) sig hsig
      simp only [length_encProd, encBits_apply] at h1
      exact (h1.trans
        (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by dsimp only [pkCap]; omega) dS))).trans
        (Nat.le_add_right _ _)
  have hOf : ∀ ctx bits, bits.length ≤ expCap ctx → (encNat (ofBits bits)).length ≤ ofExpCap ctx :=
    fun ctx bits hb => by
      have h1 := hOfLen bits (ofBits bits) (by simp [Decoder.nat])
      simp only [encBits_apply] at h1
      exact h1.trans (Nat.mul_le_mul_left cN (Nat.pow_le_pow_left (by omega) dN))
  have hPay : ∀ ctx wLen tag b sA sB, b.length ≤ shareCap ctx →
      sA.length ≤ shareCap ctx + wireCap wLen → sB.length ≤ shareCap ctx + wireCap wLen →
      (encMSKEAuthPayload ⟨tag, if forBob then ctx.pkOther else ctx.pkSelf,
        if forBob then ctx.pkSelf else ctx.pkOther, b, sA, sB⟩).length ≤ payCap ctx wLen :=
    fun ctx wLen tag b sA sB hb hA hB => by
      have hle := length_encMSKEAuthPayload_le
        ⟨tag, if forBob then ctx.pkOther else ctx.pkSelf,
          if forBob then ctx.pkSelf else ctx.pkOther, b, sA, sB⟩
      dsimp only [payCap, pkCap] at hle ⊢
      cases forBob <;> simp only [Bool.false_eq_true, ↓reduceIte] at hle ⊢ <;> omega
  have hgrowth_poly : PolyBounded
      (fun pair : MSKEForgeCtx F × List Bool =>
        (encProd (encMSKEForgeCtx F) encBits pair).length)
      (fun ⟨ctx, w⟩ => growth ctx w) := by
    let pC := fun p : MSKEForgeCtx F × List Bool =>
      (encProd (encMSKEForgeCtx F) encBits p).length
    have hle {f : MSKEForgeCtx F × List Bool → ℕ} (h : ∀ p, f p ≤ pC p) : PolyBounded pC f :=
      ⟨id, ⟨1, Filter.Eventually.of_forall fun _ => by simp⟩, h⟩
    have hAll (p : MSKEForgeCtx F × List Bool) :
        p.1.n ≤ pC p ∧ (F.encDesc p.1.d).length ≤ pC p ∧ p.1.pkSelf.length ≤ pC p ∧
        p.1.pkOther.length ≤ pC p ∧ p.1.skOther.length ≤ pC p ∧ p.2.length ≤ pC p := by
      dsimp only [pC]
      simp only [length_encProd, encMSKEForgeCtx_apply, encUnary_apply, List.length_replicate,
        encBits_apply]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hn : PolyBounded pC (fun p => p.1.n) := hle fun p => (hAll p).1
    have hd : PolyBounded pC (fun p => (F.encDesc p.1.d).length) := hle fun p => (hAll p).2.1
    have hp1 : PolyBounded pC (fun p => p.1.pkSelf.length) := hle fun p => (hAll p).2.2.1
    have hp2 : PolyBounded pC (fun p => p.1.pkOther.length) := hle fun p => (hAll p).2.2.2.1
    have hs2 : PolyBounded pC (fun p => p.1.skOther.length) := hle fun p => (hAll p).2.2.2.2.1
    have hw : PolyBounded pC (fun p => p.2.length) := hle fun p => (hAll p).2.2.2.2.2
    dsimp only [growth, sigCap, payCap, pkCap, wireCap, shareCap, smulCap, genCap, ofExpCap, expCap]
    growth_poly [hn, hd, hp1, hp2, hs2, hw]
  have hrun : IsOraclePPTOn (encMSKEForgeCtx F) (encProd encBool encMSKEForgeState)
      (fun ctx => (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (mskeForgeHandler F S sigBound forBob ideal ctx))
        (adversary ctx.n [])).run {}) := by
    refine hadv.run_interpret_preprocess_open_of_bounded_growth
      (input := encMSKEForgeCtx F) (operationEncoding := encFinEnum MSKEOp)
      (stateEncoding := encMSKEForgeState) (prepare := fun ctx => (ctx.n, []))
      (initial := fun _ => {}) (growth := growth) (by fun_prop) hhandler (by fun_prop)
      (mskeForgeInv forBob expCap shareCap)
      (fun _ => ⟨by simp, by simp, by simp, by simp, fun _ => ⟨rfl, by simp⟩,
        fun _ => ⟨rfl, by simp⟩⟩) hgrowth_poly fun ctx ⟨op, req⟩ fs hinv res hres => ?_
    dsimp only [mskeForgeHandler] at hres
    by_cases hstop : (fs.aborted || fs.forged) = true
    · rw [ite_eq_left hstop] at hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
      exact ⟨hinv, Nat.le_add_right _ _⟩
    · rw [ite_eq_right hstop] at hres
      by_cases hs0 : (op == .getParams || op == .sendStage0Init || op == .sendStage0Respond ||
          op == .sendStage0Finish) = true
      · rw [ite_eq_left hs0] at hres
        exact mskeForge_preserve_stage0 expCap ofExpCap genCap shareCap smulCap wireCap payCap
          sigCap growth hExp hSmul hGenB (fun _ => le_rfl) hWire hSigTake hSigOwn hOf hPay
          (fun _ _ => le_rfl) ctx op req fs hinv res hres
      · rw [ite_eq_right hs0] at hres
        by_cases hs1 : (op == .sendStage1Init || op == .sendStage1Respond ||
            op == .sendStage1Finish) = true
        · rw [ite_eq_left hs1] at hres
          exact mskeForge_preserve_stage1 expCap ofExpCap genCap shareCap smulCap wireCap payCap
            sigCap growth hExp hSmul hGenB (fun _ => le_rfl) hWire hSigTake hSigOwn hOf hPay
            (fun _ _ => le_rfl) ctx op req fs hinv res hres
        · rw [ite_eq_right hs1] at hres
          obtain ⟨hA0, hA0f, hB0, hA1, hNFB, hFB⟩ := hinv
          have hSame : mskeForgeInv forBob expCap shareCap ctx fs :=
            ⟨hA0, hA0f, hB0, hA1, hNFB, hFB⟩
          dsimp only [mskeForgeOracleHandler] at hres
          by_cases hop0 : (op == .revealStage) = true
          · rw [ite_eq_left hop0] at hres
            split_ifs at hres <;>
              (obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
               refine ⟨hSame, ?_⟩
               simp only [length_encMSKEForgeState_eq, length_encMSKEState_eq]; omega)
          · rw [ite_eq_right hop0] at hres
            by_cases hop1 : (op == .corrupt) = true
            · rw [ite_eq_left hop1] at hres
              by_cases hro : (decRole.decode req == .left) = true
              · rw [ite_eq_left hro] at hres
                cases forBob
                · simp only [Bool.not_false, ↓reduceIte] at hres
                  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
                  refine ⟨hSame, ?_⟩
                  simp only [length_encMSKEForgeState_eq, length_encMSKEState_eq]; omega
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
                  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
                  refine ⟨⟨hA0, hA0f, hB0, hA1, fun h => by simp at h, hFB⟩, ?_⟩
                  simp only [length_encMSKEForgeState_eq, length_encMSKEState_eq]; omega
              · rw [ite_eq_right hro] at hres
                cases forBob
                · simp only [Bool.false_eq_true, ↓reduceIte] at hres
                  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
                  refine ⟨⟨hA0, hA0f, hB0, hA1, hNFB, fun h => by simp at h⟩, ?_⟩
                  simp only [length_encMSKEForgeState_eq, length_encMSKEState_eq]; omega
                · simp only [↓reduceIte] at hres
                  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
                  refine ⟨hSame, ?_⟩
                  simp only [length_encMSKEForgeState_eq, length_encMSKEState_eq]; omega
            · rw [ite_eq_right hop1] at hres
              by_cases htst : fs.st.tested = true
              · rw [ite_eq_left htst] at hres
                obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
                exact ⟨hSame, Nat.le_add_right _ _⟩
              · rw [ite_eq_right htst] at hres
                by_cases hdy : (if (decMSKEStageQuery.decode req).stage == 0 then
                    if (decMSKEStageQuery.decode req).role == .left then fs.st.a0Fin
                    else fs.st.b0Fin
                    else if (decMSKEStageQuery.decode req).role == .left then fs.st.a1Fin
                    else fs.st.b1Fin) = true
                · rw [ite_eq_left hdy] at hres
                  cases ideal
                  · simp only [Bool.false_eq_true, ↓reduceIte] at hres
                    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
                    refine ⟨hSame, ?_⟩
                    simp only [length_encMSKEForgeState_eq, length_encMSKEState_eq]; omega
                  · simp only [↓reduceIte, OracleComp.mem_supportWith_bind_iff] at hres
                    rcases hres with ⟨_, _, hret⟩
                    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hret
                    refine ⟨hSame, ?_⟩
                    simp only [length_encMSKEForgeState_eq, length_encMSKEState_eq]; omega
                · rw [ite_eq_right hdy] at hres
                  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
                  exact ⟨hSame, Nat.le_add_right _ _⟩
  have hfull : IsOraclePPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p : ℕ × List Bool =>
        mskeToEUFCMA F S setupComp sigBound forBob ideal adversary p.1 p.2) := by
    have _ := hsetup
    have _ := S.keyGen_ppt
    have _ := hrun
    realize_ppt [mskeToEUFCMA]
  exact hfull.isOraclePPT

/-- `mskeToEUFCMAA` is uniform strict oracle-PPT whenever `setupComp`, `sigBound`, and `adversary`
are. -/
theorem isOraclePPT_mskeToEUFCMAA (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (ideal : Bool)
    (adversary : MSKEAdversary)
    (hsetup : IsPPTOn encUnary F.encDesc setupComp)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hadv : IsOraclePPT encBool adversary) :
    IsOraclePPT (encProd encBits encBits)
      (mskeToEUFCMAA F S setupComp sigBound ideal adversary) :=
  isOraclePPT_mskeToEUFCMA F S setupComp sigBound false ideal adversary hsetup hsigBound hadv

/-- `mskeToEUFCMAB` is uniform strict oracle-PPT whenever `setupComp`, `sigBound`, and `adversary`
are. -/
theorem isOraclePPT_mskeToEUFCMAB (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (ideal : Bool)
    (adversary : MSKEAdversary)
    (hsetup : IsPPTOn encUnary F.encDesc setupComp)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hadv : IsOraclePPT encBool adversary) :
    IsOraclePPT (encProd encBits encBits)
      (mskeToEUFCMAB F S setupComp sigBound ideal adversary) :=
  isOraclePPT_mskeToEUFCMA F S setupComp sigBound true ideal adversary hsetup hsigBound hadv

/-! ### Hybrid MSKE challenger, Hop 1 (`sampleExp` ideal key), and Hop 2 (EUF-CMA) -/

/-! ### Hybrid MSKE challenger and Hop 1 (`sampleExp` ideal key) -/

/-- Ideal key distribution generated via `F.sampleExp n d` (matching `mskeForgeHandler`). -/
@[expose] noncomputable def mskeSampleExpKeyLaw (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) : PMF (List Bool) :=
  (ProbComp.eval (F.sampleExp n d)).map fun c =>
    F.smul (d, c, F.encode d (F.generator d))

/-- Parameterized hybrid MSKE challenger for `twoStageSignedDH`:
`rejectForgeA` rejects uncorrupted Alice forgeries in Stage 0 and Stage 1;
`rejectForgeB` rejects uncorrupted Bob forgeries in Stage 0 and Stage 1;
`idealKeyOpt` selects real (`none`) vs. ideal (`some law`) test-stage keys. -/
@[expose] noncomputable def simMSKEChallenger (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool)
    (rejectForgeA rejectForgeB : Bool) (idealKeyOpt : Option (PMF (List Bool))) :
    (q : MSKEOp × List Bool) → StateT MSKEState PMF (List Bool) :=
  fun ⟨op, req⟩ s =>
    match op with
    | .getParams => PMF.pure (encMSKEPublic F ⟨d, pkA, pkB⟩, s)
    | .sendStage0Init =>
      if s.a0Init then PMF.pure ([], s)
      else
        (ProbComp.eval (F.sampleExp n d)).bind fun x =>
          let shX := F.smul (d, x, F.encode d (F.generator d))
          let payload := encMSKEAuthPayload ⟨.stage0Init, pkA, pkB, [], shX, []⟩
          (ProbComp.eval (S.sign skA payload)).map fun sig =>
            let msg := encMSKEWireMsg ⟨shX, sig⟩
            (msg, { s with a0Init := true, a0Eph := encNat x, a0Sent := msg })
    | .sendStage0Respond =>
      if s.b0Fin then PMF.pure (encMSKERespondReply ⟨[], false⟩, s)
      else
        let w := decMSKEWireMsg.decode req
        let payloadA := encMSKEAuthPayload ⟨.stage0Init, pkA, pkB, [], w.share, []⟩
        if encMSKEWireMsg w == req && S.verify pkA payloadA w.sig then
          let a0A := (decMSKEWireMsg.decode s.a0Sent).share
          if rejectForgeA && !s.corruptA && (!s.a0Init || w.share != a0A) then
            PMF.pure (encMSKERespondReply ⟨[], false⟩, s)
          else
            (ProbComp.eval (F.sampleExp n d)).bind fun y =>
              let shY := F.smul (d, y, F.encode d (F.generator d))
              let payloadB := encMSKEAuthPayload ⟨.stage0Respond, pkA, pkB, [], w.share, shY⟩
              (ProbComp.eval (S.sign skB payloadB)).map fun sig =>
                let msg := encMSKEWireMsg ⟨shY, sig⟩
                (encMSKERespondReply ⟨msg, true⟩,
                  { s with
                    b0Fin := true, b0Recv := req, b0Sent := msg,
                    b0Key := F.smul (d, y, w.share),
                    b0CorruptAtAccept := s.corruptA || s.corruptB })
        else PMF.pure (encMSKERespondReply ⟨[], false⟩, s)
    | .sendStage0Finish =>
      if !s.a0Init || s.a0Fin then PMF.pure (encBool false, s)
      else
        let w1 := decMSKEWireMsg.decode s.a0Sent
        let w2 := decMSKEWireMsg.decode req
        let payloadB := encMSKEAuthPayload ⟨.stage0Respond, pkA, pkB, [], w1.share, w2.share⟩
        if encMSKEWireMsg w2 == req && S.verify pkB payloadB w2.sig then
          let b0A := (decMSKEWireMsg.decode s.b0Recv).share
          let b0B := (decMSKEWireMsg.decode s.b0Sent).share
          if rejectForgeB && !s.corruptB &&
              (!s.b0Fin || w1.share != b0A || w2.share != b0B) then
            PMF.pure (encBool false, s)
          else
            PMF.pure (encBool true,
              { s with
                a0Fin := true, a0Recv := req,
                a0Key := F.smul (d, ofBits s.a0Eph, w2.share),
                a0CorruptAtAccept := s.corruptA || s.corruptB })
        else PMF.pure (encBool false, s)
    | .sendStage1Init =>
      if !s.a0Fin || s.a1Init then PMF.pure ([], s)
      else
        let w0A := decMSKEWireMsg.decode s.a0Sent
        (ProbComp.eval (F.sampleExp n d)).bind fun x =>
          let shX := F.smul (d, x, F.encode d (F.generator d))
          let payload := encMSKEAuthPayload ⟨.stage1Init, pkA, pkB, w0A.share, shX, []⟩
          (ProbComp.eval (S.sign skA payload)).map fun sig =>
            let msg := encMSKEWireMsg ⟨shX, sig⟩
            (msg, { s with a1Init := true, a1Eph := encNat x, a1Sent := msg })
    | .sendStage1Respond =>
      if !s.b0Fin || s.b1Fin then PMF.pure (encMSKERespondReply ⟨[], false⟩, s)
      else
        let w0A := decMSKEWireMsg.decode s.b0Recv
        let w0B := decMSKEWireMsg.decode s.b0Sent
        let w1 := decMSKEWireMsg.decode req
        let payloadA := encMSKEAuthPayload ⟨.stage1Init, pkA, pkB, w0A.share, w1.share, []⟩
        if encMSKEWireMsg w1 == req && S.verify pkA payloadA w1.sig then
          let a0A := (decMSKEWireMsg.decode s.a0Sent).share
          let a1A := (decMSKEWireMsg.decode s.a1Sent).share
          if rejectForgeA && !s.corruptA &&
              (!s.a1Init || w0A.share != a0A || w1.share != a1A) then
            PMF.pure (encMSKERespondReply ⟨[], false⟩, s)
          else
            (ProbComp.eval (F.sampleExp n d)).bind fun y =>
              let shY := F.smul (d, y, F.encode d (F.generator d))
              let payloadB :=
                encMSKEAuthPayload ⟨.stage1Respond, pkA, pkB, w0B.share, w1.share, shY⟩
              (ProbComp.eval (S.sign skB payloadB)).map fun sig =>
                let msg := encMSKEWireMsg ⟨shY, sig⟩
                (encMSKERespondReply ⟨msg, true⟩,
                  { s with
                    b1Fin := true, b1Recv := req, b1Sent := msg,
                    b1Key := F.smul (d, y, w1.share),
                    b1CorruptAtAccept := s.corruptA || s.corruptB })
        else PMF.pure (encMSKERespondReply ⟨[], false⟩, s)
    | .sendStage1Finish =>
      if !s.a1Init || s.a1Fin then PMF.pure (encBool false, s)
      else
        let w0B := decMSKEWireMsg.decode s.a0Recv
        let w1 := decMSKEWireMsg.decode s.a1Sent
        let w2 := decMSKEWireMsg.decode req
        let payloadB :=
          encMSKEAuthPayload ⟨.stage1Respond, pkA, pkB, w0B.share, w1.share, w2.share⟩
        if encMSKEWireMsg w2 == req && S.verify pkB payloadB w2.sig then
          let b0B := (decMSKEWireMsg.decode s.b0Sent).share
          let b1A := (decMSKEWireMsg.decode s.b1Recv).share
          let b1B := (decMSKEWireMsg.decode s.b1Sent).share
          if rejectForgeB && !s.corruptB &&
              (!s.b1Fin || w0B.share != b0B || w1.share != b1A || w2.share != b1B) then
            PMF.pure (encBool false, s)
          else
            PMF.pure (encBool true,
              { s with
                a1Fin := true, a1Recv := req,
                a1Key := F.smul (d, ofBits s.a1Eph, w2.share),
                a1CorruptAtAccept := s.corruptA || s.corruptB })
        else PMF.pure (encBool false, s)
    | .revealStage =>
      let sq := decMSKEStageQuery.decode req
      if sq.stage == 0 then
        if sq.role == .left then
          if s.a0Fin then PMF.pure (s.a0Key, { s with revA0 := true }) else PMF.pure ([], s)
        else
          if s.b0Fin then PMF.pure (s.b0Key, { s with revB0 := true }) else PMF.pure ([], s)
      else
        if sq.role == .left then
          if s.a1Fin then PMF.pure (s.a1Key, { s with revA1 := true }) else PMF.pure ([], s)
        else
          if s.b1Fin then PMF.pure (s.b1Key, { s with revB1 := true }) else PMF.pure ([], s)
    | .corrupt =>
      if decRole.decode req == .left then PMF.pure (skA, { s with corruptA := true })
      else PMF.pure (skB, { s with corruptB := true })
    | .testStage =>
      if s.tested then PMF.pure ([], s)
      else
        let sq := decMSKEStageQuery.decode req
        let ready :=
          if sq.stage == 0 then (if sq.role == .left then s.a0Fin else s.b0Fin)
          else (if sq.role == .left then s.a1Fin else s.b1Fin)
        let realKey :=
          if sq.stage == 0 then (if sq.role == .left then s.a0Key else s.b0Key)
          else (if sq.role == .left then s.a1Key else s.b1Key)
        if ready then
          let s' := { s with tested := true, testRole := sq.role, testStage := sq.stage }
          match idealKeyOpt with
          | some law => law.map fun k => (encSilentOption encBits (some k), s')
          | none => PMF.pure (encSilentOption encBits (some realKey), s')
        else PMF.pure ([], s)

/-- Hybrid MSKE game parameterized by `rejectForgeA`, `rejectForgeB`, and `idealKeyOpt`. -/
@[expose] noncomputable def simMSKEGame (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setup : ℕ → PMF F.Desc) (rejectForgeA rejectForgeB : Bool)
    (idealKeyOpt : F.Desc → Option (PMF (List Bool))) (adversary : MSKEAdversary) (n : ℕ) :
    Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (S.keyGen n)).bind fun (pkA, skA) =>
      (ProbComp.eval (S.keyGen n)).bind fun (pkB, skB) =>
        (ProbOracleComp.runWith
          (simMSKEChallenger F S n d pkA skA pkB skB rejectForgeA rejectForgeB (idealKeyOpt d))
          (adversary n []) {}).map fun out => out.1 && out.2.tested && mskeFreshBool out.2

/-- Exact identification between `mskeGame (twoStageSignedDH F S)` and
`simMSKEGame ... false false`. -/
theorem mskeGame_eq_simMSKEGame (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setup : ℕ → PMF F.Desc) (ideal : Bool) (adversary : MSKEAdversary) (n : ℕ) :
    mskeGame (twoStageSignedDH F S) setup ideal adversary n =
      simMSKEGame F S setup false false
        (fun d => if ideal then some ((twoStageSignedDH F S).idealKey d) else none)
        adversary n := by
  have hLG : (twoStageSignedDH F S).longTermKeyGen n = S.keyGen n := rfl
  simp only [mskeGame, simMSKEGame, hLG]
  refine congrArg (PMF.bind (setup n)) (funext fun d =>
    congrArg (PMF.bind _) (funext fun ⟨pkA, skA⟩ =>
      congrArg (PMF.bind _) (funext fun ⟨pkB, skB⟩ => ?_)))
  have hStep : mskeChallenger (twoStageSignedDH F S) n d pkA skA pkB skB ideal =
      simMSKEChallenger F S n d pkA skA pkB skB false false
        (if ideal then some ((twoStageSignedDH F S).idealKey d) else none) := by
    funext ⟨op, req⟩ s
    cases op <;> simp only [mskeChallenger, simMSKEChallenger, twoStageSignedDH,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · split_ifs <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure,
        Function.comp_def, PMF.map, PMF.bind_bind, PMF.pure_bind]
    · split_ifs <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure,
        Function.comp_def, PMF.map, PMF.bind_bind, PMF.pure_bind,
        ↓reduceIte, Bool.false_eq_true]
    · split_ifs <;> simp only [ProbComp.eval_pure, PMF.pure_map, ↓reduceIte, Bool.false_eq_true]
    · split_ifs <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure,
        Function.comp_def, PMF.map, PMF.bind_bind, PMF.pure_bind]
    · split_ifs <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure,
        Function.comp_def, PMF.map, PMF.bind_bind, PMF.pure_bind,
        ↓reduceIte, Bool.false_eq_true]
    · split_ifs <;> simp only [ProbComp.eval_pure, PMF.pure_map, ↓reduceIte, Bool.false_eq_true]
    · cases ideal <;> simp
  rw [hStep]

/-- **Hop 1**: replacing the uniform ideal key distribution with `mskeSampleExpKeyLaw` changes
`simMSKEGame` by at most `1 / 2 ^ n`. -/
theorem advantage_simMSKEGame_idealKey_le (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setup : ℕ → PMF F.Desc) (rejectForgeA rejectForgeB : Bool)
    (adversary : MSKEAdversary) (n : ℕ) :
    Game.advantage
      (simMSKEGame F S setup rejectForgeA rejectForgeB
        (fun d => some ((twoStageSignedDH F S).idealKey d)) adversary n)
      (simMSKEGame F S setup rejectForgeA rejectForgeB
        (fun d => some (mskeSampleExpKeyLaw F n d)) adversary n) ≤
      1 / (2 : ℝ≥0) ^ n := by
  simp only [simMSKEGame]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  refine Game.advantage_bind_le_nnreal (ProbComp.eval (S.keyGen n)) _ _ fun ⟨pkA, skA⟩ => ?_
  refine Game.advantage_bind_le_nnreal (ProbComp.eval (S.keyGen n)) _ _ fun ⟨pkB, skB⟩ => ?_
  let hParam (dC : PMF (ZMod (F.order d))) :=
    simMSKEChallenger F S n d pkA skA pkB skB rejectForgeA rejectForgeB
      (some (dC.map fun c => F.encode d (c • F.generator d)))
  have hdone_eq : ∀ d₁ d₂ q s, s.tested = true → hParam d₁ q s = hParam d₂ q s := by
    intro d₁ d₂ ⟨op, req⟩ s ht
    cases op <;> simp [hParam, simMSKEChallenger, ht]
  have hpres : ∀ dC q s, s.tested = true →
      ∀ a s', (a, s') ∈ (hParam dC q s).support → s'.tested = true := by
    intro dC ⟨op, req⟩ s ht a s' hm
    cases op <;> simp only [hParam, simMSKEChallenger, ht, ↓reduceIte] at hm
    all_goals
      try (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact ht)
    · split_ifs at hm
      · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact ht
      · rw [PMF.mem_support_bind_iff] at hm; rcases hm with ⟨_, _, hm⟩
        rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq; rfl
    · split_ifs at hm <;>
        first
        | (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact ht)
        | (rw [PMF.mem_support_bind_iff] at hm; rcases hm with ⟨_, _, hm⟩
           rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq; rfl)
    · split_ifs at hm <;>
        (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩;
          first | rfl | exact ht)
    · split_ifs at hm
      · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact ht
      · rw [PMF.mem_support_bind_iff] at hm; rcases hm with ⟨_, _, hm⟩
        rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq; rfl
    · split_ifs at hm <;>
        first
        | (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact ht)
        | (rw [PMF.mem_support_bind_iff] at hm; rcases hm with ⟨_, _, hm⟩
           rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq; rfl)
    · split_ifs at hm <;>
        (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩;
          first | rfl | exact ht)
    · split_ifs at hm <;>
        (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩;
          first | rfl | exact ht)
    · split_ifs at hm <;>
        (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; rfl)
  have hstep (dC : PMF (ZMod (F.order d))) : ∀ q s, ¬ s.tested = true →
      ((∀ d₁ d₂, hParam d₁ q s = hParam d₂ q s) ∧
        ∀ a s', (a, s') ∈ (hParam dC q s).support → ¬ s'.tested = true) ∨
      (hParam dC q s = dC.bind (fun c => hParam (PMF.pure c) q s) ∧
        ∀ c a s', (a, s') ∈ (hParam (PMF.pure c) q s).support → s'.tested = true) := by
    intro ⟨op, req⟩ s ht
    cases op with
    | testStage =>
      have htf : s.tested = false := Bool.eq_false_iff.mpr ht
      by_cases hdy : (if (decMSKEStageQuery.decode req).stage == 0 then
          if (decMSKEStageQuery.decode req).role == .left then s.a0Fin else s.b0Fin
          else if (decMSKEStageQuery.decode req).role == .left then s.a1Fin else s.b1Fin) = true
      · refine Or.inr ⟨?_, fun c a s' hm => ?_⟩
        · simp only [hParam, simMSKEChallenger, htf, Bool.false_eq_true, ↓reduceIte, hdy,
            PMF.pure_map, PMF.map_comp, Function.comp_def]; rfl
        · simp only [hParam, simMSKEChallenger, htf, Bool.false_eq_true, ↓reduceIte, hdy,
            PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; rfl
      · refine Or.inl ⟨fun _ _ => by
          simp only [hParam, simMSKEChallenger, htf, Bool.false_eq_true, ↓reduceIte,
            ite_eq_right hdy], fun a s' hm => ?_⟩
        simp only [hParam, simMSKEChallenger, htf, Bool.false_eq_true, ↓reduceIte,
          ite_eq_right hdy, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact ht
    | _ =>
      refine Or.inl ⟨fun _ _ => rfl, fun a s' hm => ?_⟩
      simp only [hParam, simMSKEChallenger] at hm
      try split_ifs at hm
      all_goals
        first
        | (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact ht)
        | (rw [PMF.mem_support_bind_iff] at hm; rcases hm with ⟨_, _, hm⟩
           rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq; exact ht)
  have hUnifEq : (twoStageSignedDH F S).idealKey d =
      (PMF.uniformOfFintype (ZMod (F.order d))).map fun c => F.encode d (c • F.generator d) := rfl
  have hSampleEq : mskeSampleExpKeyLaw F n d =
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map
        fun c => F.encode d (c • F.generator d) := by
    simp only [mskeSampleExpKeyLaw, PMF.map_comp, Function.comp_def, F.smul_encode]
  have hL := runWith_presample_once hParam (PMF.uniformOfFintype (ZMod (F.order d)))
    (fun s => s.tested = true) hdone_eq hpres (hstep _) (adversary n []) {} (by decide)
  have hR := (runWith_presample_once hParam
    ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d)))
    (fun s => s.tested = true) hdone_eq hpres (hstep _) (adversary n []) {} (by decide)).trans
    (PMF.bind_map _ _ _)
  simp only [Function.comp_def] at hR
  have hAdv := F.advantage_bind_sampleExp_le n d fun c =>
    (ProbOracleComp.runWith (hParam (PMF.pure c)) (adversary n []) {}).map
      fun p => p.1 && p.2.tested && mskeFreshBool p.2
  rw [Game.advantage_comm, ← PMF.map_bind, ← PMF.map_bind, ← hL, ← hR] at hAdv
  simpa only [hParam, ← hUnifEq, ← hSampleEq] using hAdv


end Cslib.Crypto.Protocols.AKE
