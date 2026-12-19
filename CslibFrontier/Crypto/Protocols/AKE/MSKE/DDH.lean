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
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Certified 2-stage DDH reduction for two-stage signed Diffie–Hellman (`MSKE`)

Constructs the stage-indexed DDH distinguisher `mskeToDDH F S stage adversary` together with its
uniform strict PPT certificate `isPPT_mskeToDDH`.

The simulator generates real long-term signing key pairs `(pkA, skA)` and `(pkB, skB)` so that
post-acceptance `corrupt` queries are answered honestly, embeds the DDH challenge `(u, v, w)` into
`stage` (`0` or `1`), executes the complementary stage honestly so cross-stage `revealStage`
queries are answered honestly, and aborts only on events that either falsify `mskeFreshBool` for
`stage` or constitute a signature forgery.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Context, state, and oracle handlers (`mskeToDDH`) -/

/-- Context for the stage-indexed DDH distinguisher `mskeToDDH`. -/
structure MSKEDDHSimCtx (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter `n`. -/
  n : ℕ
  /-- Public group parameters `d`. -/
  d : F.Desc
  /-- Target stage (`0` or `1`) holding the DDH challenge `(u, v, w)`. -/
  stage : Fin 2
  /-- Alice's long-term public key. -/
  pkA : List Bool
  /-- Alice's long-term secret key (real, enabling honest post-acceptance `corrupt`). -/
  skA : List Bool
  /-- Bob's long-term public key. -/
  pkB : List Bool
  /-- Bob's long-term secret key (real, enabling honest post-acceptance `corrupt`). -/
  skB : List Bool
  /-- Encoded DDH challenge element `u`. -/
  uWord : List Bool
  /-- Encoded DDH challenge element `v`. -/
  vWord : List Bool
  /-- Encoded DDH challenge element `w`. -/
  wWord : List Bool

/-- Framing encoding of `MSKEDDHSimCtx F`. -/
enc_structure encMSKEDDHSimCtx (F : PrimeOrderGroupFamily) : MSKEDDHSimCtx F where
  n : encUnary, d : F.encDesc, stage : encFin2, pkA : encBits, skA : encBits,
  pkB : encBits, skB : encBits, uWord : encBits, vWord : encBits, wWord : encBits

/-- State carried by `mskeDDHHandler`. -/
@[ext]
structure MSKEDDHSimState where
  /-- Underlying `MSKEState`. -/
  st : MSKEState := {}
  /-- Whether the simulator aborted (off-target reveal, pre-accept corruption, or forgery). -/
  aborted : Bool := false
  deriving DecidableEq, Repr

/-- Framing encoding of `MSKEDDHSimState`. -/
enc_structure encMSKEDDHSimState : MSKEDDHSimState where
  st : encMSKEState, aborted : encBool

/-- Stage-0 sub-handler for `mskeDDHHandler` (`getParams`, `sendStage0Init`,
`sendStage0Respond`, `sendStage0Finish`). -/
@[expose] noncomputable def mskeDDHStage0Handler (F : PrimeOrderGroupFamily)
    (S : WordSignatureScheme) (ctx : MSKEDDHSimCtx F) (q : MSKEOp × List Bool)
    (ds : MSKEDDHSimState) : ProbComp (List Bool × MSKEDDHSimState) :=
  let op := q.1
  let req := q.2
  if op == .getParams then pure (encMSKEPublic F ⟨ctx.d, ctx.pkA, ctx.pkB⟩, ds)
  else if op == .sendStage0Init then
    if ds.st.a0Init then pure ([], ds)
    else if ctx.stage == 0 then do
      let payload := encMSKEAuthPayload ⟨.stage0Init, ctx.pkA, ctx.pkB, [], ctx.uWord, []⟩
      let sig ← S.sign ctx.skA payload
      let msg := encMSKEWireMsg ⟨ctx.uWord, sig⟩
      pure (msg, { ds with st := { ds.st with a0Init := true, a0Sent := msg } })
    else do
      let x ← F.sampleExp ctx.n ctx.d
      let shX := F.smul (ctx.d, x, F.encode ctx.d (F.generator ctx.d))
      let payload := encMSKEAuthPayload ⟨.stage0Init, ctx.pkA, ctx.pkB, [], shX, []⟩
      let sig ← S.sign ctx.skA payload
      let msg := encMSKEWireMsg ⟨shX, sig⟩
      pure (msg,
        { ds with st := { ds.st with a0Init := true, a0Eph := encNat x, a0Sent := msg } })
  else if op == .sendStage0Respond then
    if ds.st.b0Fin then pure (encMSKERespondReply ⟨[], false⟩, ds)
    else
      let w := decMSKEWireMsg.decode req
      let payloadA := encMSKEAuthPayload ⟨.stage0Init, ctx.pkA, ctx.pkB, [], w.share, []⟩
      if encMSKEWireMsg w == req && S.verify ctx.pkA payloadA w.sig then
        if ctx.stage == 0 then
          let a0A := (decMSKEWireMsg.decode ds.st.a0Sent).share
          if !ds.st.corruptA && (!ds.st.a0Init || w.share != a0A) then
            pure (encMSKERespondReply ⟨[], false⟩, ds)
          else if ds.st.corruptA || ds.st.corruptB then
            pure ([], { ds with aborted := true })
          else do
            let payloadB :=
              encMSKEAuthPayload ⟨.stage0Respond, ctx.pkA, ctx.pkB, [], ctx.uWord, ctx.vWord⟩
            let sig ← S.sign ctx.skB payloadB
            let msg := encMSKEWireMsg ⟨ctx.vWord, sig⟩
            pure (encMSKERespondReply ⟨msg, true⟩,
              { ds with
                st :=
                  { ds.st with
                    b0Fin := true, b0Recv := req, b0Sent := msg, b0Key := ctx.wWord,
                    b0CorruptAtAccept := false } })
        else do
          let a0A := (decMSKEWireMsg.decode ds.st.a0Sent).share
          if !ds.st.corruptA && (!ds.st.a0Init || w.share != a0A) then
            pure (encMSKERespondReply ⟨[], false⟩, ds)
          else do
            let y ← F.sampleExp ctx.n ctx.d
            let shY := F.smul (ctx.d, y, F.encode ctx.d (F.generator ctx.d))
            let payloadB :=
              encMSKEAuthPayload ⟨.stage0Respond, ctx.pkA, ctx.pkB, [], w.share, shY⟩
            let sig ← S.sign ctx.skB payloadB
            let msg := encMSKEWireMsg ⟨shY, sig⟩
            pure (encMSKERespondReply ⟨msg, true⟩,
              { ds with
                st :=
                  { ds.st with
                    b0Fin := true, b0Recv := req, b0Sent := msg,
                    b0Key := F.smul (ctx.d, y, w.share),
                    b0CorruptAtAccept := ds.st.corruptA || ds.st.corruptB } })
      else pure (encMSKERespondReply ⟨[], false⟩, ds)
  else
    if !ds.st.a0Init || ds.st.a0Fin then pure (encBool false, ds)
    else
      let w1 := decMSKEWireMsg.decode ds.st.a0Sent
      let w2 := decMSKEWireMsg.decode req
      let payloadB :=
        encMSKEAuthPayload ⟨.stage0Respond, ctx.pkA, ctx.pkB, [], w1.share, w2.share⟩
      if encMSKEWireMsg w2 == req && S.verify ctx.pkB payloadB w2.sig then
        if ctx.stage == 0 then
          let b0A := (decMSKEWireMsg.decode ds.st.b0Recv).share
          let b0B := (decMSKEWireMsg.decode ds.st.b0Sent).share
          if !ds.st.corruptB && (!ds.st.b0Fin || w1.share != b0A || w2.share != b0B) then
            pure (encBool false, ds)
          else
            pure (encBool true,
              { ds with
                st :=
                  { ds.st with
                    a0Fin := true, a0Recv := req, a0Key := ctx.wWord,
                    a0CorruptAtAccept := ds.st.corruptA || ds.st.corruptB } })
        else
          let b0A := (decMSKEWireMsg.decode ds.st.b0Recv).share
          let b0B := (decMSKEWireMsg.decode ds.st.b0Sent).share
          if !ds.st.corruptB && (!ds.st.b0Fin || w1.share != b0A || w2.share != b0B) then
            pure (encBool false, ds)
          else
            pure (encBool true,
              { ds with
                st :=
                  { ds.st with
                    a0Fin := true, a0Recv := req,
                    a0Key := F.smul (ctx.d, ofBits ds.st.a0Eph, w2.share),
                    a0CorruptAtAccept := ds.st.corruptA || ds.st.corruptB } })
      else pure (encBool false, ds)

/-- Stage-1 sub-handler for `mskeDDHHandler` (`sendStage1Init`, `sendStage1Respond`,
`sendStage1Finish`). -/
@[expose] noncomputable def mskeDDHStage1Handler (F : PrimeOrderGroupFamily)
    (S : WordSignatureScheme) (ctx : MSKEDDHSimCtx F) (q : MSKEOp × List Bool)
    (ds : MSKEDDHSimState) : ProbComp (List Bool × MSKEDDHSimState) :=
  let op := q.1
  let req := q.2
  if op == .sendStage1Init then
    if !ds.st.a0Fin || ds.st.a1Init then pure ([], ds)
    else
      let w0A := decMSKEWireMsg.decode ds.st.a0Sent
      if ctx.stage == 1 then do
        let payload :=
          encMSKEAuthPayload ⟨.stage1Init, ctx.pkA, ctx.pkB, w0A.share, ctx.uWord, []⟩
        let sig ← S.sign ctx.skA payload
        let msg := encMSKEWireMsg ⟨ctx.uWord, sig⟩
        pure (msg, { ds with st := { ds.st with a1Init := true, a1Sent := msg } })
      else do
        let x ← F.sampleExp ctx.n ctx.d
        let shX := F.smul (ctx.d, x, F.encode ctx.d (F.generator ctx.d))
        let payload := encMSKEAuthPayload ⟨.stage1Init, ctx.pkA, ctx.pkB, w0A.share, shX, []⟩
        let sig ← S.sign ctx.skA payload
        let msg := encMSKEWireMsg ⟨shX, sig⟩
        pure (msg,
          { ds with st := { ds.st with a1Init := true, a1Eph := encNat x, a1Sent := msg } })
  else if op == .sendStage1Respond then
    if !ds.st.b0Fin || ds.st.b1Fin then pure (encMSKERespondReply ⟨[], false⟩, ds)
    else
      let w0A := decMSKEWireMsg.decode ds.st.b0Recv
      let w0B := decMSKEWireMsg.decode ds.st.b0Sent
      let w1 := decMSKEWireMsg.decode req
      let payloadA := encMSKEAuthPayload ⟨.stage1Init, ctx.pkA, ctx.pkB, w0A.share, w1.share, []⟩
      if encMSKEWireMsg w1 == req && S.verify ctx.pkA payloadA w1.sig then
        if ctx.stage == 1 then
          let a0A := (decMSKEWireMsg.decode ds.st.a0Sent).share
          let a1A := (decMSKEWireMsg.decode ds.st.a1Sent).share
          if !ds.st.corruptA && (!ds.st.a1Init || w0A.share != a0A || w1.share != a1A) then
            pure (encMSKERespondReply ⟨[], false⟩, ds)
          else if ds.st.corruptA || ds.st.corruptB then
            pure ([], { ds with aborted := true })
          else do
            let payloadB :=
              encMSKEAuthPayload ⟨.stage1Respond, ctx.pkA, ctx.pkB, w0B.share,
                ctx.uWord, ctx.vWord⟩
            let sig ← S.sign ctx.skB payloadB
            let msg := encMSKEWireMsg ⟨ctx.vWord, sig⟩
            pure (encMSKERespondReply ⟨msg, true⟩,
              { ds with
                st :=
                  { ds.st with
                    b1Fin := true, b1Recv := req, b1Sent := msg, b1Key := ctx.wWord,
                    b1CorruptAtAccept := false } })
        else do
          let a0A := (decMSKEWireMsg.decode ds.st.a0Sent).share
          let a1A := (decMSKEWireMsg.decode ds.st.a1Sent).share
          if !ds.st.corruptA && (!ds.st.a1Init || w0A.share != a0A || w1.share != a1A) then
            pure (encMSKERespondReply ⟨[], false⟩, ds)
          else do
            let y ← F.sampleExp ctx.n ctx.d
            let shY := F.smul (ctx.d, y, F.encode ctx.d (F.generator ctx.d))
            let payloadB :=
              encMSKEAuthPayload ⟨.stage1Respond, ctx.pkA, ctx.pkB, w0B.share, w1.share, shY⟩
            let sig ← S.sign ctx.skB payloadB
            let msg := encMSKEWireMsg ⟨shY, sig⟩
            pure (encMSKERespondReply ⟨msg, true⟩,
              { ds with
                st :=
                  { ds.st with
                    b1Fin := true, b1Recv := req, b1Sent := msg,
                    b1Key := F.smul (ctx.d, y, w1.share),
                    b1CorruptAtAccept := ds.st.corruptA || ds.st.corruptB } })
      else pure (encMSKERespondReply ⟨[], false⟩, ds)
  else
    if !ds.st.a1Init || ds.st.a1Fin then pure (encBool false, ds)
    else
      let w0B := decMSKEWireMsg.decode ds.st.a0Recv
      let w1 := decMSKEWireMsg.decode ds.st.a1Sent
      let w2 := decMSKEWireMsg.decode req
      let payloadB :=
        encMSKEAuthPayload ⟨.stage1Respond, ctx.pkA, ctx.pkB, w0B.share, w1.share, w2.share⟩
      if encMSKEWireMsg w2 == req && S.verify ctx.pkB payloadB w2.sig then
        if ctx.stage == 1 then
          let b0B := (decMSKEWireMsg.decode ds.st.b0Sent).share
          let b1A := (decMSKEWireMsg.decode ds.st.b1Recv).share
          let b1B := (decMSKEWireMsg.decode ds.st.b1Sent).share
          if !ds.st.corruptB &&
              (!ds.st.b1Fin || w0B.share != b0B || w1.share != b1A || w2.share != b1B) then
            pure (encBool false, ds)
          else
            pure (encBool true,
              { ds with
                st :=
                  { ds.st with
                    a1Fin := true, a1Recv := req, a1Key := ctx.wWord,
                    a1CorruptAtAccept := ds.st.corruptA || ds.st.corruptB } })
        else
          let b0B := (decMSKEWireMsg.decode ds.st.b0Sent).share
          let b1A := (decMSKEWireMsg.decode ds.st.b1Recv).share
          let b1B := (decMSKEWireMsg.decode ds.st.b1Sent).share
          if !ds.st.corruptB &&
              (!ds.st.b1Fin || w0B.share != b0B || w1.share != b1A || w2.share != b1B) then
            pure (encBool false, ds)
          else
            pure (encBool true,
              { ds with
                st :=
                  { ds.st with
                    a1Fin := true, a1Recv := req,
                    a1Key := F.smul (ctx.d, ofBits ds.st.a1Eph, w2.share),
                    a1CorruptAtAccept := ds.st.corruptA || ds.st.corruptB } })
      else pure (encBool false, ds)

/-- Oracle sub-handler for `mskeDDHHandler` (`revealStage`, `corrupt`, `testStage`). -/
@[expose] noncomputable def mskeDDHOracleHandler (F : PrimeOrderGroupFamily)
    (ctx : MSKEDDHSimCtx F) (q : MSKEOp × List Bool) (ds : MSKEDDHSimState) :
    ProbComp (List Bool × MSKEDDHSimState) :=
  let op := q.1
  let req := q.2
  if op == .revealStage then
    let sq := decMSKEStageQuery.decode req
    if sq.stage == 0 then
      if sq.role == .left then
        if ds.st.a0Fin then
          if ctx.stage == 0 then pure ([], { ds with aborted := true })
          else pure (ds.st.a0Key, { ds with st := { ds.st with revA0 := true } })
        else pure ([], ds)
      else
        if ds.st.b0Fin then
          if ctx.stage == 0 then pure ([], { ds with aborted := true })
          else pure (ds.st.b0Key, { ds with st := { ds.st with revB0 := true } })
        else pure ([], ds)
    else
      if sq.role == .left then
        if ds.st.a1Fin then
          if ctx.stage == 1 then pure ([], { ds with aborted := true })
          else pure (ds.st.a1Key, { ds with st := { ds.st with revA1 := true } })
        else pure ([], ds)
      else
        if ds.st.b1Fin then
          if ctx.stage == 1 then pure ([], { ds with aborted := true })
          else pure (ds.st.b1Key, { ds with st := { ds.st with revB1 := true } })
        else pure ([], ds)
  else if op == .corrupt then
    if decRole.decode req == .left then
      pure (ctx.skA, { ds with st := { ds.st with corruptA := true } })
    else
      pure (ctx.skB, { ds with st := { ds.st with corruptB := true } })
  else
    if ds.st.tested then pure ([], ds)
    else
      let sq := decMSKEStageQuery.decode req
      let ready :=
        if sq.stage == 0 then (if sq.role == .left then ds.st.a0Fin else ds.st.b0Fin)
        else (if sq.role == .left then ds.st.a1Fin else ds.st.b1Fin)
      let corruptAtAcc :=
        if sq.stage == 0 then
          (if sq.role == .left then ds.st.a0CorruptAtAccept else ds.st.b0CorruptAtAccept)
        else (if sq.role == .left then ds.st.a1CorruptAtAccept else ds.st.b1CorruptAtAccept)
      if ready then
        if sq.stage != ctx.stage || corruptAtAcc then pure ([], { ds with aborted := true })
        else
          pure (encSilentOption encBits (some ctx.wWord),
            { ds with
              st := { ds.st with tested := true, testRole := sq.role, testStage := sq.stage } })
      else pure ([], ds)

/-- Probabilistic polynomial-time oracle handler for `mskeToDDH`: embeds `(u, v, w)` into
`ctx.stage`, executes the other stage and all `corrupt` queries honestly with real keys, and aborts
only on events that falsify `mskeFreshBool` for `ctx.stage` or constitute a signature forgery. -/
@[expose] noncomputable def mskeDDHHandler (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (ctx : MSKEDDHSimCtx F) (q : MSKEOp × List Bool) (ds : MSKEDDHSimState) :
    ProbComp (List Bool × MSKEDDHSimState) :=
  if ds.aborted then pure ([], ds)
  else if q.1 == .getParams || q.1 == .sendStage0Init ||
      q.1 == .sendStage0Respond || q.1 == .sendStage0Finish then
    mskeDDHStage0Handler F S ctx q ds
  else if q.1 == .sendStage1Init || q.1 == .sendStage1Respond || q.1 == .sendStage1Finish then
    mskeDDHStage1Handler F S ctx q ds
  else
    mskeDDHOracleHandler F ctx q ds

/-- **Stage-indexed DDH distinguisher for `twoStageSignedDH`**: generates real long-term keys
`(pkA, skA)` and `(pkB, skB)` so post-acceptance `corrupt` queries are answered honestly, embeds
the DDH challenge `(u, v, w)` into `stage` (`0` or `1`), runs the other stage honestly so
cross-stage `revealStage` queries are answered honestly, and accepts when the adversary outputs
`true` on a non-aborted, tested, `mskeFreshBool` execution testing `stage`. -/
@[expose] noncomputable def mskeToDDH (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (stage : Fin 2) (adversary : MSKEAdversary) : F.DDHDistinguisher :=
  fun n d u v w => do
    let (pkA, skA) ← S.keyGen n
    let (pkB, skB) ← S.keyGen n
    let ctx : MSKEDDHSimCtx F :=
      ⟨n, d, stage, pkA, skA, pkB, skB, F.encode d u, F.encode d v, F.encode d w⟩
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (fun q ds => mskeDDHHandler F S ctx q ds))
      (adversary n [])).run {}
    pure (out.1 && !out.2.aborted && out.2.st.tested && mskeFreshBool out.2.st &&
      (out.2.st.testStage == stage))

/-! ### Uniform strict PPT certificate (`isPPT_mskeToDDH`) -/

private theorem computableInPolyTime_mskeOp_beq (o : MSKEOp) :
    ComputableInPolyTime (fun b : MSKEOp => b == o) (encFinEnum MSKEOp) encBool :=
  ComputableInPolyTime.beq (encA := encFinEnum MSKEOp) ComputableInPolyTime.id'
    (ComputableInPolyTime.const o)

private theorem computableInPolyTime_fin2_beq (k : Fin 2) :
    ComputableInPolyTime (fun s : Fin 2 => s == k) encFin2 encBool :=
  ComputableInPolyTime.beq (encA := encFin2) ComputableInPolyTime.id'
    (ComputableInPolyTime.const k)

private theorem computableInPolyTime_fin2_bne :
    ComputableInPolyTime (fun p : Fin 2 × Fin 2 => p.1 != p.2)
      (encProd encFin2 encFin2) encBool := by
  have hEq : (fun p : Fin 2 × Fin 2 => p.1 != p.2) = fun p => !(p.1 == p.2) := by
    funext p; simp [bne]
  rw [hEq]
  exact (ComputableInPolyTime.of_finite Bool.not).comp
    (ComputableInPolyTime.beq (encA := encProd encFin2 encFin2)
      (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))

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

private theorem length_encMSKEDDHSimState_eq (ds : MSKEDDHSimState) :
    (encMSKEDDHSimState ds).length = 2 * (encMSKEState ds.st).length + 2 := by
  have hb : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
  simp only [encMSKEDDHSimState_apply, length_encProd, hb]

private theorem length_encMSKEAuthPayload_le (p : MSKEAuthPayload) :
    (encMSKEAuthPayload p).length ≤
      2 * (p.pkA.length + p.pkB.length + p.bindShare.length + p.shareA.length + p.shareB.length) +
        32 := by
  have htag : (encFinEnum MSKEAuthTag p.tag).length ≤ 8 := by cases p.tag <;> decide
  simp only [encMSKEAuthPayload_apply, length_encProd, encBits_apply]
  omega

private theorem length_encMSKEWireMsg_eq (w : MSKEWireMsg) :
    (encMSKEWireMsg w).length = 2 * w.share.length + 1 + w.sig.length := by
  simp only [encMSKEWireMsg_apply, length_encProd, encBits_apply]

private theorem computableInPolyTime_mskeFreshBool :
    ComputableInPolyTime mskeFreshBool encMSKEState encBool := by
  have _ := computableInPolyTime_fin2_beq 0
  have _ : ComputableInPolyTime (fun r : Role => r == .left) encRole encBool :=
    ComputableInPolyTime.beq (encA := encRole) ComputableInPolyTime.id'
      (ComputableInPolyTime.const _)
  realize_ppt [mskeFreshBool]

private theorem isPPTOn_mskeDDHHandler (F : PrimeOrderGroupFamily) (S : WordSignatureScheme) :
    IsPPTOn
      (encHandlerCall (encMSKEDDHSimCtx F) (encFinEnum MSKEOp) encMSKEDDHSimState)
      (encProd encBits encMSKEDDHSimState)
      (fun ⟨ctx, q, ds⟩ => mskeDDHHandler F S ctx q ds) := by
  have _ := decMSKEWireMsg.computableInPolyTime
  have _ := decMSKEStageQuery.computableInPolyTime
  have _ := decRole.computableInPolyTime
  have _ := F.computableInPolyTime_smul
  have _ : ComputableInPolyTime (fun d : F.Desc => F.encode d (F.generator d))
      F.encDesc encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_generator ComputableInPolyTime.id'
  have _ : IsPPTOn (encProd encUnary F.encDesc) encNat fun p => F.sampleExp p.1 p.2 :=
    F.isPPTOn_sampleExp (ComputableInPolyTime.fst encUnary F.encDesc)
      (ComputableInPolyTime.snd encUnary F.encDesc)
  have _ := S.sign_ppt
  have _ := S.verify_polyTime
  have _ := computableInPolyTime_mskeOp_beq .getParams
  have _ := computableInPolyTime_mskeOp_beq .sendStage0Init
  have _ := computableInPolyTime_mskeOp_beq .sendStage0Respond
  have _ := computableInPolyTime_mskeOp_beq .sendStage0Finish
  have _ := computableInPolyTime_mskeOp_beq .sendStage1Init
  have _ := computableInPolyTime_mskeOp_beq .sendStage1Respond
  have _ := computableInPolyTime_mskeOp_beq .sendStage1Finish
  have _ := computableInPolyTime_mskeOp_beq .revealStage
  have _ := computableInPolyTime_mskeOp_beq .corrupt
  have _ := computableInPolyTime_fin2_beq 0
  have _ := computableInPolyTime_fin2_beq 1
  have _ := computableInPolyTime_fin2_bne
  have _ := computableInPolyTime_bits_bne
  have _ : ComputableInPolyTime (fun r : Role => r == .left) encRole encBool :=
    ComputableInPolyTime.beq (encA := encRole) ComputableInPolyTime.id'
      (ComputableInPolyTime.const _)
  have _ : ComputableInPolyTime (fun w : List Bool => ofBits w) encBits encNat :=
    Decoder.nat.computableInPolyTime
  have _ : ComputableInPolyTime (fun x : ℕ => encNat x) encNat encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun b : Bool => encBool b) encBool encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun o : Option (List Bool) => encSilentOption encBits o)
      (encSilentOption encBits) encBits :=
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
  have hS0 : IsPPTOn
      (encHandlerCall (encMSKEDDHSimCtx F) (encFinEnum MSKEOp) encMSKEDDHSimState)
      (encProd encBits encMSKEDDHSimState)
      (fun ⟨ctx, q, ds⟩ => mskeDDHStage0Handler F S ctx q ds) := by
    unfold mskeDDHStage0Handler; realize_ppt
  have hS1 : IsPPTOn
      (encHandlerCall (encMSKEDDHSimCtx F) (encFinEnum MSKEOp) encMSKEDDHSimState)
      (encProd encBits encMSKEDDHSimState)
      (fun ⟨ctx, q, ds⟩ => mskeDDHStage1Handler F S ctx q ds) := by
    unfold mskeDDHStage1Handler; realize_ppt
  have hOr : IsPPTOn
      (encHandlerCall (encMSKEDDHSimCtx F) (encFinEnum MSKEOp) encMSKEDDHSimState)
      (encProd encBits encMSKEDDHSimState)
      (fun ⟨ctx, q, ds⟩ => mskeDDHOracleHandler F ctx q ds) := by
    unfold mskeDDHOracleHandler; realize_ppt
  have _ := hS0
  have _ := hS1
  have _ := hOr
  unfold mskeDDHHandler
  realize_ppt

private def mskeDDHInv {F : PrimeOrderGroupFamily} (expCap shareCap : MSKEDDHSimCtx F → ℕ)
    (ctx : MSKEDDHSimCtx F) (ds : MSKEDDHSimState) : Prop :=
  (ds.st.a0Init = true →
    (ctx.stage ≠ 0 → ds.st.a0Eph.length ≤ expCap ctx) ∧
    (decMSKEWireMsg.decode ds.st.a0Sent).share.length ≤ shareCap ctx) ∧
  (ds.st.a0Fin = true → ds.st.a0Init = true) ∧
  (ds.st.b0Fin = true →
    (decMSKEWireMsg.decode ds.st.b0Sent).share.length ≤ shareCap ctx) ∧
  (ds.st.a1Init = true →
    ds.st.a0Fin = true ∧ (ctx.stage ≠ 1 → ds.st.a1Eph.length ≤ expCap ctx))

private theorem mskeDDH_preserve_stage0 {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    (expCap ofExpCap genCap shareCap pkCap : MSKEDDHSimCtx F → ℕ)
    (smulCap : MSKEDDHSimCtx F → ℕ → ℕ → ℕ) (wireCap : ℕ → ℕ)
    (payCap sigCap : MSKEDDHSimCtx F → ℕ → ℕ) (growth : MSKEDDHSimCtx F → List Bool → ℕ)
    (hExp : ∀ ctx x, x ∈ (ProbComp.eval (F.sampleExp ctx.n ctx.d)).support →
      (encNat x).length ≤ expCap ctx)
    (hSmul : ∀ ctx e x {eLen xLen}, (encNat e).length ≤ eLen → x.length ≤ xLen →
      (F.smul (ctx.d, e, x)).length ≤ smulCap ctx eLen xLen)
    (hGen : ∀ ctx, (F.encode ctx.d (F.generator ctx.d)).length ≤ genCap ctx)
    (hShare : ∀ ctx, smulCap ctx (expCap ctx) (genCap ctx) + ctx.uWord.length + ctx.vWord.length ≤
      shareCap ctx)
    (hWire : ∀ w, (decMSKEWireMsg.decode w).share.length ≤ wireCap w.length)
    (hSign : ∀ ctx sk p sig {wLen}, sk.length ≤ pkCap ctx → p.length ≤ payCap ctx wLen →
      sig ∈ (ProbComp.eval (S.sign sk p)).support → sig.length ≤ sigCap ctx wLen)
    (hPk : ∀ ctx, ctx.skA.length ≤ pkCap ctx ∧ ctx.skB.length ≤ pkCap ctx)
    (hOf : ∀ ctx bits, bits.length ≤ expCap ctx → (encNat (ofBits bits)).length ≤ ofExpCap ctx)
    (hPay : ∀ ctx wLen tag b sA sB, b.length ≤ shareCap ctx →
      sA.length ≤ shareCap ctx + wireCap wLen → sB.length ≤ shareCap ctx + wireCap wLen →
      (encMSKEAuthPayload ⟨tag, ctx.pkA, ctx.pkB, b, sA, sB⟩).length ≤ payCap ctx wLen)
    (hGrow : ∀ ctx w, 32 * (expCap ctx + shareCap ctx + ctx.wWord.length +
      smulCap ctx (expCap ctx + ofExpCap ctx) (wireCap w.length) +
      payCap ctx w.length + sigCap ctx w.length + wireCap w.length + w.length + 40) ≤
      growth ctx w)
    (ctx : MSKEDDHSimCtx F) (op : MSKEOp) (req : List Bool) (ds : MSKEDDHSimState)
    (hinv : mskeDDHInv expCap shareCap ctx ds)
    (res : List Bool × MSKEDDHSimState)
    (hres : res ∈ (ProbComp.eval (mskeDDHStage0Handler F S ctx (op, req) ds)).support) :
    mskeDDHInv expCap shareCap ctx res.2 ∧
      (encMSKEDDHSimState res.2).length ≤ (encMSKEDDHSimState ds).length + growth ctx req := by
  obtain ⟨hA0, hA0f, hB0, hA1⟩ := hinv
  have hSame : mskeDDHInv expCap shareCap ctx ds := ⟨hA0, hA0f, hB0, hA1⟩
  have hG := hGrow ctx req
  have hSh := hShare ctx
  have ⟨hskA, hskB⟩ := hPk ctx
  dsimp only [mskeDDHStage0Handler] at hres
  by_cases hop0 : (op == .getParams) = true
  · rw [ite_eq_left hop0] at hres
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
    exact ⟨hSame, Nat.le_add_right _ _⟩
  · rw [ite_eq_right hop0] at hres
    by_cases hop1 : (op == .sendStage0Init) = true
    · rw [ite_eq_left hop1] at hres
      by_cases hi : ds.st.a0Init = true
      · rw [ite_eq_left hi] at hres
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
        exact ⟨hSame, Nat.le_add_right _ _⟩
      · rw [ite_eq_right hi] at hres
        by_cases hs0 : (ctx.stage == 0) = true
        · rw [ite_eq_left hs0] at hres
          simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff] at hres
          rcases hres with ⟨sig, hsig, rfl⟩
          have huL : ctx.uWord.length ≤ shareCap ctx := by omega
          have hpL := hPay ctx req.length .stage0Init [] ctx.uWord [] (by simp)
            (huL.trans (Nat.le_add_right _ _)) (by simp)
          have hsigL := hSign ctx ctx.skA _ sig hskA hpL hsig
          have hst0 : ctx.stage = 0 := beq_iff_eq.mp hs0
          refine ⟨⟨fun _ => ⟨fun hne => (hne hst0).elim,
            by dsimp only; rw [decMSKEWireMsg.decode_enc]; exact huL⟩,
            fun _ => rfl, hB0, hA1⟩, ?_⟩
          simp only [length_encMSKEDDHSimState_eq, length_encMSKEState_eq, length_encMSKEWireMsg_eq]
          omega
        · rw [ite_eq_right hs0] at hres
          simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff] at hres
          rcases hres with ⟨x, hx, sig, hsig, rfl⟩
          have hxL := hExp ctx x hx
          have hshL : (F.smul (ctx.d, x, F.encode ctx.d (F.generator ctx.d))).length ≤
              shareCap ctx := (hSmul ctx x _ hxL (hGen ctx)).trans (by omega)
          have hpL := hPay ctx req.length .stage0Init [] _ [] (by simp)
            (hshL.trans (Nat.le_add_right _ _)) (by simp)
          have hsigL := hSign ctx ctx.skA _ sig hskA hpL hsig
          refine ⟨⟨fun _ => ⟨fun _ => hxL,
            by dsimp only; rw [decMSKEWireMsg.decode_enc]; exact hshL⟩,
            fun _ => rfl, hB0, hA1⟩, ?_⟩
          simp only [length_encMSKEDDHSimState_eq, length_encMSKEState_eq, length_encMSKEWireMsg_eq]
          omega
    · rw [ite_eq_right hop1] at hres
      by_cases hop2 : (op == .sendStage0Respond) = true
      · rw [ite_eq_left hop2] at hres
        by_cases hb : ds.st.b0Fin = true
        · rw [ite_eq_left hb] at hres
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
          exact ⟨hSame, Nat.le_add_right _ _⟩
        · rw [ite_eq_right hb] at hres
          by_cases hv : (encMSKEWireMsg (decMSKEWireMsg.decode req) == req &&
              S.verify ctx.pkA (encMSKEAuthPayload ⟨.stage0Init, ctx.pkA, ctx.pkB, [],
                (decMSKEWireMsg.decode req).share, []⟩)
                (decMSKEWireMsg.decode req).sig) = true
          · rw [ite_eq_left hv] at hres
            by_cases hs0 : (ctx.stage == 0) = true
            · rw [ite_eq_left hs0] at hres
              by_cases hfg : (!ds.st.corruptA && (!ds.st.a0Init ||
                  (decMSKEWireMsg.decode req).share !=
                    (decMSKEWireMsg.decode ds.st.a0Sent).share)) = true
              · rw [ite_eq_left hfg] at hres
                simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
                exact ⟨hSame, Nat.le_add_right _ _⟩
              · rw [ite_eq_right hfg] at hres
                by_cases hab2 : (ds.st.corruptA || ds.st.corruptB) = true
                · rw [ite_eq_left hab2] at hres
                  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
                  refine ⟨hSame, ?_⟩
                  simp only [length_encMSKEDDHSimState_eq, length_encMSKEState_eq]; omega
                · rw [ite_eq_right hab2] at hres
                  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
                    PMF.mem_support_pure_iff] at hres
                  rcases hres with ⟨sig, hsig, rfl⟩
                  have huL : ctx.uWord.length ≤ shareCap ctx := by omega
                  have hvL : ctx.vWord.length ≤ shareCap ctx := by omega
                  have hpL := hPay ctx req.length .stage0Respond [] ctx.uWord ctx.vWord
                    (by simp) (huL.trans (Nat.le_add_right _ _)) (hvL.trans (Nat.le_add_right _ _))
                  have hsigL := hSign ctx ctx.skB _ sig hskB hpL hsig
                  refine ⟨⟨hA0, hA0f,
                    fun _ => by dsimp only; rw [decMSKEWireMsg.decode_enc]; exact hvL, hA1⟩, ?_⟩
                  simp only [length_encMSKEDDHSimState_eq, length_encMSKEState_eq,
                    length_encMSKEWireMsg_eq]; omega
            · rw [ite_eq_right hs0] at hres
              by_cases hfg : (!ds.st.corruptA && (!ds.st.a0Init ||
                  (decMSKEWireMsg.decode req).share !=
                    (decMSKEWireMsg.decode ds.st.a0Sent).share)) = true
              · rw [ite_eq_left hfg] at hres
                simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
                exact ⟨hSame, Nat.le_add_right _ _⟩
              · rw [ite_eq_right hfg] at hres
                simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
                  PMF.mem_support_pure_iff] at hres
                rcases hres with ⟨y, hy, sig, hsig, rfl⟩
                have hyL := hExp ctx y hy
                have hshL : (F.smul (ctx.d, y, F.encode ctx.d (F.generator ctx.d))).length ≤
                    shareCap ctx := (hSmul ctx y _ hyL (hGen ctx)).trans (by omega)
                have hwS := hWire req
                have hkL : (F.smul (ctx.d, y, (decMSKEWireMsg.decode req).share)).length ≤
                    smulCap ctx (expCap ctx + ofExpCap ctx) (wireCap req.length) :=
                  hSmul ctx y _ (hyL.trans (Nat.le_add_right _ _)) hwS
                have hpL := hPay ctx req.length .stage0Respond []
                  (decMSKEWireMsg.decode req).share _ (by simp)
                  (hwS.trans (Nat.le_add_left _ _)) (hshL.trans (Nat.le_add_right _ _))
                have hsigL := hSign ctx ctx.skB _ sig hskB hpL hsig
                refine ⟨⟨hA0, hA0f,
                  fun _ => by dsimp only; rw [decMSKEWireMsg.decode_enc]; exact hshL, hA1⟩, ?_⟩
                simp only [length_encMSKEDDHSimState_eq, length_encMSKEState_eq,
                  length_encMSKEWireMsg_eq]; omega
          · rw [ite_eq_right hv] at hres
            simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
            exact ⟨hSame, Nat.le_add_right _ _⟩
      · rw [ite_eq_right hop2] at hres
        by_cases hg : (!ds.st.a0Init || ds.st.a0Fin) = true
        · rw [ite_eq_left hg] at hres
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
          exact ⟨hSame, Nat.le_add_right _ _⟩
        · rw [ite_eq_right hg] at hres
          have ha0i : ds.st.a0Init = true := by cases h : ds.st.a0Init <;> simp_all
          by_cases hv : (encMSKEWireMsg (decMSKEWireMsg.decode req) == req &&
              S.verify ctx.pkB (encMSKEAuthPayload ⟨.stage0Respond, ctx.pkA, ctx.pkB, [],
                (decMSKEWireMsg.decode ds.st.a0Sent).share,
                (decMSKEWireMsg.decode req).share⟩)
                (decMSKEWireMsg.decode req).sig) = true
          · rw [ite_eq_left hv] at hres
            by_cases hs0 : (ctx.stage == 0) = true
            · rw [ite_eq_left hs0] at hres
              split_ifs at hres <;>
                (simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
                 refine ⟨⟨hA0, fun _ => ha0i, hB0,
                   fun h => ⟨by first | rfl | exact (hA1 h).1, (hA1 h).2⟩⟩, ?_⟩
                 simp only [length_encMSKEDDHSimState_eq, length_encMSKEState_eq]; omega)
            · rw [ite_eq_right hs0] at hres
              have hne0 : ctx.stage ≠ 0 := fun h => hs0 (beq_iff_eq.mpr h)
              have heph0 := (hA0 ha0i).1 hne0
              have hwS := hWire req
              have hkL : (F.smul (ctx.d, ofBits ds.st.a0Eph,
                  (decMSKEWireMsg.decode req).share)).length ≤
                  smulCap ctx (expCap ctx + ofExpCap ctx) (wireCap req.length) :=
                hSmul ctx _ _ ((hOf ctx _ heph0).trans (Nat.le_add_left _ _)) hwS
              split_ifs at hres <;>
                (simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
                 refine ⟨⟨hA0, fun _ => ha0i, hB0,
                   fun h => ⟨by first | rfl | exact (hA1 h).1, (hA1 h).2⟩⟩, ?_⟩
                 simp only [length_encMSKEDDHSimState_eq, length_encMSKEState_eq]; omega)
          · rw [ite_eq_right hv] at hres
            simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
            exact ⟨hSame, Nat.le_add_right _ _⟩

private theorem mskeDDH_preserve_stage1 {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    (expCap ofExpCap genCap shareCap pkCap : MSKEDDHSimCtx F → ℕ)
    (smulCap : MSKEDDHSimCtx F → ℕ → ℕ → ℕ) (wireCap : ℕ → ℕ)
    (payCap sigCap : MSKEDDHSimCtx F → ℕ → ℕ) (growth : MSKEDDHSimCtx F → List Bool → ℕ)
    (hExp : ∀ ctx x, x ∈ (ProbComp.eval (F.sampleExp ctx.n ctx.d)).support →
      (encNat x).length ≤ expCap ctx)
    (hSmul : ∀ ctx e x {eLen xLen}, (encNat e).length ≤ eLen → x.length ≤ xLen →
      (F.smul (ctx.d, e, x)).length ≤ smulCap ctx eLen xLen)
    (hGen : ∀ ctx, (F.encode ctx.d (F.generator ctx.d)).length ≤ genCap ctx)
    (hShare : ∀ ctx, smulCap ctx (expCap ctx) (genCap ctx) + ctx.uWord.length + ctx.vWord.length ≤
      shareCap ctx)
    (hWire : ∀ w, (decMSKEWireMsg.decode w).share.length ≤ wireCap w.length)
    (hSign : ∀ ctx sk p sig {wLen}, sk.length ≤ pkCap ctx → p.length ≤ payCap ctx wLen →
      sig ∈ (ProbComp.eval (S.sign sk p)).support → sig.length ≤ sigCap ctx wLen)
    (hPk : ∀ ctx, ctx.skA.length ≤ pkCap ctx ∧ ctx.skB.length ≤ pkCap ctx)
    (hOf : ∀ ctx bits, bits.length ≤ expCap ctx → (encNat (ofBits bits)).length ≤ ofExpCap ctx)
    (hPay : ∀ ctx wLen tag b sA sB, b.length ≤ shareCap ctx →
      sA.length ≤ shareCap ctx + wireCap wLen → sB.length ≤ shareCap ctx + wireCap wLen →
      (encMSKEAuthPayload ⟨tag, ctx.pkA, ctx.pkB, b, sA, sB⟩).length ≤ payCap ctx wLen)
    (hGrow : ∀ ctx w, 32 * (expCap ctx + shareCap ctx + ctx.wWord.length +
      smulCap ctx (expCap ctx + ofExpCap ctx) (wireCap w.length) +
      payCap ctx w.length + sigCap ctx w.length + wireCap w.length + w.length + 40) ≤
      growth ctx w)
    (ctx : MSKEDDHSimCtx F) (op : MSKEOp) (req : List Bool) (ds : MSKEDDHSimState)
    (hinv : mskeDDHInv expCap shareCap ctx ds)
    (res : List Bool × MSKEDDHSimState)
    (hres : res ∈ (ProbComp.eval (mskeDDHStage1Handler F S ctx (op, req) ds)).support) :
    mskeDDHInv expCap shareCap ctx res.2 ∧
      (encMSKEDDHSimState res.2).length ≤ (encMSKEDDHSimState ds).length + growth ctx req := by
  obtain ⟨hA0, hA0f, hB0, hA1⟩ := hinv
  have hSame : mskeDDHInv expCap shareCap ctx ds := ⟨hA0, hA0f, hB0, hA1⟩
  have hG := hGrow ctx req
  have hSh := hShare ctx
  have ⟨hskA, hskB⟩ := hPk ctx
  dsimp only [mskeDDHStage1Handler] at hres
  by_cases hop0 : (op == .sendStage1Init) = true
  · rw [ite_eq_left hop0] at hres
    by_cases hg : (!ds.st.a0Fin || ds.st.a1Init) = true
    · rw [ite_eq_left hg] at hres
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
      exact ⟨hSame, Nat.le_add_right _ _⟩
    · rw [ite_eq_right hg] at hres
      have ha0f : ds.st.a0Fin = true := by cases h : ds.st.a0Fin <;> simp_all
      have hsh0 := (hA0 (hA0f ha0f)).2
      by_cases hs1 : (ctx.stage == 1) = true
      · rw [ite_eq_left hs1] at hres
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hres
        rcases hres with ⟨sig, hsig, rfl⟩
        have huL : ctx.uWord.length ≤ shareCap ctx := by omega
        have hpL := hPay ctx req.length .stage1Init
          (decMSKEWireMsg.decode ds.st.a0Sent).share ctx.uWord []
          hsh0 (huL.trans (Nat.le_add_right _ _)) (by simp)
        have hsigL := hSign ctx ctx.skA _ sig hskA hpL hsig
        have hst1 : ctx.stage = 1 := beq_iff_eq.mp hs1
        refine ⟨⟨hA0, hA0f, hB0, fun _ => ⟨ha0f, fun hne => (hne hst1).elim⟩⟩, ?_⟩
        simp only [length_encMSKEDDHSimState_eq, length_encMSKEState_eq, length_encMSKEWireMsg_eq]
        omega
      · rw [ite_eq_right hs1] at hres
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hres
        rcases hres with ⟨x, hx, sig, hsig, rfl⟩
        have hxL := hExp ctx x hx
        have hshL : (F.smul (ctx.d, x, F.encode ctx.d (F.generator ctx.d))).length ≤
            shareCap ctx := (hSmul ctx x _ hxL (hGen ctx)).trans (by omega)
        have hpL := hPay ctx req.length .stage1Init
          (decMSKEWireMsg.decode ds.st.a0Sent).share _ []
          hsh0 (hshL.trans (Nat.le_add_right _ _)) (by simp)
        have hsigL := hSign ctx ctx.skA _ sig hskA hpL hsig
        refine ⟨⟨hA0, hA0f, hB0, fun _ => ⟨ha0f, fun _ => hxL⟩⟩, ?_⟩
        simp only [length_encMSKEDDHSimState_eq, length_encMSKEState_eq, length_encMSKEWireMsg_eq]
        omega
  · rw [ite_eq_right hop0] at hres
    by_cases hop1 : (op == .sendStage1Respond) = true
    · rw [ite_eq_left hop1] at hres
      by_cases hg : (!ds.st.b0Fin || ds.st.b1Fin) = true
      · rw [ite_eq_left hg] at hres
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
        exact ⟨hSame, Nat.le_add_right _ _⟩
      · rw [ite_eq_right hg] at hres
        have hb0f : ds.st.b0Fin = true := by cases h : ds.st.b0Fin <;> simp_all
        have hshB0 := hB0 hb0f
        by_cases hv : (encMSKEWireMsg (decMSKEWireMsg.decode req) == req &&
            S.verify ctx.pkA (encMSKEAuthPayload ⟨.stage1Init, ctx.pkA, ctx.pkB,
              (decMSKEWireMsg.decode ds.st.b0Recv).share,
              (decMSKEWireMsg.decode req).share, []⟩)
              (decMSKEWireMsg.decode req).sig) = true
        · rw [ite_eq_left hv] at hres
          by_cases hs1 : (ctx.stage == 1) = true
          · rw [ite_eq_left hs1] at hres
            by_cases hfg : (!ds.st.corruptA && (!ds.st.a1Init ||
                (decMSKEWireMsg.decode ds.st.b0Recv).share !=
                  (decMSKEWireMsg.decode ds.st.a0Sent).share ||
                (decMSKEWireMsg.decode req).share !=
                  (decMSKEWireMsg.decode ds.st.a1Sent).share)) = true
            · rw [ite_eq_left hfg] at hres
              simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
              exact ⟨hSame, Nat.le_add_right _ _⟩
            · rw [ite_eq_right hfg] at hres
              by_cases hab2 : (ds.st.corruptA || ds.st.corruptB) = true
              · rw [ite_eq_left hab2] at hres
                simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
                refine ⟨hSame, ?_⟩
                simp only [length_encMSKEDDHSimState_eq, length_encMSKEState_eq]; omega
              · rw [ite_eq_right hab2] at hres
                simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
                  PMF.mem_support_pure_iff] at hres
                rcases hres with ⟨sig, hsig, rfl⟩
                have huL : ctx.uWord.length ≤ shareCap ctx := by omega
                have hvL : ctx.vWord.length ≤ shareCap ctx := by omega
                have hpL := hPay ctx req.length .stage1Respond
                  (decMSKEWireMsg.decode ds.st.b0Sent).share ctx.uWord ctx.vWord
                  hshB0 (huL.trans (Nat.le_add_right _ _)) (hvL.trans (Nat.le_add_right _ _))
                have hsigL := hSign ctx ctx.skB _ sig hskB hpL hsig
                refine ⟨hSame, ?_⟩
                simp only [length_encMSKEDDHSimState_eq, length_encMSKEState_eq,
                  length_encMSKEWireMsg_eq]; omega
          · rw [ite_eq_right hs1] at hres
            by_cases hfg : (!ds.st.corruptA && (!ds.st.a1Init ||
                (decMSKEWireMsg.decode ds.st.b0Recv).share !=
                  (decMSKEWireMsg.decode ds.st.a0Sent).share ||
                (decMSKEWireMsg.decode req).share !=
                  (decMSKEWireMsg.decode ds.st.a1Sent).share)) = true
            · rw [ite_eq_left hfg] at hres
              simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
              exact ⟨hSame, Nat.le_add_right _ _⟩
            · rw [ite_eq_right hfg] at hres
              simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
                PMF.mem_support_pure_iff] at hres
              rcases hres with ⟨y, hy, sig, hsig, rfl⟩
              have hyL := hExp ctx y hy
              have hshL : (F.smul (ctx.d, y, F.encode ctx.d (F.generator ctx.d))).length ≤
                  shareCap ctx := (hSmul ctx y _ hyL (hGen ctx)).trans (by omega)
              have hwS := hWire req
              have hkL : (F.smul (ctx.d, y, (decMSKEWireMsg.decode req).share)).length ≤
                  smulCap ctx (expCap ctx + ofExpCap ctx) (wireCap req.length) :=
                hSmul ctx y _ (hyL.trans (Nat.le_add_right _ _)) hwS
              have hpL := hPay ctx req.length .stage1Respond
                (decMSKEWireMsg.decode ds.st.b0Sent).share (decMSKEWireMsg.decode req).share _
                hshB0 (hwS.trans (Nat.le_add_left _ _)) (hshL.trans (Nat.le_add_right _ _))
              have hsigL := hSign ctx ctx.skB _ sig hskB hpL hsig
              refine ⟨hSame, ?_⟩
              simp only [length_encMSKEDDHSimState_eq, length_encMSKEState_eq,
                length_encMSKEWireMsg_eq]; omega
        · rw [ite_eq_right hv] at hres
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
          exact ⟨hSame, Nat.le_add_right _ _⟩
    · rw [ite_eq_right hop1] at hres
      by_cases hg : (!ds.st.a1Init || ds.st.a1Fin) = true
      · rw [ite_eq_left hg] at hres
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
        exact ⟨hSame, Nat.le_add_right _ _⟩
      · rw [ite_eq_right hg] at hres
        have ha1i : ds.st.a1Init = true := by cases h : ds.st.a1Init <;> simp_all
        by_cases hv : (encMSKEWireMsg (decMSKEWireMsg.decode req) == req &&
            S.verify ctx.pkB (encMSKEAuthPayload ⟨.stage1Respond, ctx.pkA, ctx.pkB,
              (decMSKEWireMsg.decode ds.st.a0Recv).share,
              (decMSKEWireMsg.decode ds.st.a1Sent).share,
              (decMSKEWireMsg.decode req).share⟩)
              (decMSKEWireMsg.decode req).sig) = true
        · rw [ite_eq_left hv] at hres
          by_cases hs1 : (ctx.stage == 1) = true
          · rw [ite_eq_left hs1] at hres
            split_ifs at hres <;>
              (simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
               refine ⟨hSame, ?_⟩
               simp only [length_encMSKEDDHSimState_eq, length_encMSKEState_eq]; omega)
          · rw [ite_eq_right hs1] at hres
            have hne1 : ctx.stage ≠ 1 := fun h => hs1 (beq_iff_eq.mpr h)
            have heph1 := (hA1 ha1i).2 hne1
            have hwS := hWire req
            have hkL : (F.smul (ctx.d, ofBits ds.st.a1Eph,
                (decMSKEWireMsg.decode req).share)).length ≤
                smulCap ctx (expCap ctx + ofExpCap ctx) (wireCap req.length) :=
              hSmul ctx _ _ ((hOf ctx _ heph1).trans (Nat.le_add_left _ _)) hwS
            split_ifs at hres <;>
              (simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
               refine ⟨hSame, ?_⟩
               simp only [length_encMSKEDDHSimState_eq, length_encMSKEState_eq]; omega)
        · rw [ite_eq_right hv] at hres
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
          exact ⟨hSame, Nat.le_add_right _ _⟩

/-- `mskeToDDH` is uniform strict PPT whenever `adversary` is oracle-PPT. -/
theorem isPPT_mskeToDDH (F : PrimeOrderGroupFamily) (S : WordSignatureScheme) (stage : Fin 2)
    (adversary : MSKEAdversary) (hadv : IsOraclePPT encBool adversary) :
    (mskeToDDH F S stage adversary).IsPPT := by
  have hhandler := isPPTOn_mskeDDHHandler F S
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
  obtain ⟨cW, dW, hWireLen⟩ := decMSKEWireMsg.computableInPolyTime.isPPTOn.length_le
  obtain ⟨cN, dN, hOfLen⟩ := Decoder.nat.computableInPolyTime.isPPTOn.length_le
  let expCap (ctx : MSKEDDHSimCtx F) : ℕ :=
    cE * (2 * ctx.n + 1 + (F.encDesc ctx.d).length + 1) ^ dE
  let ofExpCap (ctx : MSKEDDHSimCtx F) : ℕ := cN * (expCap ctx + 1) ^ dN
  let genCap (ctx : MSKEDDHSimCtx F) : ℕ := cG * ((F.encDesc ctx.d).length + 1) ^ dG
  let smulCap (ctx : MSKEDDHSimCtx F) (eLen xLen : ℕ) : ℕ :=
    cM * (2 * (F.encDesc ctx.d).length + 2 * eLen + xLen + 4) ^ dM
  let shareCap (ctx : MSKEDDHSimCtx F) : ℕ :=
    smulCap ctx (expCap ctx) (genCap ctx) + ctx.uWord.length + ctx.vWord.length
  let wireCap (L : ℕ) : ℕ := cW * (L + 1) ^ dW
  let pkCap (ctx : MSKEDDHSimCtx F) : ℕ :=
    ctx.pkA.length + ctx.skA.length + ctx.pkB.length + ctx.skB.length
  let payCap (ctx : MSKEDDHSimCtx F) (wLen : ℕ) : ℕ :=
    2 * (pkCap ctx + 3 * shareCap ctx + 2 * wireCap wLen) + 64
  let sigCap (ctx : MSKEDDHSimCtx F) (wLen : ℕ) : ℕ :=
    cS * (2 * pkCap ctx + payCap ctx wLen + 4) ^ dS
  let growth (ctx : MSKEDDHSimCtx F) (w : List Bool) : ℕ :=
    32 * (expCap ctx + shareCap ctx + ctx.wWord.length +
      smulCap ctx (expCap ctx + ofExpCap ctx) (wireCap w.length) +
      payCap ctx w.length + sigCap ctx w.length + wireCap w.length + w.length + 40)
  have hExp (ctx : MSKEDDHSimCtx F) (x : ℕ)
      (hx : x ∈ (ProbComp.eval (F.sampleExp ctx.n ctx.d)).support) :
      (encNat x).length ≤ expCap ctx := by
    have h := hExpLen (ctx.n, ctx.d) x hx
    simpa only [length_encProd, encUnary_apply, List.length_replicate] using h
  have hSmul (ctx : MSKEDDHSimCtx F) (e : ℕ) (x : List Bool)
      {eLen xLen : ℕ} (he : (encNat e).length ≤ eLen) (hx : x.length ≤ xLen) :
      (F.smul (ctx.d, e, x)).length ≤ smulCap ctx eLen xLen := by
    have h1 := hSmulLen (ctx.d, e, x) (F.smul (ctx.d, e, x)) (by simp)
    refine h1.trans (Nat.mul_le_mul_left cM (Nat.pow_le_pow_left ?_ dM))
    enc_len
  have hGenB (ctx : MSKEDDHSimCtx F) :
      (F.encode ctx.d (F.generator ctx.d)).length ≤ genCap ctx :=
    hGenLen ctx.d (F.encode ctx.d (F.generator ctx.d)) (by simp)
  have hWire (w : List Bool) : (decMSKEWireMsg.decode w).share.length ≤ wireCap w.length := by
    have h1 := hWireLen w (decMSKEWireMsg.decode w) (by simp)
    simp only [encBits_apply, length_encMSKEWireMsg_eq] at h1
    dsimp only [wireCap]; omega
  have hSign (ctx : MSKEDDHSimCtx F) (sk p sig : List Bool) {wLen : ℕ}
      (hsk : sk.length ≤ pkCap ctx) (hp : p.length ≤ payCap ctx wLen)
      (hsig : sig ∈ (ProbComp.eval (S.sign sk p)).support) :
      sig.length ≤ sigCap ctx wLen := by
    have h1 := hSignLen (sk, p) sig hsig
    simp only [length_encProd, encBits_apply] at h1
    exact h1.trans (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by omega) dS))
  have hOf (ctx : MSKEDDHSimCtx F) (bits : List Bool) (hb : bits.length ≤ expCap ctx) :
      (encNat (ofBits bits)).length ≤ ofExpCap ctx := by
    have h1 := hOfLen bits (ofBits bits) (by simp [Decoder.nat])
    simp only [encBits_apply] at h1
    exact h1.trans (Nat.mul_le_mul_left cN (Nat.pow_le_pow_left (by omega) dN))
  have hPay (ctx : MSKEDDHSimCtx F) (wLen : ℕ) (tag : MSKEAuthTag)
      (b sA sB : List Bool) (hb : b.length ≤ shareCap ctx)
      (hA : sA.length ≤ shareCap ctx + wireCap wLen)
      (hB : sB.length ≤ shareCap ctx + wireCap wLen) :
      (encMSKEAuthPayload ⟨tag, ctx.pkA, ctx.pkB, b, sA, sB⟩).length ≤ payCap ctx wLen := by
    have hle := length_encMSKEAuthPayload_le ⟨tag, ctx.pkA, ctx.pkB, b, sA, sB⟩
    dsimp only [payCap, pkCap] at hle ⊢; omega
  have hgrowth_poly : PolyBounded
      (fun pair : MSKEDDHSimCtx F × List Bool =>
        (encProd (encMSKEDDHSimCtx F) encBits pair).length)
      (fun ⟨ctx, w⟩ => growth ctx w) := by
    let pC := fun p : MSKEDDHSimCtx F × List Bool =>
      (encProd (encMSKEDDHSimCtx F) encBits p).length
    have hle {f : MSKEDDHSimCtx F × List Bool → ℕ} (h : ∀ p, f p ≤ pC p) : PolyBounded pC f :=
      ⟨id, ⟨1, Filter.Eventually.of_forall fun _ => by simp⟩, h⟩
    have hAll (p : MSKEDDHSimCtx F × List Bool) :
        p.1.n ≤ pC p ∧ (F.encDesc p.1.d).length ≤ pC p ∧ p.1.pkA.length ≤ pC p ∧
        p.1.skA.length ≤ pC p ∧ p.1.pkB.length ≤ pC p ∧ p.1.skB.length ≤ pC p ∧
        p.1.uWord.length ≤ pC p ∧ p.1.vWord.length ≤ pC p ∧ p.1.wWord.length ≤ pC p ∧
        p.2.length ≤ pC p := by
      dsimp only [pC]
      simp only [length_encProd, encMSKEDDHSimCtx_apply, encUnary_apply, List.length_replicate,
        encBits_apply, length_encFin2]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega⟩
    have hn : PolyBounded pC (fun p => p.1.n) := hle fun p => (hAll p).1
    have hd : PolyBounded pC (fun p => (F.encDesc p.1.d).length) := hle fun p => (hAll p).2.1
    have hpA : PolyBounded pC (fun p => p.1.pkA.length) := hle fun p => (hAll p).2.2.1
    have hsA : PolyBounded pC (fun p => p.1.skA.length) := hle fun p => (hAll p).2.2.2.1
    have hpB : PolyBounded pC (fun p => p.1.pkB.length) := hle fun p => (hAll p).2.2.2.2.1
    have hsB : PolyBounded pC (fun p => p.1.skB.length) := hle fun p => (hAll p).2.2.2.2.2.1
    have hu : PolyBounded pC (fun p => p.1.uWord.length) := hle fun p => (hAll p).2.2.2.2.2.2.1
    have hv : PolyBounded pC (fun p => p.1.vWord.length) := hle fun p => (hAll p).2.2.2.2.2.2.2.1
    have hw0 : PolyBounded pC (fun p => p.1.wWord.length) :=
      hle fun p => (hAll p).2.2.2.2.2.2.2.2.1
    have hw : PolyBounded pC (fun p => p.2.length) := hle fun p => (hAll p).2.2.2.2.2.2.2.2.2
    dsimp only [growth, sigCap, payCap, pkCap, wireCap, shareCap, smulCap, genCap, ofExpCap, expCap]
    growth_poly [hn, hd, hpA, hsA, hpB, hsB, hu, hv, hw0, hw]
  have hrun : IsPPTOn (encMSKEDDHSimCtx F) (encProd encBool encMSKEDDHSimState)
      (fun ctx => (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (fun q ds => mskeDDHHandler F S ctx q ds))
        (adversary ctx.n [])).run {}) := by
    refine IsOraclePPT.run_interpret_preprocess_of_bounded_growth hadv
      (prepare := fun ctx => (ctx.n, [])) (by realize_ppt) hhandler
      (initial := fun _ => {}) (by realize_ppt) (mskeDDHInv expCap shareCap)
      (growth := growth)
      (fun _ => ⟨by simp, by simp, by simp, by simp⟩) hgrowth_poly fun ctx ⟨op, req⟩ ds hinv res
        hres => ?_
    dsimp only [mskeDDHHandler] at hres
    by_cases hab : ds.aborted = true
    · rw [ite_eq_left hab] at hres
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
      exact ⟨hinv, Nat.le_add_right _ _⟩
    · rw [ite_eq_right hab] at hres
      by_cases h0 : (op == .getParams || op == .sendStage0Init ||
          op == .sendStage0Respond || op == .sendStage0Finish) = true
      · rw [ite_eq_left h0] at hres
        exact mskeDDH_preserve_stage0 expCap ofExpCap genCap shareCap pkCap smulCap wireCap payCap
          sigCap growth hExp hSmul hGenB (fun _ => le_rfl) hWire hSign
          (fun ctx => ⟨by dsimp only [pkCap]; omega, by dsimp only [pkCap]; omega⟩) hOf hPay
          (fun _ _ => le_rfl) ctx op req ds hinv res hres
      · rw [ite_eq_right h0] at hres
        by_cases h1 : (op == .sendStage1Init || op == .sendStage1Respond ||
            op == .sendStage1Finish) = true
        · rw [ite_eq_left h1] at hres
          exact mskeDDH_preserve_stage1 expCap ofExpCap genCap shareCap pkCap smulCap wireCap payCap
            sigCap growth hExp hSmul hGenB (fun _ => le_rfl) hWire hSign
            (fun ctx => ⟨by dsimp only [pkCap]; omega, by dsimp only [pkCap]; omega⟩) hOf hPay
            (fun _ _ => le_rfl) ctx op req ds hinv res hres
        · rw [ite_eq_right h1] at hres
          dsimp only [mskeDDHOracleHandler] at hres
          split_ifs at hres <;>
            (simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
             refine ⟨hinv, ?_⟩
             simp only [length_encMSKEDDHSimState_eq, length_encMSKEState_eq]; omega)
  have hprep : ComputableInPolyTime
      (fun x : F.DDHInput =>
        (x.secParam, x.groupParameters, F.encode _ x.leftPublic,
          F.encode _ x.rightPublic, F.encode _ x.candidateShared))
      F.encDDHInput
      (encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encBits)))) :=
    (ComputableInPolyTime.id' (encIn := F.encDDHInput)).of_enc_eq fun x =>
      (F.encDDHInput_apply x).symm
  have _ : ComputableInPolyTime (fun x : F.DDHInput => x.secParam) F.encDDHInput encUnary :=
    hprep.fst'
  have _ : ComputableInPolyTime (fun x : F.DDHInput => x.groupParameters)
      F.encDDHInput F.encDesc := hprep.snd'.fst'
  have _ : ComputableInPolyTime (fun x : F.DDHInput => F.encode _ x.leftPublic)
      F.encDDHInput encBits := hprep.snd'.snd'.fst'
  have _ : ComputableInPolyTime (fun x : F.DDHInput => F.encode _ x.rightPublic)
      F.encDDHInput encBits := hprep.snd'.snd'.snd'.fst'
  have _ : ComputableInPolyTime (fun x : F.DDHInput => F.encode _ x.candidateShared)
      F.encDDHInput encBits := hprep.snd'.snd'.snd'.snd'
  have _ := S.keyGen_ppt
  have _ := hrun
  have _ := computableInPolyTime_mskeFreshBool
  have _ : ComputableInPolyTime (fun s : MSKEState => s.testStage == stage) encMSKEState encBool :=
    (computableInPolyTime_fin2_beq stage).comp (by realize_ppt)
  unfold PrimeOrderGroupFamily.DDHDistinguisher.IsPPT mskeToDDH
  realize_ppt

end Cslib.Crypto.Protocols.AKE
