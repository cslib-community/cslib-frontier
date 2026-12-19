/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.BR93.Hop1
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# BR93 Hop 3: Multi-session DDH distinguisher and PPT certificate

Constructs `signedDHToDDH` and proves its uniform strict PPT efficiency certificate
`isPPT_signedDHToDDH` for `CslibFrontier.Crypto.Protocols.AKE.BR93`.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-- Context carrying the DDH instance words, signing keys, and guessed session indices for
`signedDHToDDH`. -/
structure DDHSimCtx (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter. -/
  n : ℕ
  /-- Group description. -/
  d : F.Desc
  /-- Encoded first DDH share `u`. -/
  uWord : List Bool
  /-- Encoded second DDH share `v`. -/
  vWord : List Bool
  /-- Encoded candidate shared element `w`. -/
  wWord : List Bool
  /-- Alice's verification key. -/
  pkA : List Bool
  /-- Alice's signing key. -/
  skA : List Bool
  /-- Bob's verification key. -/
  pkB : List Bool
  /-- Bob's signing key. -/
  skB : List Bool
  /-- Guessed initiator session index. -/
  iStar : ℕ
  /-- Guessed responder session index. -/
  jStar : ℕ

private enc_structure encDDHSimCtx (F : PrimeOrderGroupFamily) : DDHSimCtx F where
  n : encUnary, d : F.encDesc, uWord : encBits, vWord : encBits, wWord : encBits,
  pkA : encBits, skA : encBits, pkB : encBits, skB : encBits,
  iStar : encNat, jStar : encNat

/-- Mutable simulator state for `ddhSimHandler`. -/
structure DDHSimState where
  /-- Underlying BR93 challenger state. -/
  st : BR93State := {}
  /-- Whether initiator session `iStar` embedded `wWord` as its session key. -/
  aliceUsedW : Bool := false
  /-- Whether responder session `jStar` embedded `wWord` as its session key. -/
  bobUsedW : Bool := false
  /-- Whether the adversary attempted to reveal a session holding `wWord`. -/
  aborted : Bool := false
  deriving DecidableEq, Repr

private enc_structure encDDHSimState : DDHSimState where
  st : encBR93State, aliceUsedW : encBool, bobUsedW : encBool, aborted : encBool

/-- Canonical partner index pair `(i, j)` of the tested session, if `s.tested = true`. -/
@[expose] def targetPair (s : BR93State) : Option (ℕ × ℕ) :=
  if !s.tested then none
  else if s.testRole == .left then
    match s.alice[s.testIdx]? with
    | none => none
    | some a =>
      match s.bob.zipIdx.find? fun p =>
          p.1.share1 == a.share1 && p.1.share2 == a.share2 with
      | none => none
      | some p => some (s.testIdx, p.2)
  else
    match s.bob[s.testIdx]? with
    | none => none
    | some b =>
      match s.alice.zipIdx.find? fun p => p.1.share1 == b.share1 with
      | none => none
      | some p => some (p.2, s.testIdx)

/-- Boolean check that `targetPair s = some (iStar, jStar)`, written directly for PPT
certification without option-of-pair framing. -/
@[expose] def isTargetPair (iStar jStar : ℕ) (s : BR93State) : Bool :=
  if !s.tested then false
  else if s.testRole == .left then
    if s.testIdx != iStar then false
    else
      match s.alice[s.testIdx]? with
      | none => false
      | some a =>
        match s.bob.zipIdx.find? fun p =>
            p.1.share1 == a.share1 && p.1.share2 == a.share2 with
        | none => false
        | some p => p.2 == jStar
  else
    if s.testIdx != jStar then false
    else
      match s.bob[s.testIdx]? with
      | none => false
      | some b =>
        match s.alice.zipIdx.find? fun p => p.1.share1 == b.share1 with
        | none => false
        | some p => p.2 == iStar

/-- `isTargetPair` decides `targetPair s = some (iStar, jStar)`. -/
theorem isTargetPair_eq_decide (iStar jStar : ℕ) (s : BR93State) :
    isTargetPair iStar jStar s = decide (targetPair s = some (iStar, jStar)) := by
  unfold isTargetPair targetPair
  by_cases ht : (!s.tested) = true
  · simp [ht]
  · rw [ite_eq_right ht, ite_eq_right ht]
    cases hr : s.testRole
    · simp only [beq_self_eq_true, ↓reduceIte]
      cases hget : s.alice[s.testIdx]? with
      | none =>
        by_cases hi : (s.testIdx != iStar) = true <;> simp [hi]
      | some a =>
        cases hfind : s.bob.zipIdx.find? fun p =>
            p.1.share1 == a.share1 && p.1.share2 == a.share2 with
        | none =>
          by_cases hi : (s.testIdx != iStar) = true <;> simp [hfind, hi]
        | some p =>
          by_cases hi : s.testIdx = iStar <;> by_cases hj : p.2 = jStar <;> simp [hfind, hi, hj]
    · simp only [show (Role.right == Role.left) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      cases hget : s.bob[s.testIdx]? with
      | none =>
        by_cases hj : (s.testIdx != jStar) = true <;> simp [hj]
      | some b =>
        cases hfind : s.alice.zipIdx.find? fun p => p.1.share1 == b.share1 with
        | none =>
          by_cases hj : (s.testIdx != jStar) = true <;> simp [hfind, hj]
        | some p =>
          by_cases hi : p.2 = iStar <;> by_cases hj : s.testIdx = jStar <;> simp [hfind, hi, hj]

/-- Stateful BR93 challenger handler embedding a DDH triple `(u, v, w)` at initiator session
`ctx.iStar` and responder session `ctx.jStar`. -/
@[expose] noncomputable def ddhSimHandler (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (ctx : DDHSimCtx F) (req : BR93Op × List Bool) (ds : DDHSimState) :
    ProbComp (List Bool × DDHSimState) :=
  if ds.aborted then
    pure ([], ds)
  else if req.1 == .getParams then
    pure (encBR93Public F ⟨ctx.d, ctx.pkA, ctx.pkB⟩, ds)
  else if req.1 == .sendInit then
    if ds.st.alice.length == ctx.iStar then
      let shareX := ctx.uWord
      let payload := encSignedDHAuthPayload (.init ctx.pkA ctx.pkB shareX)
      S.sign ctx.skA payload >>= fun sigA =>
        let msg1 := encSignedDHWireMsg ⟨shareX, sigA⟩
        let slot : BR93Slot := ⟨[], msg1, [], shareX, [], .running, [], false⟩
        pure (msg1, { ds with st := { ds.st with alice := ds.st.alice ++ [slot] } })
    else
      F.sampleExp ctx.n ctx.d >>= fun a =>
        let shareX := F.smul (ctx.d, a, F.encode ctx.d (F.generator ctx.d))
        let payload := encSignedDHAuthPayload (.init ctx.pkA ctx.pkB shareX)
        S.sign ctx.skA payload >>= fun sigA =>
          let msg1 := encSignedDHWireMsg ⟨shareX, sigA⟩
          let slot : BR93Slot := ⟨encNat a, msg1, [], shareX, [], .running, [], false⟩
          pure (msg1, { ds with st := { ds.st with alice := ds.st.alice ++ [slot] } })
  else if req.1 == .sendRespond then
    let w := decSignedDHWireMsg.decode req.2
    if encSignedDHWireMsg w == req.2 &&
        S.verify ctx.pkA (encSignedDHAuthPayload (.init ctx.pkA ctx.pkB w.share)) w.sig &&
        (ds.st.alice.any fun a => a.share1 == w.share) then
      if ds.st.bob.length == ctx.jStar then
        let shareY := ctx.vWord
        let payload := encSignedDHAuthPayload (.respond ctx.pkA ctx.pkB w.share shareY)
        S.sign ctx.skB payload >>= fun sigB =>
          let msg2 := encSignedDHWireMsg ⟨shareY, sigB⟩
          let usedW := w.share == ctx.uWord
          let key :=
            if usedW then ctx.wWord
            else
              match ds.st.alice.zipIdx.find? fun p =>
                  p.1.share1 == w.share && p.2 != ctx.iStar with
              | some p => F.smul (ctx.d, ofBits p.1.ephState, ctx.vWord)
              | none => []
          let slot : BR93Slot := ⟨[], req.2, msg2, w.share, shareY, .finished, key, false⟩
          pure (encBR93RespondReply ⟨msg2, true⟩,
            { ds with
              st := { ds.st with bob := ds.st.bob ++ [slot] }
              bobUsedW := ds.bobUsedW || usedW })
      else
        F.sampleExp ctx.n ctx.d >>= fun b =>
          let shareY := F.smul (ctx.d, b, F.encode ctx.d (F.generator ctx.d))
          let payload := encSignedDHAuthPayload (.respond ctx.pkA ctx.pkB w.share shareY)
          S.sign ctx.skB payload >>= fun sigB =>
            let msg2 := encSignedDHWireMsg ⟨shareY, sigB⟩
            let key := F.smul (ctx.d, b, w.share)
            let slot : BR93Slot :=
              ⟨encNat b, req.2, msg2, w.share, shareY, .finished, key, false⟩
            pure (encBR93RespondReply ⟨msg2, true⟩,
              { ds with st := { ds.st with bob := ds.st.bob ++ [slot] } })
    else
      pure (encBR93RespondReply ⟨[], false⟩, ds)
  else if req.1 == .sendFinish then
    let f := decBR93FinishReq.decode req.2
    match ds.st.alice[f.sessionIdx]? with
    | none => pure (encBool false, ds)
    | some slot =>
      if slot.phase == .running then
        let w1 := decSignedDHWireMsg.decode slot.msg1
        let w2 := decSignedDHWireMsg.decode f.message
        if encSignedDHWireMsg w2 == f.message &&
            S.verify ctx.pkB
              (encSignedDHAuthPayload (.respond ctx.pkA ctx.pkB w1.share w2.share)) w2.sig &&
            (ds.st.bob.any fun b => b.share1 == w1.share && b.share2 == w2.share) then
          if f.sessionIdx == ctx.iStar then
            let usedW := w2.share == ctx.vWord
            let key :=
              if usedW then ctx.wWord
              else
                match ds.st.bob.zipIdx.find? fun p =>
                    p.1.share1 == w1.share && p.1.share2 == w2.share && p.2 != ctx.jStar with
                | some p => F.smul (ctx.d, ofBits p.1.ephState, ctx.uWord)
                | none => []
            let slot' : BR93Slot :=
              { slot with
                msg2 := f.message
                share2 := w2.share
                phase := .finished
                sessionKey := key }
            pure (encBool true,
              { ds with
                st := { ds.st with alice := ds.st.alice.set f.sessionIdx slot' }
                aliceUsedW := ds.aliceUsedW || usedW })
          else
            let key := F.smul (ctx.d, ofBits slot.ephState, w2.share)
            let slot' : BR93Slot :=
              { slot with
                msg2 := f.message
                share2 := w2.share
                phase := .finished
                sessionKey := key }
            pure (encBool true,
              { ds with st := { ds.st with alice := ds.st.alice.set f.sessionIdx slot' } })
        else
          pure (encBool false, ds)
      else
        pure (encBool false, ds)
  else if req.1 == .reveal then
    let r := decBR93SessionRef.decode req.2
    match ds.st.getSlot r.role r.sessionIdx with
    | none => pure ([], ds)
    | some slot =>
      if slot.phase == .finished && !ds.st.isTestedOrPartner r.role r.sessionIdx slot then
        if (r.role == .left && r.sessionIdx == ctx.iStar && ds.aliceUsedW) ||
            (r.role == .right && r.sessionIdx == ctx.jStar && ds.bobUsedW) then
          pure ([], { ds with aborted := true })
        else
          pure (slot.sessionKey,
            { ds with st := ds.st.setSlot r.role r.sessionIdx { slot with revealed := true } })
      else
        pure ([], ds)
  else if req.1 == .corrupt then
    let role := decRole.decode req.2
    if ds.st.tested then
      pure ([], ds)
    else if role == .left then
      pure ([], { ds with st := { ds.st with corruptedAlice := true } })
    else
      pure ([], { ds with st := { ds.st with corruptedBob := true } })
  else
    let r := decBR93SessionRef.decode req.2
    if ds.st.tested || ds.st.corruptedAlice || ds.st.corruptedBob then
      pure ([], ds)
    else
      match ds.st.getSlot r.role r.sessionIdx with
      | none => pure ([], ds)
      | some slot =>
        if slot.phase == .finished && !slot.revealed &&
            !ds.st.hasPartnerRevealed r.role slot then
          let st' : BR93State :=
            { ds.st with tested := true, testRole := r.role, testIdx := r.sessionIdx }
          pure (encSilentOption encBits (some slot.sessionKey), { ds with st := st' })
        else
          pure ([], ds)

/-- Explicit multi-session DDH distinguisher for `signedDH F S`: samples both signing key pairs
and a uniform session-index pair `(i*, j*)` below `dyadicSize (qBound n)`, embeds `(u, v, w)`
at initiator `i*` and responder `j*`, and outputs `true` iff `adversary` accepts on an
uncorrupted, non-aborted run whose tested session pair matches `(i*, j*)`. -/
@[expose] noncomputable def signedDHToDDH (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (qBound : ℕ → ℕ) (adversary : BR93Adversary) : F.DDHDistinguisher :=
  fun n d u v w => do
    let keysA ← S.keyGen n
    let keysB ← S.keyGen n
    let iStar ← ProbComp.sampleDyadicIndex (qBound n)
    let jStar ← ProbComp.sampleDyadicIndex (qBound n)
    let ctx : DDHSimCtx F :=
      ⟨n, d, F.encode d u, F.encode d v, F.encode d w,
        keysA.1, keysA.2, keysB.1, keysB.2, iStar, jStar⟩
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (ddhSimHandler F S ctx))
      (adversary n [])).run {}
    return out.1 && !(out.2.st.corruptedAlice || out.2.st.corruptedBob) && !out.2.aborted &&
      isTargetPair iStar jStar out.2.st

private theorem isPPTOn_ddhSimHandler (F : PrimeOrderGroupFamily) (S : WordSignatureScheme) :
    IsPPTOn (encHandlerCall (encDDHSimCtx F) (encFinEnum BR93Op) encDDHSimState)
      (encProd encBits encDDHSimState)
      fun ⟨ctx, req, ds⟩ => ddhSimHandler F S ctx req ds := by
  let encC := encHandlerCall (encDDHSimCtx F) (encFinEnum BR93Op) encDDHSimState
  have hSample : IsPPTOn (encProd encUnary F.encDesc) encNat fun p => F.sampleExp p.1 p.2 :=
    F.isPPTOn_sampleExp (ComputableInPolyTime.fst encUnary F.encDesc)
      (ComputableInPolyTime.snd encUnary F.encDesc)
  have hSign : IsPPTOn (encProd encBits encBits) encBits fun p => S.sign p.1 p.2 := S.sign_ppt
  have _ : ComputableInPolyTime (fun p : F.Desc × ℕ × List Bool => F.smul p)
      (encProd F.encDesc (encProd encNat encBits)) encBits := F.computableInPolyTime_smul
  have _ : ComputableInPolyTime (fun d : F.Desc => F.encode d (F.generator d))
      F.encDesc encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_generator ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      S.verify p.1 p.2.1 p.2.2) (encProd encBits (encProd encBits encBits)) encBool :=
    S.verify_polyTime
  have _ : ComputableInPolyTime (fun w => encSignedDHWireMsg (decSignedDHWireMsg.decode w) == w)
      encBits encBool :=
    ComputableInPolyTime.beq (encA := encBits)
      (ComputableInPolyTime.encoding_comp decSignedDHWireMsg.computableInPolyTime)
      ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun x : List BR93Slot => x.length)
      (encList encBR93Slot) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_list encBR93Slot)
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 == p.2)
      (encProd encUnary encNat) encBool :=
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst encUnary encNat)).beq
      (ComputableInPolyTime.snd encUnary encNat)
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 != p.2)
      (encProd encUnary encNat) encBool :=
    (ComputableInPolyTime.of_finite Bool.not).comp
      ((ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst encUnary encNat)).beq
        (ComputableInPolyTime.snd encUnary encNat))
  have _ : ComputableInPolyTime (fun r : Role => r == .left) encRole encBool :=
    ComputableInPolyTime.beq (encA := encRole) ComputableInPolyTime.id'
      (ComputableInPolyTime.const _)
  have _ : ComputableInPolyTime (fun r : Role => r == .right) encRole encBool :=
    ComputableInPolyTime.beq (encA := encRole) ComputableInPolyTime.id'
      (ComputableInPolyTime.const _)
  have _ : ComputableInPolyTime (fun p : Phase => p == .running) (encFinEnum Phase) encBool :=
    ComputableInPolyTime.beq (encA := encFinEnum Phase) ComputableInPolyTime.id'
      (ComputableInPolyTime.const _)
  have _ : ComputableInPolyTime (fun p : Phase => p == .finished) (encFinEnum Phase) encBool :=
    ComputableInPolyTime.beq (encA := encFinEnum Phase) ComputableInPolyTime.id'
      (ComputableInPolyTime.const _)
  have _ : ComputableInPolyTime (fun b : BR93Op => b == .getParams)
      (encFinEnum BR93Op) encBool :=
    ComputableInPolyTime.beq (encA := encFinEnum BR93Op) ComputableInPolyTime.id'
      (ComputableInPolyTime.const _)
  have _ : ComputableInPolyTime (fun b : BR93Op => b == .sendInit)
      (encFinEnum BR93Op) encBool :=
    ComputableInPolyTime.beq (encA := encFinEnum BR93Op) ComputableInPolyTime.id'
      (ComputableInPolyTime.const _)
  have _ : ComputableInPolyTime (fun b : BR93Op => b == .sendRespond)
      (encFinEnum BR93Op) encBool :=
    ComputableInPolyTime.beq (encA := encFinEnum BR93Op) ComputableInPolyTime.id'
      (ComputableInPolyTime.const _)
  have _ : ComputableInPolyTime (fun b : BR93Op => b == .sendFinish)
      (encFinEnum BR93Op) encBool :=
    ComputableInPolyTime.beq (encA := encFinEnum BR93Op) ComputableInPolyTime.id'
      (ComputableInPolyTime.const _)
  have _ : ComputableInPolyTime (fun b : BR93Op => b == .reveal)
      (encFinEnum BR93Op) encBool :=
    ComputableInPolyTime.beq (encA := encFinEnum BR93Op) ComputableInPolyTime.id'
      (ComputableInPolyTime.const _)
  have _ : ComputableInPolyTime (fun b : BR93Op => b == .corrupt)
      (encFinEnum BR93Op) encBool :=
    ComputableInPolyTime.beq (encA := encFinEnum BR93Op) ComputableInPolyTime.id'
      (ComputableInPolyTime.const _)
  have _ : ComputableInPolyTime (fun w : List Bool => ofBits w) encBits encNat :=
    Decoder.nat.computableInPolyTime
  have _ : ComputableInPolyTime (fun n : ℕ => encNat n) encNat encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun a : SignedDHAuthPayload => encSignedDHAuthPayload a)
      encSignedDHAuthPayload encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun w : SignedDHWireMsg => encSignedDHWireMsg w)
      encSignedDHWireMsg encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun r : BR93RespondReply => encBR93RespondReply r)
      encBR93RespondReply encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun p : F.Desc × List Bool × List Bool =>
      encBR93Public F ⟨p.1, p.2.1, p.2.2⟩)
      (encProd F.encDesc (encProd encBits encBits)) encBits :=
    ComputableInPolyTime.encoding_comp (output := encBR93Public F) (by realize_ppt)
  have _ : ComputableInPolyTime (fun b : Bool => encBool b) encBool encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun o : Option (List Bool) => encSilentOption encBits o)
      (encSilentOption encBits) encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun p : BR93State × Role × ℕ => p.1.getSlot p.2.1 p.2.2)
      (encProd encBR93State (encProd encRole encNat)) (encSilentOption encBR93Slot) := by
    realize_ppt [BR93State.getSlot]
  have _ : ComputableInPolyTime (fun p : BR93State × Role × ℕ × BR93Slot =>
      p.1.setSlot p.2.1 p.2.2.1 p.2.2.2)
      (encProd encBR93State (encProd encRole (encProd encNat encBR93Slot))) encBR93State := by
    realize_ppt [BR93State.setSlot]
  have _ : ComputableInPolyTime (fun p : BR93State × Role × ℕ × BR93Slot =>
      p.1.isTestedOrPartner p.2.1 p.2.2.1 p.2.2.2)
      (encProd encBR93State (encProd encRole (encProd encNat encBR93Slot))) encBool := by
    realize_ppt [BR93State.isTestedOrPartner, BR93Slot.matchesPartner]
  have _ : ComputableInPolyTime (fun p : BR93State × Role × BR93Slot =>
      p.1.hasPartnerRevealed p.2.1 p.2.2)
      (encProd encBR93State (encProd encRole encBR93Slot)) encBool := by
    realize_ppt [BR93State.hasPartnerRevealed, BR93Slot.matchesPartner]
  realize_ppt [ddhSimHandler]

/-- `signedDHToDDH` is uniform strict PPT whenever `qBound` is unary polynomial-time computable
and `adversary` is uniform strict oracle-PPT. -/
theorem isPPT_signedDHToDDH (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (qBound : ℕ → ℕ) (adversary : BR93Adversary)
    (hqBound : ComputableInPolyTime qBound encUnary encUnary)
    (hadv : IsOraclePPT encBool adversary) :
    (signedDHToDDH F S qBound adversary).IsPPT := by
  have hSampleExp : IsPPTOn (encProd encUnary F.encDesc) encNat fun p => F.sampleExp p.1 p.2 :=
    F.isPPTOn_sampleExp (ComputableInPolyTime.fst encUnary F.encDesc)
      (ComputableInPolyTime.snd encUnary F.encDesc)
  have hGen : ComputableInPolyTime (fun d : F.Desc => F.encode d (F.generator d))
      F.encDesc encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_generator ComputableInPolyTime.id'
  have hhandler := isPPTOn_ddhSimHandler F S
  obtain ⟨cE, dE, hExpLen⟩ := hSampleExp.length_le
  obtain ⟨cG, dG, hGenLen⟩ := hGen.isPPTOn.length_le
  obtain ⟨cM, dM, hSmulLen⟩ := F.computableInPolyTime_smul.isPPTOn.length_le
  obtain ⟨cS, dS, hSignLen⟩ := S.sign_ppt.length_le
  obtain ⟨cW, dW, hWireLen⟩ := decSignedDHWireMsg.computableInPolyTime.isPPTOn.length_le
  obtain ⟨cF, dF, hFinLen⟩ := decBR93FinishReq.computableInPolyTime.isPPTOn.length_le
  obtain ⟨cR, dR, hRefLen⟩ := decBR93SessionRef.computableInPolyTime.isPPTOn.length_le
  obtain ⟨cN, dN, hOfLen⟩ := Decoder.nat.computableInPolyTime.isPPTOn.length_le
  let expCap (ctx : DDHSimCtx F) : ℕ :=
    cE * ((encProd encUnary F.encDesc (ctx.n, ctx.d)).length + 1) ^ dE
  let ofExpCap (ctx : DDHSimCtx F) : ℕ := cN * (expCap ctx + 1) ^ dN
  let genCap (ctx : DDHSimCtx F) : ℕ := cG * ((F.encDesc ctx.d).length + 1) ^ dG
  let smulCap (ctx : DDHSimCtx F) (eLen xLen : ℕ) : ℕ :=
    cM * (2 * (F.encDesc ctx.d).length + 2 * eLen + xLen + 5) ^ dM
  let shareCap (ctx : DDHSimCtx F) : ℕ :=
    smulCap ctx (expCap ctx) (genCap ctx) + ctx.uWord.length + ctx.vWord.length + ctx.wWord.length
  let wireCap (wLen : ℕ) : ℕ := cW * (wLen + 1) ^ dW
  let finCap (wLen : ℕ) : ℕ := cF * (wLen + 1) ^ dF
  let refCap (wLen : ℕ) : ℕ := cR * (wLen + 1) ^ dR
  let inv (ctx : DDHSimCtx F) (ds : DDHSimState) : Prop :=
    (∀ a ∈ ds.st.alice,
      a.ephState.length ≤ expCap ctx ∧ a.share1.length ≤ shareCap ctx ∧
        (decSignedDHWireMsg.decode a.msg1).share = a.share1) ∧
    (∀ b ∈ ds.st.bob, b.ephState.length ≤ expCap ctx)
  let pkCap (ctx : DDHSimCtx F) : ℕ :=
    ctx.pkA.length + ctx.skA.length + ctx.pkB.length + ctx.skB.length
  let payCap (ctx : DDHSimCtx F) (wLen : ℕ) : ℕ :=
    8 * pkCap ctx + 8 * shareCap ctx + 8 * wireCap (finCap wLen + wLen) + 40
  let sigCap (ctx : DDHSimCtx F) (wLen : ℕ) : ℕ :=
    cS * (2 * pkCap ctx + payCap ctx wLen + 4) ^ dS
  let keyCap (ctx : DDHSimCtx F) (wLen : ℕ) : ℕ :=
    smulCap ctx (expCap ctx + ofExpCap ctx) (wireCap (finCap wLen + wLen) + shareCap ctx) +
      ctx.wWord.length
  let growth (ctx : DDHSimCtx F) (w : List Bool) : ℕ :=
    200 * (expCap ctx + shareCap ctx + keyCap ctx w.length + payCap ctx w.length +
      sigCap ctx w.length + wireCap (finCap w.length + w.length) +
      finCap w.length + refCap w.length + w.length + 40)
  have hSmulBound (ctx : DDHSimCtx F) (e : ℕ) (x : List Bool) {eLen xLen : ℕ}
      (he : (encNat e).length ≤ eLen) (hx : x.length ≤ xLen) :
      (F.smul (ctx.d, e, x)).length ≤ smulCap ctx eLen xLen := by
    have h1 := hSmulLen (ctx.d, e, x) (F.smul (ctx.d, e, x)) (by simp)
    simp only [encBits_apply] at h1
    refine h1.trans (Nat.mul_le_mul_left cM (Nat.pow_le_pow_left ?_ dM))
    simp only [length_encProd, encBits_apply]
    omega
  have hGenBound (ctx : DDHSimCtx F) :
      (F.encode ctx.d (F.generator ctx.d)).length ≤ genCap ctx := by
    have h1 := hGenLen ctx.d (F.encode ctx.d (F.generator ctx.d)) (by simp)
    simpa only [encBits_apply] using h1
  have hDecWire (w : List Bool) :
      (decSignedDHWireMsg.decode w).share.length ≤ wireCap w.length ∧
        (decSignedDHWireMsg.decode w).sig.length ≤ wireCap w.length := by
    have h1 := hWireLen w (decSignedDHWireMsg.decode w) (by simp)
    simp only [encSignedDHWireMsg_apply, encSignedDHWireMsgFields, length_encProd,
      encBits_apply] at h1
    dsimp only [wireCap]; exact ⟨by omega, by omega⟩
  have hWireMono {a b : ℕ} (h : a ≤ b) : wireCap a ≤ wireCap b :=
    Nat.mul_le_mul_left cW (Nat.pow_le_pow_left (by omega) dW)
  have hDecFin (w : List Bool) : (decBR93FinishReq.decode w).message.length ≤ finCap w.length := by
    have h1 := hFinLen w (decBR93FinishReq.decode w) (by simp)
    simp only [encBR93FinishReq_apply, encBR93FinishReqFields, length_encProd,
      encBits_apply] at h1
    dsimp only [finCap]; omega
  have hDecRef (w : List Bool) :
      (encNat (decBR93SessionRef.decode w).sessionIdx).length ≤ refCap w.length := by
    have h1 := hRefLen w (decBR93SessionRef.decode w) (by simp)
    simp only [encBR93SessionRef_apply, encBR93SessionRefFields, length_encProd,
      encBits_apply] at h1
    dsimp only [refCap]; omega
  have hSignA (ctx : DDHSimCtx F) (p sig : List Bool) {wLen : ℕ} (hp : p.length ≤ payCap ctx wLen)
      (hsig : sig ∈ (ProbComp.eval (S.sign ctx.skA p)).support) :
      sig.length ≤ sigCap ctx wLen := by
    have h1 := hSignLen (ctx.skA, p) sig hsig
    simp only [length_encProd, encBits_apply] at h1
    exact h1.trans (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by simp [pkCap]; omega) dS))
  have hSignB (ctx : DDHSimCtx F) (p sig : List Bool) {wLen : ℕ} (hp : p.length ≤ payCap ctx wLen)
      (hsig : sig ∈ (ProbComp.eval (S.sign ctx.skB p)).support) :
      sig.length ≤ sigCap ctx wLen := by
    have h1 := hSignLen (ctx.skB, p) sig hsig
    simp only [length_encProd, encBits_apply] at h1
    exact h1.trans (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by simp [pkCap]; omega) dS))
  have hofBitsLen (ctx : DDHSimCtx F) (bits : List Bool) (hb : bits.length ≤ expCap ctx) :
      (encNat (ofBits bits)).length ≤ ofExpCap ctx := by
    have h1 := hOfLen bits (ofBits bits) (by simp [Decoder.nat])
    simp only [encBits_apply] at h1
    exact h1.trans (Nat.mul_le_mul_left cN (Nat.pow_le_pow_left (by omega) dN))
  have hgrowth_poly : PolyBounded
      (fun pair : DDHSimCtx F × List Bool => (encProd (encDDHSimCtx F) encBits pair).length)
      fun ⟨ctx, w⟩ => growth ctx w := by
    let pC := fun p : DDHSimCtx F × List Bool => (encProd (encDDHSimCtx F) encBits p).length
    have hle {f : DDHSimCtx F × List Bool → ℕ} (h : ∀ p, f p ≤ pC p) : PolyBounded pC f :=
      ⟨id, ⟨1, Filter.Eventually.of_forall fun _ => by simp⟩, h⟩
    have hu : PolyBounded pC (fun p => p.1.uWord.length) :=
      hle fun p => by enc_len [pC, encDDHSimCtx_apply]
    have hv : PolyBounded pC (fun p => p.1.vWord.length) :=
      hle fun p => by enc_len [pC, encDDHSimCtx_apply]
    have hww : PolyBounded pC (fun p => p.1.wWord.length) :=
      hle fun p => by enc_len [pC, encDDHSimCtx_apply]
    have hpkA : PolyBounded pC (fun p => p.1.pkA.length) :=
      hle fun p => by enc_len [pC, encDDHSimCtx_apply]
    have hskA : PolyBounded pC (fun p => p.1.skA.length) :=
      hle fun p => by enc_len [pC, encDDHSimCtx_apply]
    have hpkB : PolyBounded pC (fun p => p.1.pkB.length) :=
      hle fun p => by enc_len [pC, encDDHSimCtx_apply]
    have hskB : PolyBounded pC (fun p => p.1.skB.length) :=
      hle fun p => by enc_len [pC, encDDHSimCtx_apply]
    have hd : PolyBounded pC (fun p => (F.encDesc p.1.d).length) :=
      hle fun p => by enc_len [pC, encDDHSimCtx_apply]
    have hn : PolyBounded pC (fun p => p.1.n) :=
      hle fun p => by enc_len [pC, encDDHSimCtx_apply]
    dsimp only [growth, keyCap, sigCap, payCap, pkCap, wireCap, finCap, refCap, shareCap,
      smulCap, genCap, ofExpCap, expCap]
    growth_poly [hu, hv, hww, hpkA, hskA, hpkB, hskB, hd, hn]
  have hpreserve : ∀ ctx req ds, inv ctx ds →
      ∀ result ∈ (ProbComp.eval (ddhSimHandler F S ctx req ds)).support,
        inv ctx result.2 ∧
          (encDDHSimState result.2).length ≤ (encDDHSimState ds).length + growth ctx req.2 := by
    intro ctx ⟨op, req⟩ ds ⟨hinvA, hinvB⟩ res hres
    by_cases hab : ds.aborted = true
    · simp only [ddhSimHandler, hab, ↓reduceIte, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hres
      subst hres; exact ⟨⟨hinvA, hinvB⟩, Nat.le_add_right _ _⟩
    · simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte] at hres
      cases op with
      | getParams =>
        simp only [beq_self_eq_true, ↓reduceIte, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hres
        subst hres; exact ⟨⟨hinvA, hinvB⟩, Nat.le_add_right _ _⟩
      | sendInit =>
        simp only [show (BR93Op.sendInit == .getParams) = false from rfl,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hres
        by_cases hi : (ds.st.alice.length == ctx.iStar) = true
        · rw [ite_eq_left hi] at hres
          simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff] at hres
          rcases hres with ⟨sigA, hsigA, rfl⟩
          have hpLen : (encSignedDHAuthPayload (.init ctx.pkA ctx.pkB ctx.uWord)).length ≤
              payCap ctx req.length := by
            enc_len [encSignedDHAuthPayload_apply, encSignedDHAuthPayload_toSum,
              encSignedDHAuthPayloadPayload, payCap, pkCap, shareCap]
          have hsigLen := hSignA ctx _ sigA hpLen hsigA
          have hmsgLen : (encSignedDHWireMsg ⟨ctx.uWord, sigA⟩).length ≤
              2 * shareCap ctx + sigCap ctx req.length + 1 := by
            enc_len [encSignedDHWireMsg_apply, encSignedDHWireMsgFields, shareCap]
          have huSh : ctx.uWord.length ≤ shareCap ctx := by dsimp only [shareCap]; omega
          have hph := length_encPhase_le .running
          have hslotLen : (encBR93Slot ⟨[], encSignedDHWireMsg ⟨ctx.uWord, sigA⟩, [],
              ctx.uWord, [], .running, [], false⟩).length ≤
              6 * shareCap ctx + 2 * sigCap ctx req.length + 25 := by
            enc_len [encBR93Slot_apply]
          have happ := length_encList_append_singleton encBR93Slot ds.st.alice
            ⟨[], encSignedDHWireMsg ⟨ctx.uWord, sigA⟩, [], ctx.uWord, [], .running, [], false⟩
          refine ⟨⟨fun s hs => ?_, hinvB⟩, ?_⟩
          · simp only [List.mem_append, List.mem_singleton] at hs
            rcases hs with hs | rfl
            · exact hinvA s hs
            · refine ⟨Nat.zero_le _, by simp [shareCap]; omega, ?_⟩
              exact congrArg SignedDHWireMsg.share (decSignedDHWireMsg.decode_enc _)
          · enc_len [growth, encDDHSimState_apply, encBR93State_apply]
        · rw [ite_eq_right hi] at hres
          simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff] at hres
          rcases hres with ⟨a, ha, sigA, hsigA, rfl⟩
          have haLen : (encNat a).length ≤ expCap ctx := hExpLen (ctx.n, ctx.d) a ha
          have hxLen :
              (F.smul (ctx.d, a, F.encode ctx.d (F.generator ctx.d))).length ≤ shareCap ctx :=
            (hSmulBound ctx a _ haLen (hGenBound ctx)).trans (by simp [shareCap]; omega)
          have hpLen : (encSignedDHAuthPayload (.init ctx.pkA ctx.pkB
              (F.smul (ctx.d, a, F.encode ctx.d (F.generator ctx.d))))).length ≤
              payCap ctx req.length := by
            enc_len [encSignedDHAuthPayload_apply, encSignedDHAuthPayload_toSum,
              encSignedDHAuthPayloadPayload, payCap, pkCap]
          have hsigLen := hSignA ctx _ sigA hpLen hsigA
          have hmsgLen : (encSignedDHWireMsg
              ⟨F.smul (ctx.d, a, F.encode ctx.d (F.generator ctx.d)), sigA⟩).length ≤
              2 * shareCap ctx + sigCap ctx req.length + 1 := by
            enc_len [encSignedDHWireMsg_apply, encSignedDHWireMsgFields]
          have hph := length_encPhase_le .running
          have hslotLen : (encBR93Slot ⟨encNat a, encSignedDHWireMsg
              ⟨F.smul (ctx.d, a, F.encode ctx.d (F.generator ctx.d)), sigA⟩, [],
              F.smul (ctx.d, a, F.encode ctx.d (F.generator ctx.d)), [], .running, [],
              false⟩).length ≤
              2 * expCap ctx + 6 * shareCap ctx + 2 * sigCap ctx req.length + 20 := by
            enc_len [encBR93Slot_apply]
          have happ := length_encList_append_singleton encBR93Slot ds.st.alice
            ⟨encNat a, encSignedDHWireMsg
              ⟨F.smul (ctx.d, a, F.encode ctx.d (F.generator ctx.d)), sigA⟩, [],
              F.smul (ctx.d, a, F.encode ctx.d (F.generator ctx.d)), [], .running, [], false⟩
          refine ⟨⟨fun s hs => ?_, hinvB⟩, ?_⟩
          · simp only [List.mem_append, List.mem_singleton] at hs
            rcases hs with hs | rfl
            · exact hinvA s hs
            · exact ⟨haLen, hxLen, congrArg SignedDHWireMsg.share (decSignedDHWireMsg.decode_enc _)⟩
          · enc_len [growth, encDDHSimState_apply, encBR93State_apply]
      | sendRespond =>
        simp only [show (BR93Op.sendRespond == .getParams) = false from rfl,
          show (BR93Op.sendRespond == .sendInit) = false from rfl,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hres
        let w := decSignedDHWireMsg.decode req
        by_cases hok : (encSignedDHWireMsg w == req &&
            S.verify ctx.pkA (encSignedDHAuthPayload (.init ctx.pkA ctx.pkB w.share)) w.sig &&
            (ds.st.alice.any fun a => a.share1 == w.share)) = true
        · rw [ite_eq_left hok] at hres
          have hws : w.share.length ≤ wireCap (finCap req.length + req.length) :=
            (hDecWire req).1.trans (hWireMono (Nat.le_add_left _ _))
          by_cases hj : (ds.st.bob.length == ctx.jStar) = true
          · rw [ite_eq_left hj] at hres
            simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
              PMF.mem_support_pure_iff] at hres
            rcases hres with ⟨sigB, hsigB, rfl⟩
            have hpLen : (encSignedDHAuthPayload (.respond ctx.pkA ctx.pkB w.share
                ctx.vWord)).length ≤ payCap ctx req.length := by
              enc_len [encSignedDHAuthPayload_apply, encSignedDHAuthPayload_toSum,
                encSignedDHAuthPayloadPayload, payCap, pkCap, shareCap]
            have hsigLen := hSignB ctx _ sigB hpLen hsigB
            have hmsgLen : (encSignedDHWireMsg ⟨ctx.vWord, sigB⟩).length ≤
                2 * shareCap ctx + sigCap ctx req.length + 1 := by
              enc_len [encSignedDHWireMsg_apply, encSignedDHWireMsgFields, shareCap]
            let keyExpr := if (w.share == ctx.uWord) = true then ctx.wWord
              else match ds.st.alice.zipIdx.find? fun p =>
                  p.1.share1 == w.share && p.2 != ctx.iStar with
                | some p => F.smul (ctx.d, ofBits p.1.ephState, ctx.vWord)
                | none => []
            have hkLen : keyExpr.length ≤ keyCap ctx req.length := by
              dsimp only [keyExpr]
              split_ifs
              · exact Nat.le_add_left _ _
              · cases hfind : ds.st.alice.zipIdx.find? fun p =>
                    p.1.share1 == w.share && p.2 != ctx.iStar with
                | none => exact Nat.zero_le _
                | some p =>
                  have hpMem : p.1 ∈ ds.st.alice := by
                    have hpm := List.mem_of_find?_eq_some hfind
                    rw [List.mem_iff_getElem] at hpm
                    rcases hpm with ⟨k, hk, heq⟩
                    simp only [List.length_zipIdx] at hk
                    simp only [List.getElem_zipIdx] at heq
                    rw [← congrArg Prod.fst heq]
                    exact List.getElem_mem hk
                  have heph : p.1.ephState.length ≤ expCap ctx := (hinvA p.1 hpMem).1
                  exact (hSmulBound ctx _ _
                    ((hofBitsLen ctx p.1.ephState heph).trans (Nat.le_add_left _ _))
                    (by simp [shareCap]; omega)).trans (Nat.le_add_right _ _)
            have hvSh : ctx.vWord.length ≤ shareCap ctx := by dsimp only [shareCap]; omega
            have hph := length_encPhase_le .finished
            have hslotLen : (encBR93Slot ⟨[], req, encSignedDHWireMsg ⟨ctx.vWord, sigB⟩,
                w.share, ctx.vWord, .finished, keyExpr, false⟩).length ≤
                2 * req.length + 6 * shareCap ctx + 2 * sigCap ctx req.length +
                  2 * wireCap (finCap req.length + req.length) +
                  2 * keyCap ctx req.length + 25 := by
              enc_len [encBR93Slot_apply]
            have happ := length_encList_append_singleton encBR93Slot ds.st.bob
              ⟨[], req, encSignedDHWireMsg ⟨ctx.vWord, sigB⟩, w.share, ctx.vWord, .finished,
                keyExpr, false⟩
            dsimp only [keyExpr, w] at hkLen hslotLen happ
            refine ⟨⟨hinvA, fun b hb => ?_⟩, ?_⟩
            · simp only [List.mem_append, List.mem_singleton] at hb
              rcases hb with hb | rfl
              · exact hinvB b hb
              · exact Nat.zero_le _
            · enc_len [growth, encDDHSimState_apply, encBR93State_apply]
          · rw [ite_eq_right hj] at hres
            simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
              PMF.mem_support_pure_iff] at hres
            rcases hres with ⟨b, hb, sigB, hsigB, rfl⟩
            have hbLen : (encNat b).length ≤ expCap ctx := hExpLen (ctx.n, ctx.d) b hb
            have hyLen :
                (F.smul (ctx.d, b, F.encode ctx.d (F.generator ctx.d))).length ≤ shareCap ctx :=
              (hSmulBound ctx b _ hbLen (hGenBound ctx)).trans (by simp [shareCap]; omega)
            have hkLen : (F.smul (ctx.d, b, w.share)).length ≤ keyCap ctx req.length :=
              (hSmulBound ctx b w.share (hbLen.trans (Nat.le_add_right _ _))
                (hws.trans (Nat.le_add_right _ _))).trans (Nat.le_add_right _ _)
            have hpLen : (encSignedDHAuthPayload (.respond ctx.pkA ctx.pkB w.share
                (F.smul (ctx.d, b, F.encode ctx.d (F.generator ctx.d))))).length ≤
                payCap ctx req.length := by
              enc_len [encSignedDHAuthPayload_apply, encSignedDHAuthPayload_toSum,
                encSignedDHAuthPayloadPayload, payCap, pkCap]
            have hsigLen := hSignB ctx _ sigB hpLen hsigB
            have hmsgLen : (encSignedDHWireMsg
                ⟨F.smul (ctx.d, b, F.encode ctx.d (F.generator ctx.d)), sigB⟩).length ≤
                2 * shareCap ctx + sigCap ctx req.length + 1 := by
              enc_len [encSignedDHWireMsg_apply, encSignedDHWireMsgFields]
            have hph := length_encPhase_le .finished
            have hslotLen : (encBR93Slot ⟨encNat b, req, encSignedDHWireMsg
                ⟨F.smul (ctx.d, b, F.encode ctx.d (F.generator ctx.d)), sigB⟩, w.share,
                F.smul (ctx.d, b, F.encode ctx.d (F.generator ctx.d)), .finished,
                F.smul (ctx.d, b, w.share), false⟩).length ≤
                2 * expCap ctx + 2 * req.length + 6 * shareCap ctx + 2 * sigCap ctx req.length +
                  2 * wireCap (finCap req.length + req.length) +
                  2 * keyCap ctx req.length + 25 := by
              enc_len [encBR93Slot_apply]
            have happ := length_encList_append_singleton encBR93Slot ds.st.bob
              ⟨encNat b, req, encSignedDHWireMsg
                ⟨F.smul (ctx.d, b, F.encode ctx.d (F.generator ctx.d)), sigB⟩, w.share,
                F.smul (ctx.d, b, F.encode ctx.d (F.generator ctx.d)), .finished,
                F.smul (ctx.d, b, w.share), false⟩
            dsimp only [w] at hslotLen happ
            refine ⟨⟨hinvA, fun sl hsl => ?_⟩, ?_⟩
            · simp only [List.mem_append, List.mem_singleton] at hsl
              rcases hsl with hsl | rfl
              · exact hinvB sl hsl
              · exact hbLen
            · enc_len [growth, encDDHSimState_apply, encBR93State_apply]
        · rw [ite_eq_right hok] at hres
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
          subst hres; exact ⟨⟨hinvA, hinvB⟩, Nat.le_add_right _ _⟩
      | sendFinish =>
        simp only [show (BR93Op.sendFinish == .getParams) = false from rfl,
          show (BR93Op.sendFinish == .sendInit) = false from rfl,
          show (BR93Op.sendFinish == .sendRespond) = false from rfl,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hres
        let f := decBR93FinishReq.decode req
        cases hget : ds.st.alice[f.sessionIdx]? with
        | none =>
          rw [hget] at hres
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
          subst hres; exact ⟨⟨hinvA, hinvB⟩, Nat.le_add_right _ _⟩
        | some slot =>
          rw [hget] at hres
          dsimp only at hres
          have hmem : slot ∈ ds.st.alice := List.mem_of_getElem? hget
          obtain ⟨heph, hsh1, hw1eq⟩ := hinvA slot hmem
          have hfm : f.message.length ≤ finCap req.length := hDecFin req
          have hw2s' : (decSignedDHWireMsg.decode f.message).share.length ≤
              wireCap (finCap req.length + req.length) :=
            (hDecWire f.message).1.trans (hWireMono (hfm.trans (Nat.le_add_right _ _)))
          have hMemSet {l : List BR93Slot} {i : ℕ} {v x : BR93Slot} (hx : x ∈ l.set i v) :
              x ∈ l ∨ x = v := by
            rw [List.mem_iff_getElem] at hx
            rcases hx with ⟨j, hj, rfl⟩
            by_cases hji : j = i
            · right; subst hji; simp
            · left; rw [List.getElem_set_ne (Ne.symm hji)]; exact List.getElem_mem _
          by_cases hrun : (slot.phase == .running) = true
          · rw [ite_eq_left hrun] at hres
            let w1 := decSignedDHWireMsg.decode slot.msg1
            let w2 := decSignedDHWireMsg.decode f.message
            by_cases hok : (encSignedDHWireMsg w2 == f.message &&
                S.verify ctx.pkB
                  (encSignedDHAuthPayload (.respond ctx.pkA ctx.pkB w1.share w2.share)) w2.sig &&
                (ds.st.bob.any fun b => b.share1 == w1.share && b.share2 == w2.share)) = true
            · rw [ite_eq_left hok] at hres
              have hph := length_encPhase_le .finished
              have hbool : (encBool slot.revealed).length = 1 := by cases slot.revealed <;> rfl
              have hSetBound (k : List Bool) (hk : k.length ≤ keyCap ctx req.length) :
                  (encList encBR93Slot (ds.st.alice.set f.sessionIdx
                    { slot with
                      msg2 := f.message
                      share2 := w2.share
                      phase := .finished
                      sessionKey := k })).length ≤
                    (encList encBR93Slot ds.st.alice).length +
                      4 * f.message.length + 4 * w2.share.length + 4 * k.length + 16 := by
                have h := length_encList_set_eq encBR93Slot ds.st.alice f.sessionIdx slot
                  { slot with
                    msg2 := f.message
                    share2 := w2.share
                    phase := .finished
                    sessionKey := k } hget
                simp only [encBR93Slot_apply, encBR93SlotFields, length_encProd,
                  encBits_apply, hbool] at h
                omega
              by_cases hi : (f.sessionIdx == ctx.iStar) = true
              · rw [ite_eq_left hi] at hres
                simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
                subst hres
                let keyExpr := if (w2.share == ctx.vWord) = true then ctx.wWord
                  else match ds.st.bob.zipIdx.find? fun p =>
                      p.1.share1 == w1.share && p.1.share2 == w2.share && p.2 != ctx.jStar with
                    | some p => F.smul (ctx.d, ofBits p.1.ephState, ctx.uWord)
                    | none => []
                have hkLen : keyExpr.length ≤ keyCap ctx req.length := by
                  dsimp only [keyExpr]
                  split_ifs
                  · exact Nat.le_add_left _ _
                  · cases hfind : ds.st.bob.zipIdx.find? fun p =>
                        p.1.share1 == w1.share && p.1.share2 == w2.share && p.2 != ctx.jStar with
                    | none => exact Nat.zero_le _
                    | some p =>
                      have hpMem : p.1 ∈ ds.st.bob := by
                        have hpm := List.mem_of_find?_eq_some hfind
                        rw [List.mem_iff_getElem] at hpm
                        rcases hpm with ⟨k, hk, heq⟩
                        simp only [List.length_zipIdx] at hk
                        simp only [List.getElem_zipIdx] at heq
                        rw [← congrArg Prod.fst heq]
                        exact List.getElem_mem hk
                      have hbeph : p.1.ephState.length ≤ expCap ctx := hinvB p.1 hpMem
                      exact (hSmulBound ctx _ _
                        ((hofBitsLen ctx p.1.ephState hbeph).trans (Nat.le_add_left _ _))
                        (by simp [shareCap]; omega)).trans (Nat.le_add_right _ _)
                have hsetLen := hSetBound keyExpr hkLen
                dsimp only [keyExpr, f, w1, w2] at hkLen hsetLen hfm hw2s'
                refine ⟨⟨fun a ha => ?_, hinvB⟩, ?_⟩
                · rcases hMemSet ha with ha | rfl
                  · exact hinvA a ha
                  · exact ⟨heph, hsh1, hw1eq⟩
                · enc_len [growth, encDDHSimState_apply, encBR93State_apply]
              · rw [ite_eq_right hi] at hres
                simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
                subst hres
                have hkLen : (F.smul (ctx.d, ofBits slot.ephState, w2.share)).length ≤
                    keyCap ctx req.length :=
                  (hSmulBound ctx _ _
                    ((hofBitsLen ctx slot.ephState heph).trans (Nat.le_add_left _ _))
                    (hw2s'.trans (Nat.le_add_right _ _))).trans (Nat.le_add_right _ _)
                have hsetLen := hSetBound (F.smul (ctx.d, ofBits slot.ephState, w2.share)) hkLen
                dsimp only [f, w2] at hkLen hsetLen hfm hw2s'
                refine ⟨⟨fun a ha => ?_, hinvB⟩, ?_⟩
                · rcases hMemSet ha with ha | rfl
                  · exact hinvA a ha
                  · exact ⟨heph, hsh1, hw1eq⟩
                · enc_len [growth, encDDHSimState_apply, encBR93State_apply]
            · rw [ite_eq_right hok] at hres
              simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
              subst hres; exact ⟨⟨hinvA, hinvB⟩, Nat.le_add_right _ _⟩
          · rw [ite_eq_right hrun] at hres
            simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
            subst hres; exact ⟨⟨hinvA, hinvB⟩, Nat.le_add_right _ _⟩
      | reveal =>
        simp only [show (BR93Op.reveal == .getParams) = false from rfl,
          show (BR93Op.reveal == .sendInit) = false from rfl,
          show (BR93Op.reveal == .sendRespond) = false from rfl,
          show (BR93Op.reveal == .sendFinish) = false from rfl,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hres
        let r := decBR93SessionRef.decode req
        cases hget : ds.st.getSlot r.role r.sessionIdx with
        | none =>
          rw [hget] at hres
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
          subst hres; exact ⟨⟨hinvA, hinvB⟩, Nat.le_add_right _ _⟩
        | some slot =>
          rw [hget] at hres
          dsimp only at hres
          by_cases hok : (slot.phase == .finished &&
              !ds.st.isTestedOrPartner r.role r.sessionIdx slot) = true
          · rw [ite_eq_left hok] at hres
            by_cases hab' : ((r.role == .left && r.sessionIdx == ctx.iStar && ds.aliceUsedW) ||
                (r.role == .right && r.sessionIdx == ctx.jStar && ds.bobUsedW)) = true
            · rw [ite_eq_left hab'] at hres
              simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
              subst hres
              refine ⟨⟨hinvA, hinvB⟩, ?_⟩
              enc_len [growth, encDDHSimState_apply, encBR93State_apply]
            · rw [ite_eq_right hab'] at hres
              simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
              subst hres
              have hSetPres (l : List BR93Slot) (i : ℕ) (hgi : l[i]? = some slot) :
                  (encList encBR93Slot (l.set i { slot with revealed := true })).length =
                    (encList encBR93Slot l).length := by
                have h := length_encList_set_eq encBR93Slot l i slot { slot with revealed := true }
                  hgi
                have hlen1 : (encBool slot.revealed).length = 1 := by cases slot.revealed <;> rfl
                have hlen2 : (encBool true).length = 1 := rfl
                simp only [encBR93Slot_apply, encBR93SlotFields, length_encProd,
                  hlen1, hlen2] at h
                omega
              have hMemSet {l : List BR93Slot} {i : ℕ} {v x : BR93Slot} (hx : x ∈ l.set i v) :
                  x ∈ l ∨ x = v := by
                rw [List.mem_iff_getElem] at hx
                rcases hx with ⟨j, hj, rfl⟩
                by_cases hji : j = i
                · right; subst hji; simp
                · left; rw [List.getElem_set_ne (Ne.symm hji)]; exact List.getElem_mem _
              cases hrole : r.role with
              | left =>
                simp only [BR93State.getSlot, hrole, beq_self_eq_true, ↓reduceIte] at hget
                have hlen := hSetPres ds.st.alice r.sessionIdx hget
                dsimp only [r] at hlen
                have hmem := hinvA slot (List.mem_of_getElem? hget)
                refine ⟨⟨fun a ha => ?_, ?_⟩, ?_⟩
                · simp only [BR93State.setSlot, beq_self_eq_true, ↓reduceIte] at ha
                  rcases hMemSet ha with ha | rfl
                  · exact hinvA a ha
                  · exact hmem
                · simp only [BR93State.setSlot, beq_self_eq_true, ↓reduceIte]
                  exact hinvB
                · simp only [BR93State.setSlot, beq_self_eq_true, ↓reduceIte]
                  enc_len [growth, encDDHSimState_apply, encBR93State_apply]
              | right =>
                simp only [BR93State.getSlot, hrole, show (Role.right == .left) = false from rfl,
                  Bool.false_eq_true, ↓reduceIte] at hget
                have hlen := hSetPres ds.st.bob r.sessionIdx hget
                dsimp only [r] at hlen
                have hmem := hinvB slot (List.mem_of_getElem? hget)
                refine ⟨⟨?_, fun b hb => ?_⟩, ?_⟩
                · simp only [BR93State.setSlot, show (Role.right == .left) = false from rfl,
                    Bool.false_eq_true, ↓reduceIte]
                  exact hinvA
                · simp only [BR93State.setSlot, show (Role.right == .left) = false from rfl,
                    Bool.false_eq_true, ↓reduceIte] at hb
                  rcases hMemSet hb with hb | rfl
                  · exact hinvB b hb
                  · exact hmem
                · simp only [BR93State.setSlot, show (Role.right == .left) = false from rfl,
                    Bool.false_eq_true, ↓reduceIte]
                  enc_len [growth, encDDHSimState_apply, encBR93State_apply]
          · rw [ite_eq_right hok] at hres
            simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
            subst hres; exact ⟨⟨hinvA, hinvB⟩, Nat.le_add_right _ _⟩
      | corrupt =>
        simp only [show (BR93Op.corrupt == .getParams) = false from rfl,
          show (BR93Op.corrupt == .sendInit) = false from rfl,
          show (BR93Op.corrupt == .sendRespond) = false from rfl,
          show (BR93Op.corrupt == .sendFinish) = false from rfl,
          show (BR93Op.corrupt == .reveal) = false from rfl,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hres
        by_cases ht : ds.st.tested = true
        · rw [ite_eq_left ht] at hres
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
          subst hres; exact ⟨⟨hinvA, hinvB⟩, Nat.le_add_right _ _⟩
        · rw [ite_eq_right ht] at hres
          cases hrole : decRole.decode req <;>
            simp only [hrole, beq_self_eq_true, show (Role.right == .left) = false from rfl,
              Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
              PMF.mem_support_pure_iff] at hres <;>
            subst hres <;>
            exact ⟨⟨hinvA, hinvB⟩, by enc_len [growth, encDDHSimState_apply, encBR93State_apply]⟩
      | test =>
        simp only [show (BR93Op.test == .getParams) = false from rfl,
          show (BR93Op.test == .sendInit) = false from rfl,
          show (BR93Op.test == .sendRespond) = false from rfl,
          show (BR93Op.test == .sendFinish) = false from rfl,
          show (BR93Op.test == .reveal) = false from rfl,
          show (BR93Op.test == .corrupt) = false from rfl,
          Bool.false_eq_true, ↓reduceIte] at hres
        let r := decBR93SessionRef.decode req
        by_cases hguard : (ds.st.tested || ds.st.corruptedAlice || ds.st.corruptedBob) = true
        · rw [ite_eq_left hguard] at hres
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
          subst hres; exact ⟨⟨hinvA, hinvB⟩, Nat.le_add_right _ _⟩
        · rw [ite_eq_right hguard] at hres
          cases hget : ds.st.getSlot r.role r.sessionIdx with
          | none =>
            rw [hget] at hres
            simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
            subst hres; exact ⟨⟨hinvA, hinvB⟩, Nat.le_add_right _ _⟩
          | some slot =>
            rw [hget] at hres
            dsimp only at hres
            by_cases hfr : (slot.phase == .finished && !slot.revealed &&
                !ds.st.hasPartnerRevealed r.role slot) = true
            · rw [ite_eq_left hfr] at hres
              simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
              subst hres
              have href := hDecRef req
              have hrole1 := length_encRole (decBR93SessionRef.decode req).role
              have hrole2 := length_encRole ds.st.testRole
              refine ⟨⟨hinvA, hinvB⟩, ?_⟩
              enc_len [growth, encDDHSimState_apply, encBR93State_apply]
            · rw [ite_eq_right hfr] at hres
              simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
              subst hres; exact ⟨⟨hinvA, hinvB⟩, Nat.le_add_right _ _⟩
  have hrun : IsPPTOn (encDDHSimCtx F) (encProd encBool encDDHSimState)
      (fun ctx => (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (ddhSimHandler F S ctx))
        (adversary ctx.n [])).run {}) :=
    IsOraclePPT.run_interpret_preprocess_of_bounded_growth hadv
      (prepare := fun ctx => (ctx.n, [])) (by realize_ppt) hhandler
      (initial := fun _ => {}) (by realize_ppt) inv
      (fun _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩) hgrowth_poly hpreserve
  have hprep : ComputableInPolyTime
      (fun x : F.DDHInput =>
        (x.secParam, x.groupParameters, F.encode _ x.leftPublic,
          F.encode _ x.rightPublic, F.encode _ x.candidateShared))
      F.encDDHInput
      (encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encBits)))) :=
    (ComputableInPolyTime.id' (encIn := F.encDDHInput)).of_enc_eq fun x =>
      (F.encDDHInput_apply x).symm
  have hTarget : ComputableInPolyTime
      (fun p : ℕ × ℕ × BR93State => isTargetPair p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBR93State)) encBool := by
    have _ : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 != p.2)
        (encProd encNat encUnary) encBool :=
      (ComputableInPolyTime.of_finite Bool.not).comp
        ((ComputableInPolyTime.fst encNat encUnary).beq
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encNat encUnary)))
    have _ : ComputableInPolyTime (fun r : Role => r == .left) encRole encBool :=
      ComputableInPolyTime.beq (encA := encRole) ComputableInPolyTime.id'
        (ComputableInPolyTime.const _)
    realize_ppt [isTargetPair]
  have hDyadic : IsPPTOn encUnary encUnary (fun n => ProbComp.sampleDyadicIndex (qBound n)) :=
    isPPTOn_sampleDyadicIndex hqBound
  have _ : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary
  have hSec : ComputableInPolyTime (fun x : F.DDHInput => x.secParam) F.encDDHInput encUnary :=
    hprep.fst'
  have hDesc : ComputableInPolyTime (fun x : F.DDHInput => x.groupParameters)
      F.encDDHInput F.encDesc := hprep.snd'.fst'
  have hU : ComputableInPolyTime (fun x : F.DDHInput => F.encode _ x.leftPublic)
      F.encDDHInput encBits := hprep.snd'.snd'.fst'
  have hV : ComputableInPolyTime (fun x : F.DDHInput => F.encode _ x.rightPublic)
      F.encDDHInput encBits := hprep.snd'.snd'.snd'.fst'
  have hW : ComputableInPolyTime (fun x : F.DDHInput => F.encode _ x.candidateShared)
      F.encDDHInput encBits := hprep.snd'.snd'.snd'.snd'
  have _ := S.keyGen_ppt
  have _ := hDyadic
  have _ := hrun
  have _ := hTarget
  unfold PrimeOrderGroupFamily.DDHDistinguisher.IsPPT signedDHToDDH
  realize_ppt

end Cslib.Crypto.Protocols.AKE
