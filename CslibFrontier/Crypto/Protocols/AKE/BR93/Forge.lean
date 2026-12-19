/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.BR93.Hop1
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.UntilBad
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.LazyDraw
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# BR93 Hop 2: EUF-CMA forgery reductions for signed ephemeral Diffie–Hellman

Constructs the explicit certified EUF-CMA reductions `signedDHToEUFCMAA` (initiator signature
authentication) and `signedDHToEUFCMAB` (responder signature authentication), proves their
uniform strict oracle-PPT certificates, and proves the corresponding hybrid advantage bounds for
`CslibFrontier.Crypto.Protocols.AKE.BR93`.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Hop 2: EUF-CMA forgery reductions (`signedDHToEUFCMAA`, `signedDHToEUFCMAB`) -/

private structure ForgeSimCtx (F : PrimeOrderGroupFamily) where
  n : ℕ
  d : F.Desc
  pkSelf : List Bool
  pkOther : List Bool
  skOther : List Bool

private enc_structure encForgeSimCtx (F : PrimeOrderGroupFamily) : ForgeSimCtx F where
  n : encUnary, d : F.encDesc, pkSelf : encBits, pkOther : encBits, skOther : encBits

private structure ForgeSimState where
  st : BR93State := {}
  forged : Bool := false
  forgedMsg : List Bool := []
  forgedSig : List Bool := []
  deriving DecidableEq, Repr

private enc_structure encForgeSimState : ForgeSimState where
  st : encBR93State, forged : encBool, forgedMsg : encBits, forgedSig : encBits

private noncomputable def forgeSimHandler (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool) (ctx : ForgeSimCtx F)
    (req : BR93Op × List Bool) (fs : ForgeSimState) :
    FunctionOracleComp Unit (List Bool × ForgeSimState) :=
  if fs.forged then
    pure ([], fs)
  else
    let pkA := if forBob then ctx.pkOther else ctx.pkSelf
    let pkB := if forBob then ctx.pkSelf else ctx.pkOther
    if req.1 == .getParams then
      pure (encBR93Public F ⟨ctx.d, pkA, pkB⟩, fs)
    else if req.1 == .sendInit then
      ProbOracleComp.sample (F.sampleExp ctx.n ctx.d) >>= fun a =>
        let shareX := F.smul (ctx.d, a, F.encode ctx.d (F.generator ctx.d))
        let payload := encSignedDHAuthPayload (.init pkA pkB shareX)
        (if forBob then
          ProbOracleComp.sample (S.sign ctx.skOther payload)
        else
          (List.take (sigBound ctx.n payload.length)) <$> ProbOracleComp.query ((), payload)) >>=
        fun sigA =>
          let msg1 := encSignedDHWireMsg ⟨shareX, sigA⟩
          let slot : BR93Slot := ⟨encNat a, msg1, [], shareX, [], .running, [], false⟩
          pure (msg1, { fs with st := { fs.st with alice := fs.st.alice ++ [slot] } })
    else if req.1 == .sendRespond then
      let w := decSignedDHWireMsg.decode req.2
      if encSignedDHWireMsg w == req.2 &&
          S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig then
        if !(fs.st.alice.any fun a => a.share1 == w.share) then
          if forBob then
            pure (encBR93RespondReply ⟨[], false⟩, fs)
          else
            pure (encBR93RespondReply ⟨[], false⟩,
              { fs with
                forged := true
                forgedMsg := encSignedDHAuthPayload (.init pkA pkB w.share)
                forgedSig := w.sig })
        else
          ProbOracleComp.sample (F.sampleExp ctx.n ctx.d) >>= fun b =>
            let shareY := F.smul (ctx.d, b, F.encode ctx.d (F.generator ctx.d))
            let payload := encSignedDHAuthPayload (.respond pkA pkB w.share shareY)
            (if forBob then
              (List.take (sigBound ctx.n payload.length)) <$> ProbOracleComp.query ((), payload)
            else
              ProbOracleComp.sample (S.sign ctx.skOther payload)) >>=
            fun sigB =>
              let msg2 := encSignedDHWireMsg ⟨shareY, sigB⟩
              let key := F.smul (ctx.d, b, w.share)
              let slot : BR93Slot := ⟨[], req.2, msg2, w.share, shareY, .finished, key, false⟩
              pure (encBR93RespondReply ⟨msg2, true⟩,
                { fs with st := { fs.st with bob := fs.st.bob ++ [slot] } })
      else
        pure (encBR93RespondReply ⟨[], false⟩, fs)
    else if req.1 == .sendFinish then
      let f := decBR93FinishReq.decode req.2
      match fs.st.alice[f.sessionIdx]? with
      | none => pure (encBool false, fs)
      | some slot =>
        if slot.phase == .running then
          let w1 := decSignedDHWireMsg.decode slot.msg1
          let w2 := decSignedDHWireMsg.decode f.message
          if encSignedDHWireMsg w2 == f.message &&
              S.verify pkB (encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share)) w2.sig then
            if forBob && !(fs.st.bob.any fun b => b.share1 == w1.share && b.share2 == w2.share) then
              pure (encBool false,
                { fs with
                  forged := true
                  forgedMsg := encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share)
                  forgedSig := w2.sig })
            else
              let key := F.smul (ctx.d, ofBits slot.ephState, w2.share)
              let slot' : BR93Slot :=
                { slot with
                  msg2 := f.message
                  share2 := w2.share
                  phase := .finished
                  sessionKey := key }
              pure (encBool true,
                { fs with st := { fs.st with alice := fs.st.alice.set f.sessionIdx slot' } })
          else
            pure (encBool false, fs)
        else
          pure (encBool false, fs)
    else if req.1 == .reveal then
      let r := decBR93SessionRef.decode req.2
      match fs.st.getSlot r.role r.sessionIdx with
      | none => pure ([], fs)
      | some slot =>
        if slot.phase == .finished && !fs.st.isTestedOrPartner r.role r.sessionIdx slot then
          pure (slot.sessionKey,
            { fs with st := fs.st.setSlot r.role r.sessionIdx { slot with revealed := true } })
        else
          pure ([], fs)
    else if req.1 == .corrupt then
      let role := decRole.decode req.2
      if fs.st.tested then
        pure ([], fs)
      else if role == .left then
        pure ([], { fs with st := { fs.st with corruptedAlice := true } })
      else
        pure ([], { fs with st := { fs.st with corruptedBob := true } })
    else
      let r := decBR93SessionRef.decode req.2
      if fs.st.tested || fs.st.corruptedAlice || fs.st.corruptedBob then
        pure ([], fs)
      else
        match fs.st.getSlot r.role r.sessionIdx with
        | none => pure ([], fs)
        | some slot =>
          if slot.phase == .finished && !slot.revealed &&
              !fs.st.hasPartnerRevealed r.role slot then
            let st' : BR93State :=
              { fs.st with tested := true, testRole := r.role, testIdx := r.sessionIdx }
            if !ideal then
              pure (encSilentOption encBits (some slot.sessionKey), { fs with st := st' })
            else if fs.st.isAuthenticated r.role slot then do
              let c ← ProbOracleComp.sample (F.sampleExp ctx.n ctx.d)
              let k := F.smul (ctx.d, c, F.encode ctx.d (F.generator ctx.d))
              return (encSilentOption encBits (some k), { fs with st := st' })
            else
              pure (encSilentOption encBits none, { fs with st := st' })
          else
            pure ([], fs)

private noncomputable def signedDHToEUFCMA (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool)
    (adversary : BR93Adversary) : Forger :=
  fun n pkSelf => do
    let d ← ProbOracleComp.sample (setupComp n)
    let keysOther ← ProbOracleComp.sample (S.keyGen n)
    let ctx : ForgeSimCtx F := ⟨n, d, pkSelf, keysOther.1, keysOther.2⟩
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (forgeSimHandler F S sigBound forBob ideal ctx))
      (adversary n [])).run {}
    return (out.2.forgedMsg, out.2.forgedSig)

/-- Explicit EUF-CMA reduction against Alice's signing key (`forBob = false`): simulates `signedDH`
using the signing oracle for `pkA` and extracts the first forged Alice share accepted by Bob. -/
noncomputable def signedDHToEUFCMAA (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (ideal : Bool)
    (adversary : BR93Adversary) : Forger :=
  signedDHToEUFCMA F S setupComp sigBound false ideal adversary

/-- Explicit EUF-CMA reduction against Bob's signing key (`forBob = true`): simulates `signedDH`
with forged Alice shares rejected, using the signing oracle for `pkB`, and extracts the first
forged Bob response accepted by Alice. -/
noncomputable def signedDHToEUFCMAB (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (ideal : Bool)
    (adversary : BR93Adversary) : Forger :=
  signedDHToEUFCMA F S setupComp sigBound true ideal adversary

private theorem isOraclePPTOn_forgeSimHandler (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn
      (encHandlerCall (encForgeSimCtx F) (encFinEnum BR93Op) encForgeSimState)
      (encProd encBits encForgeSimState)
      (fun ⟨ctx, req, fs⟩ => forgeSimHandler F S sigBound forBob ideal ctx req fs) := by
  have _ := decSignedDHWireMsg.computableInPolyTime
  have _ := decBR93FinishReq.computableInPolyTime
  have _ := decBR93SessionRef.computableInPolyTime
  have _ := decRole.computableInPolyTime
  have _ := F.computableInPolyTime_smul
  have _ : ComputableInPolyTime (fun d : F.Desc => F.encode d (F.generator d))
      F.encDesc encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_generator ComputableInPolyTime.id'
  have _ : IsPPTOn (encProd encUnary F.encDesc) encNat
      (fun p : ℕ × F.Desc => F.sampleExp p.1 p.2) :=
    F.isPPTOn_sampleExp (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
  have _ := S.sign_ppt
  have _ := S.verify_polyTime
  have hgetSlot : ComputableInPolyTime
      (fun p : BR93State × Role × ℕ => p.1.getSlot p.2.1 p.2.2)
      (encProd encBR93State (encProd encRole encNat)) (encSilentOption encBR93Slot) := by
    realize_ppt [BR93State.getSlot]
  have hsetSlot : ComputableInPolyTime
      (fun p : BR93State × Role × ℕ × BR93Slot => p.1.setSlot p.2.1 p.2.2.1 p.2.2.2)
      (encProd encBR93State (encProd encRole (encProd encNat encBR93Slot))) encBR93State := by
    realize_ppt [BR93State.setSlot]
  have hmatch : ComputableInPolyTime
      (fun p : BR93Slot × BR93Slot => p.1.matchesPartner p.2)
      (encProd encBR93Slot encBR93Slot) encBool := by
    realize_ppt [BR93Slot.matchesPartner]
  have hpartRev : ComputableInPolyTime
      (fun p : BR93State × Role × BR93Slot => p.1.hasPartnerRevealed p.2.1 p.2.2)
      (encProd encBR93State (encProd encRole encBR93Slot)) encBool := by
    realize_ppt [BR93State.hasPartnerRevealed]
  have htested : ComputableInPolyTime
      (fun p : BR93State × Role × ℕ × BR93Slot => p.1.isTestedOrPartner p.2.1 p.2.2.1 p.2.2.2)
      (encProd encBR93State (encProd encRole (encProd encNat encBR93Slot))) encBool := by
    realize_ppt [BR93State.isTestedOrPartner]
  have hauth : ComputableInPolyTime
      (fun p : BR93State × Role × BR93Slot => p.1.isAuthenticated p.2.1 p.2.2)
      (encProd encBR93State (encProd encRole encBR93Slot)) encBool := by
    realize_ppt [BR93State.isAuthenticated]
  have hCheckWire : ComputableInPolyTime
      (fun w : List Bool => encSignedDHWireMsg (decSignedDHWireMsg.decode w) == w)
      encBits encBool :=
    ComputableInPolyTime.beq (encA := encBits)
      (ComputableInPolyTime.encoding_comp decSignedDHWireMsg.computableInPolyTime)
      ComputableInPolyTime.id'
  cases forBob <;> cases ideal <;>
    realize_ppt [forgeSimHandler, encHandlerCall]

private theorem isOraclePPT_signedDHToEUFCMA (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool)
    (adversary : BR93Adversary)
    (hsetup : IsPPTOn encUnary F.encDesc setupComp)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hadv : IsOraclePPT encBool adversary) :
    IsOraclePPT (encProd encBits encBits)
      (signedDHToEUFCMA F S setupComp sigBound forBob ideal adversary) := by
  have hSampleExp : IsPPTOn (encProd encUnary F.encDesc) encNat
      (fun p : ℕ × F.Desc => F.sampleExp p.1 p.2) :=
    F.isPPTOn_sampleExp (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
  have hGen : ComputableInPolyTime (fun d : F.Desc => F.encode d (F.generator d))
      F.encDesc encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_generator (ComputableInPolyTime.id')
  have hhandler := isOraclePPTOn_forgeSimHandler F S sigBound forBob ideal hsigBound
  obtain ⟨cE, dE, hExpLen⟩ := hSampleExp.length_le
  obtain ⟨cG, dG, hGenLen⟩ := hGen.isPPTOn.length_le
  obtain ⟨cM, dM, hSmulLen⟩ := F.computableInPolyTime_smul.isPPTOn.length_le
  obtain ⟨cS, dS, hSignLen⟩ := S.sign_ppt.length_le
  obtain ⟨cB, dB, hSigBndLen⟩ := hsigBound.isPPTOn.length_le
  obtain ⟨cW, dW, hWireLen⟩ := decSignedDHWireMsg.computableInPolyTime.isPPTOn.length_le
  obtain ⟨cF, dF, hFinLen⟩ := decBR93FinishReq.computableInPolyTime.isPPTOn.length_le
  obtain ⟨cR, dR, hRefLen⟩ := decBR93SessionRef.computableInPolyTime.isPPTOn.length_le
  obtain ⟨cN, dN, hOfLen⟩ := Decoder.nat.computableInPolyTime.isPPTOn.length_le
  let expCap (ctx : ForgeSimCtx F) : ℕ :=
    cE * ((encProd encUnary F.encDesc (ctx.n, ctx.d)).length + 1) ^ dE
  let ofExpCap (ctx : ForgeSimCtx F) : ℕ := cN * (expCap ctx + 1) ^ dN
  let genCap (ctx : ForgeSimCtx F) : ℕ := cG * ((F.encDesc ctx.d).length + 1) ^ dG
  let smulCap (ctx : ForgeSimCtx F) (eLen xLen : ℕ) : ℕ :=
    cM * (2 * (F.encDesc ctx.d).length + 2 * eLen + xLen + 5) ^ dM
  let shareCap (ctx : ForgeSimCtx F) : ℕ := smulCap ctx (expCap ctx) (genCap ctx)
  let wireCap (wLen : ℕ) : ℕ := cW * (wLen + 1) ^ dW
  let finCap (wLen : ℕ) : ℕ := cF * (wLen + 1) ^ dF
  let refCap (wLen : ℕ) : ℕ := cR * (wLen + 1) ^ dR
  let inv (ctx : ForgeSimCtx F) (fs : ForgeSimState) : Prop :=
    ∀ a ∈ fs.st.alice, a.ephState.length ≤ expCap ctx ∧ a.share1.length ≤ shareCap ctx ∧
      (decSignedDHWireMsg.decode a.msg1).share = a.share1
  let pkCap (ctx : ForgeSimCtx F) : ℕ := ctx.pkSelf.length + ctx.pkOther.length + ctx.skOther.length
  let payCap (ctx : ForgeSimCtx F) (wLen : ℕ) : ℕ :=
    8 * pkCap ctx + 8 * shareCap ctx + 8 * wireCap (finCap wLen + wLen) + 40
  let sigCap (ctx : ForgeSimCtx F) (wLen : ℕ) : ℕ :=
    cS * (2 * pkCap ctx + payCap ctx wLen + 4) ^ dS +
      cB * (2 * ctx.n + payCap ctx wLen + 4) ^ dB
  let growth (ctx : ForgeSimCtx F) (w : List Bool) : ℕ :=
    200 * (expCap ctx + shareCap ctx +
      smulCap ctx (expCap ctx + ofExpCap ctx) (wireCap (finCap w.length + w.length)) +
      payCap ctx w.length + sigCap ctx w.length +
      wireCap (finCap w.length + w.length) + finCap w.length + refCap w.length + w.length + 40)
  have hSmulBound (ctx : ForgeSimCtx F) (e : ℕ) (x : List Bool)
      {eLen xLen : ℕ} (he : (encNat e).length ≤ eLen) (hx : x.length ≤ xLen) :
      (F.smul (ctx.d, e, x)).length ≤ smulCap ctx eLen xLen := by
    have h1 := hSmulLen (ctx.d, e, x) (F.smul (ctx.d, e, x)) (by simp)
    refine h1.trans (Nat.mul_le_mul_left cM (Nat.pow_le_pow_left ?_ dM))
    enc_len
  have hGenBound (ctx : ForgeSimCtx F) :
      (F.encode ctx.d (F.generator ctx.d)).length ≤ genCap ctx :=
    hGenLen ctx.d (F.encode ctx.d (F.generator ctx.d)) (by simp)
  have hDecWire (w : List Bool) :
      (decSignedDHWireMsg.decode w).share.length ≤ wireCap w.length ∧
      (decSignedDHWireMsg.decode w).sig.length ≤ wireCap w.length := by
    have h1 := hWireLen w (decSignedDHWireMsg.decode w) (by simp)
    simp only [encBits_apply, encSignedDHWireMsg_apply, encSignedDHWireMsgFields,
      length_encProd] at h1
    dsimp only [wireCap]
    exact ⟨by omega, by omega⟩
  have hWireMono {a b : ℕ} (h : a ≤ b) : wireCap a ≤ wireCap b :=
    Nat.mul_le_mul_left cW (Nat.pow_le_pow_left (by omega) dW)
  have hDecFin (w : List Bool) :
      (decBR93FinishReq.decode w).message.length ≤ finCap w.length := by
    have h1 := hFinLen w (decBR93FinishReq.decode w) (by simp)
    simp only [encBits_apply, encBR93FinishReq_apply, encBR93FinishReqFields,
      length_encProd] at h1
    dsimp only [finCap]; omega
  have hDecRef (w : List Bool) :
      (encNat (decBR93SessionRef.decode w).sessionIdx).length ≤ refCap w.length := by
    have h1 := hRefLen w (decBR93SessionRef.decode w) (by simp)
    simp only [encBits_apply, encBR93SessionRef_apply, encBR93SessionRefFields,
      length_encProd] at h1
    dsimp only [refCap]; omega
  have hSigTake (ctx : ForgeSimCtx F) (p : List Bool) {wLen : ℕ} (hp : p.length ≤ payCap ctx wLen) :
      sigBound ctx.n p.length ≤ sigCap ctx wLen := by
    have h1 := hSigBndLen (ctx.n, p.length) (sigBound ctx.n p.length) (by simp)
    simp only [encUnary_apply, List.length_replicate, length_encProd] at h1
    exact (h1.trans (Nat.mul_le_mul_left cB (Nat.pow_le_pow_left (by omega) dB))).trans
      (Nat.le_add_left _ _)
  have hSigOwn (ctx : ForgeSimCtx F) (p sig : List Bool) {wLen : ℕ}
      (hp : p.length ≤ payCap ctx wLen)
      (hsig : sig ∈ (ProbComp.eval (S.sign ctx.skOther p)).support) :
      sig.length ≤ sigCap ctx wLen := by
    have h1 := hSignLen (ctx.skOther, p) sig hsig
    simp only [length_encProd, encBits_apply] at h1
    exact (h1.trans
      (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by simp [pkCap]; omega) dS))).trans
      (Nat.le_add_right _ _)
  have hofBitsLen (ctx : ForgeSimCtx F) (bits : List Bool) (hb : bits.length ≤ expCap ctx) :
      (encNat (ofBits bits)).length ≤ ofExpCap ctx := by
    have h1 := hOfLen bits (ofBits bits) (by simp [Decoder.nat])
    simp only [encBits_apply] at h1
    exact h1.trans (Nat.mul_le_mul_left cN (Nat.pow_le_pow_left (by omega) dN))
  have hgrowth_poly : PolyBounded
      (fun pair : ForgeSimCtx F × List Bool => (encProd (encForgeSimCtx F) encBits pair).length)
      (fun ⟨ctx, w⟩ => growth ctx w) := by
    dsimp only [growth, sigCap, payCap, pkCap, wireCap, finCap, refCap, shareCap, smulCap, genCap,
      ofExpCap, expCap]
    growth_poly
  have hrun : IsOraclePPTOn (encForgeSimCtx F) (encProd encBool encForgeSimState)
      (fun ctx => (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (forgeSimHandler F S sigBound forBob ideal ctx))
        (adversary ctx.n [])).run {}) := by
    refine hadv.run_interpret_preprocess_open_of_bounded_growth
      (input := encForgeSimCtx F) (operationEncoding := encFinEnum BR93Op)
      (stateEncoding := encForgeSimState) (prepare := fun ctx => (ctx.n, []))
      (initial := fun _ => {}) (growth := growth) (by fun_prop) hhandler (by fun_prop)
      inv (fun _ _ ha => by simp at ha) hgrowth_poly fun ctx ⟨op, req⟩ fs hinv res hres => ?_
    dsimp only [forgeSimHandler] at hres
    by_cases hfg : fs.forged = true
    · rw [ite_eq_left hfg] at hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
      exact ⟨hinv, Nat.le_add_right _ _⟩
    · rw [ite_eq_right hfg] at hres
      cases op with
      | getParams =>
        simp only [beq_self_eq_true, ↓reduceIte] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        exact ⟨hinv, Nat.le_add_right _ _⟩
      | sendInit =>
        simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at hres
        rw [OracleComp.mem_supportWith_bind_iff] at hres
        rcases hres with ⟨a, ha, hres⟩
        have ha : a ∈ (ProbComp.eval (F.sampleExp ctx.n ctx.d)).support :=
          (ProbOracleComp.support_sample _).subset ha
        rw [OracleComp.mem_supportWith_bind_iff] at hres
        rcases hres with ⟨sigA, hsigA, hret⟩
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hret
        have haLen : (encNat a).length ≤ expCap ctx := hExpLen (ctx.n, ctx.d) a ha
        have hgLen : (F.encode ctx.d (F.generator ctx.d)).length ≤ genCap ctx := hGenBound ctx
        have hxLen :
            (F.smul (ctx.d, a, F.encode ctx.d (F.generator ctx.d))).length ≤ shareCap ctx :=
          hSmulBound ctx a _ haLen hgLen
        have hpLen : (encSignedDHAuthPayload
            (.init (if forBob then ctx.pkOther else ctx.pkSelf)
              (if forBob then ctx.pkSelf else ctx.pkOther)
              (F.smul (ctx.d, a, F.encode ctx.d (F.generator ctx.d))))).length ≤
            payCap ctx req.length := by
          cases forBob <;>
            (simp only [Bool.false_eq_true, ↓reduceIte]
             enc_len [payCap, pkCap, encSignedDHAuthPayload_apply, encSignedDHAuthPayload_toSum])
        have hsLen : sigA.length ≤ sigCap ctx req.length := by
          cases forBob
          · simp only [Bool.false_eq_true, ↓reduceIte, OracleComp.mem_supportWith_map_iff] at hsigA
            rcases hsigA with ⟨raw, _, rfl⟩
            exact (List.length_take_le _ _).trans (hSigTake ctx _ hpLen)
          · simp only [↓reduceIte] at hsigA
            exact hSigOwn ctx _ sigA hpLen ((ProbOracleComp.support_sample _).subset hsigA)
        have hph := length_encPhase_le .running
        refine ⟨fun slot hsl => ?_, ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hsl
          rcases hsl with hsl | rfl
          · exact hinv slot hsl
          · exact ⟨haLen, hxLen, by simp only [decSignedDHWireMsg.decode_enc]⟩
        · enc_len [growth, length_encList_append_singleton, encForgeSimState_apply,
            encBR93State_apply, encBR93Slot_apply, encSignedDHWireMsg_apply,
            encSignedDHWireMsgFields]
      | sendRespond =>
        simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at hres
        by_cases hver : (encSignedDHWireMsg (decSignedDHWireMsg.decode req) == req &&
            S.verify (if forBob then ctx.pkOther else ctx.pkSelf)
              (encSignedDHAuthPayload (.init (if forBob then ctx.pkOther else ctx.pkSelf)
                (if forBob then ctx.pkSelf else ctx.pkOther)
                (decSignedDHWireMsg.decode req).share))
              (decSignedDHWireMsg.decode req).sig) = true
        · rw [ite_eq_left hver] at hres
          by_cases hnof : (!(fs.st.alice.any fun a =>
              a.share1 == (decSignedDHWireMsg.decode req).share)) = true
          · rw [ite_eq_left hnof] at hres
            by_cases hfb : forBob = true
            · rw [ite_eq_left hfb] at hres
              obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
              exact ⟨hinv, Nat.le_add_right _ _⟩
            · rw [ite_eq_right hfb] at hres
              obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
              have ⟨hw1, hw2⟩ := hDecWire req
              have hw1' : (decSignedDHWireMsg.decode req).share.length ≤
                  wireCap (finCap req.length + req.length) :=
                hw1.trans (hWireMono (Nat.le_add_left _ _))
              have hw2' : (decSignedDHWireMsg.decode req).sig.length ≤
                  wireCap (finCap req.length + req.length) :=
                hw2.trans (hWireMono (Nat.le_add_left _ _))
              have hpLen : (encSignedDHAuthPayload
                  (.init (if forBob then ctx.pkOther else ctx.pkSelf)
                    (if forBob then ctx.pkSelf else ctx.pkOther)
                    (decSignedDHWireMsg.decode req).share)).length ≤ payCap ctx req.length := by
                cases forBob <;>
                  (simp only [Bool.false_eq_true, ↓reduceIte]
                   enc_len [payCap, pkCap, encSignedDHAuthPayload_apply,
                     encSignedDHAuthPayload_toSum])
              exact ⟨hinv, by enc_len [growth, encForgeSimState_apply]⟩
          · rw [ite_eq_right hnof] at hres
            rw [OracleComp.mem_supportWith_bind_iff] at hres
            rcases hres with ⟨b, hb, hres⟩
            have hb : b ∈ (ProbComp.eval (F.sampleExp ctx.n ctx.d)).support :=
              (ProbOracleComp.support_sample _).subset hb
            rw [OracleComp.mem_supportWith_bind_iff] at hres
            rcases hres with ⟨sigB, hsigB, hret⟩
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure hret
            have hbLen : (encNat b).length ≤ expCap ctx := hExpLen (ctx.n, ctx.d) b hb
            have hgLen : (F.encode ctx.d (F.generator ctx.d)).length ≤ genCap ctx := hGenBound ctx
            have hyLen : (F.smul (ctx.d, b, F.encode ctx.d (F.generator ctx.d))).length ≤
                shareCap ctx := hSmulBound ctx b _ hbLen hgLen
            have ⟨hw1, _⟩ := hDecWire req
            have hw1' : (decSignedDHWireMsg.decode req).share.length ≤
                wireCap (finCap req.length + req.length) :=
              hw1.trans (hWireMono (Nat.le_add_left _ _))
            have hkLen : (F.smul (ctx.d, b, (decSignedDHWireMsg.decode req).share)).length ≤
                smulCap ctx (expCap ctx + ofExpCap ctx)
                  (wireCap (finCap req.length + req.length)) :=
              hSmulBound ctx b _ (hbLen.trans (Nat.le_add_right _ _)) hw1'
            have hpLen : (encSignedDHAuthPayload
                (.respond (if forBob then ctx.pkOther else ctx.pkSelf)
                  (if forBob then ctx.pkSelf else ctx.pkOther)
                  (decSignedDHWireMsg.decode req).share
                  (F.smul (ctx.d, b, F.encode ctx.d (F.generator ctx.d))))).length ≤
                payCap ctx req.length := by
              cases forBob <;>
                (simp only [Bool.false_eq_true, ↓reduceIte]
                 enc_len [payCap, pkCap, encSignedDHAuthPayload_apply,
                   encSignedDHAuthPayload_toSum])
            have hsLen : sigB.length ≤ sigCap ctx req.length := by
              cases forBob
              · simp only [Bool.false_eq_true, ↓reduceIte] at hsigB
                exact hSigOwn ctx _ sigB hpLen ((ProbOracleComp.support_sample _).subset hsigB)
              · simp only [↓reduceIte, OracleComp.mem_supportWith_map_iff] at hsigB
                rcases hsigB with ⟨raw, _, rfl⟩
                exact (List.length_take_le _ _).trans (hSigTake ctx _ hpLen)
            have hph := length_encPhase_le .finished
            exact ⟨hinv, by
              enc_len [growth, length_encList_append_singleton, encForgeSimState_apply,
                encBR93State_apply, encBR93Slot_apply, encSignedDHWireMsg_apply,
                encSignedDHWireMsgFields]⟩
        · rw [ite_eq_right hver] at hres
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
          exact ⟨hinv, Nat.le_add_right _ _⟩
      | sendFinish =>
        simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at hres
        cases hget : fs.st.alice[(decBR93FinishReq.decode req).sessionIdx]? with
        | none =>
          simp only [hget] at hres
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
          exact ⟨hinv, Nat.le_add_right _ _⟩
        | some slot =>
          simp only [hget] at hres
          have hmem : slot ∈ fs.st.alice := List.mem_of_getElem? hget
          have ⟨heph, hsh1, hw1eq⟩ := hinv slot hmem
          have hfm := hDecFin req
          have ⟨hw2s, hw2sig⟩ := hDecWire (decBR93FinishReq.decode req).message
          have hw2s' :
              (decSignedDHWireMsg.decode (decBR93FinishReq.decode req).message).share.length ≤
              wireCap (finCap req.length + req.length) :=
            hw2s.trans (hWireMono (hfm.trans (Nat.le_add_right _ _)))
          have hw2sig' :
              (decSignedDHWireMsg.decode (decBR93FinishReq.decode req).message).sig.length ≤
              wireCap (finCap req.length + req.length) :=
            hw2sig.trans (hWireMono (hfm.trans (Nat.le_add_right _ _)))
          have hMemSet {l : List BR93Slot} {i : ℕ} {v x : BR93Slot} (hx : x ∈ l.set i v) :
              x ∈ l ∨ x = v := by
            rw [List.mem_iff_getElem] at hx
            rcases hx with ⟨j, hj, rfl⟩
            by_cases hji : j = i
            · right; subst hji; simp
            · left; rw [List.getElem_set_ne (Ne.symm hji)]; exact List.getElem_mem _
          by_cases hrun : slot.phase = .running
          · rw [ite_eq_left hrun] at hres
            by_cases hver : (encSignedDHWireMsg
                (decSignedDHWireMsg.decode (decBR93FinishReq.decode req).message) ==
                (decBR93FinishReq.decode req).message &&
                S.verify (if forBob then ctx.pkSelf else ctx.pkOther)
                  (encSignedDHAuthPayload (.respond (if forBob then ctx.pkOther else ctx.pkSelf)
                    (if forBob then ctx.pkSelf else ctx.pkOther)
                    (decSignedDHWireMsg.decode slot.msg1).share
                    (decSignedDHWireMsg.decode (decBR93FinishReq.decode req).message).share))
                  (decSignedDHWireMsg.decode (decBR93FinishReq.decode req).message).sig) = true
            · rw [ite_eq_left hver] at hres
              by_cases hfgB : (forBob && !(fs.st.bob.any fun b =>
                  b.share1 == (decSignedDHWireMsg.decode slot.msg1).share &&
                  b.share2 ==
                    (decSignedDHWireMsg.decode (decBR93FinishReq.decode req).message).share)) = true
              · rw [ite_eq_left hfgB] at hres
                obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
                have hpLen : (encSignedDHAuthPayload
                    (.respond (if forBob then ctx.pkOther else ctx.pkSelf)
                      (if forBob then ctx.pkSelf else ctx.pkOther)
                      (decSignedDHWireMsg.decode slot.msg1).share
                      (decSignedDHWireMsg.decode
                        (decBR93FinishReq.decode req).message).share)).length ≤
                    payCap ctx req.length := by
                  rw [hw1eq]
                  cases forBob <;>
                    (simp only [Bool.false_eq_true, ↓reduceIte]
                     enc_len [payCap, pkCap, encSignedDHAuthPayload_apply,
                       encSignedDHAuthPayload_toSum])
                exact ⟨hinv, by enc_len [growth, encForgeSimState_apply]⟩
              · rw [ite_eq_right hfgB] at hres
                obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
                have hkLen : (F.smul (ctx.d, ofBits slot.ephState,
                    (decSignedDHWireMsg.decode
                      (decBR93FinishReq.decode req).message).share)).length ≤
                    smulCap ctx (expCap ctx + ofExpCap ctx)
                      (wireCap (finCap req.length + req.length)) :=
                  hSmulBound ctx _ _
                    ((hofBitsLen ctx slot.ephState heph).trans (Nat.le_add_left _ _)) hw2s'
                have hph := length_encPhase_le .finished
                let mMsg := (decBR93FinishReq.decode req).message
                let w2Sh := (decSignedDHWireMsg.decode mMsg).share
                have hsetLen : (encList encBR93Slot (fs.st.alice.set
                    (decBR93FinishReq.decode req).sessionIdx
                    { slot with
                      msg2 := mMsg
                      share2 := w2Sh
                      phase := .finished
                      sessionKey := F.smul (ctx.d, ofBits slot.ephState, w2Sh) })).length ≤
                    (encList encBR93Slot fs.st.alice).length +
                      4 * mMsg.length + 4 * w2Sh.length +
                      4 * (F.smul (ctx.d, ofBits slot.ephState, w2Sh)).length + 16 := by
                  have h := length_encList_set_eq encBR93Slot fs.st.alice
                    (decBR93FinishReq.decode req).sessionIdx slot
                    { slot with
                      msg2 := mMsg
                      share2 := w2Sh
                      phase := .finished
                      sessionKey := F.smul (ctx.d, ofBits slot.ephState, w2Sh) }
                    hget
                  have hbool : (encBool slot.revealed).length = 1 := by
                    cases slot.revealed <;> rfl
                  simp only [encBR93Slot_apply, encBR93SlotFields, length_encProd,
                    encBits_apply, hbool] at h
                  omega
                dsimp only [mMsg, w2Sh] at hsetLen
                refine ⟨fun a ha => ?_, ?_⟩
                · rcases hMemSet ha with ha | rfl
                  · exact hinv a ha
                  · exact ⟨heph, hsh1, hw1eq⟩
                · enc_len [growth, encForgeSimState_apply, encBR93State_apply]
            · rw [ite_eq_right hver] at hres
              obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
              exact ⟨hinv, Nat.le_add_right _ _⟩
          · rw [ite_eq_right hrun] at hres
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
            exact ⟨hinv, Nat.le_add_right _ _⟩
      | reveal =>
        simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at hres
        cases hget : fs.st.getSlot (decBR93SessionRef.decode req).role
            (decBR93SessionRef.decode req).sessionIdx with
        | none =>
          simp only [hget] at hres
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
          exact ⟨hinv, Nat.le_add_right _ _⟩
        | some slot =>
          simp only [hget] at hres
          by_cases hok : (slot.phase == .finished && !fs.st.isTestedOrPartner
              (decBR93SessionRef.decode req).role (decBR93SessionRef.decode req).sessionIdx slot) =
              true
          · rw [ite_eq_left hok] at hres
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
            have hrevLen : (encBR93Slot { slot with revealed := true }).length =
                (encBR93Slot slot).length := by
              simp [encBR93Slot_apply, encBool]
            cases hr : (decBR93SessionRef.decode req).role with
            | left =>
              simp only [BR93State.getSlot, hr, beq_self_eq_true, ↓reduceIte] at hget
              have hsetLen := length_encList_set_eq encBR93Slot fs.st.alice
                (decBR93SessionRef.decode req).sessionIdx slot { slot with revealed := true } hget
              have hEqL : (encList encBR93Slot
                  (fs.st.alice.set (decBR93SessionRef.decode req).sessionIdx
                    { slot with revealed := true })).length =
                  (encList encBR93Slot fs.st.alice).length := by omega
              refine ⟨fun a ha => ?_, ?_⟩
              · simp only [BR93State.setSlot, beq_self_eq_true, ↓reduceIte] at ha
                rw [List.mem_iff_getElem] at ha
                rcases ha with ⟨j, hj, rfl⟩
                by_cases hji : j = (decBR93SessionRef.decode req).sessionIdx
                · subst hji
                  simp only [List.getElem_set_self]
                  exact hinv slot (List.mem_of_getElem? hget)
                · rw [List.getElem_set_ne (Ne.symm hji)]
                  exact hinv _ (List.getElem_mem _)
              · simp only [BR93State.setSlot, beq_self_eq_true, ↓reduceIte]
                enc_len [growth, encForgeSimState_apply, encBR93State_apply]
            | right =>
              simp only [BR93State.getSlot, hr, beq_iff_eq, reduceCtorEq, ↓reduceIte] at hget
              have hsetLen := length_encList_set_eq encBR93Slot fs.st.bob
                (decBR93SessionRef.decode req).sessionIdx slot { slot with revealed := true } hget
              have hEqL : (encList encBR93Slot
                  (fs.st.bob.set (decBR93SessionRef.decode req).sessionIdx
                    { slot with revealed := true })).length =
                  (encList encBR93Slot fs.st.bob).length := by omega
              refine ⟨hinv, ?_⟩
              simp only [BR93State.setSlot, beq_iff_eq, reduceCtorEq, ↓reduceIte]
              enc_len [growth, encForgeSimState_apply, encBR93State_apply]
          · rw [ite_eq_right hok] at hres
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
            exact ⟨hinv, Nat.le_add_right _ _⟩
      | corrupt =>
        simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at hres
        split_ifs at hres <;>
          (obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
           exact ⟨hinv, by enc_len [growth, encForgeSimState_apply, encBR93State_apply]⟩)
      | test =>
        simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at hres
        have hidxLen := hDecRef req
        have hrl1 := length_encRole fs.st.testRole
        have hrl2 := length_encRole (decBR93SessionRef.decode req).role
        by_cases hguard : (fs.st.tested || fs.st.corruptedAlice || fs.st.corruptedBob) = true
        · rw [ite_eq_left hguard] at hres
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
          exact ⟨hinv, Nat.le_add_right _ _⟩
        · rw [ite_eq_right hguard] at hres
          cases hget : fs.st.getSlot (decBR93SessionRef.decode req).role
              (decBR93SessionRef.decode req).sessionIdx with
          | none =>
            simp only [hget] at hres
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
            exact ⟨hinv, Nat.le_add_right _ _⟩
          | some slot =>
            simp only [hget] at hres
            by_cases hfr : (slot.phase == .finished && !slot.revealed &&
                !fs.st.hasPartnerRevealed (decBR93SessionRef.decode req).role slot) = true
            · rw [ite_eq_left hfr] at hres
              by_cases hid : (!ideal) = true
              · rw [ite_eq_left hid] at hres
                obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
                exact ⟨hinv, by enc_len [growth, encForgeSimState_apply, encBR93State_apply]⟩
              · rw [ite_eq_right hid] at hres
                by_cases hau : fs.st.isAuthenticated (decBR93SessionRef.decode req).role slot = true
                · rw [ite_eq_left hau] at hres
                  rw [OracleComp.mem_supportWith_bind_iff] at hres
                  rcases hres with ⟨_, _, hret⟩
                  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hret
                  exact ⟨hinv, by enc_len [growth, encForgeSimState_apply, encBR93State_apply]⟩
                · rw [ite_eq_right hau] at hres
                  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
                  exact ⟨hinv, by enc_len [growth, encForgeSimState_apply, encBR93State_apply]⟩
            · rw [ite_eq_right hfr] at hres
              obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
              exact ⟨hinv, Nat.le_add_right _ _⟩
  have hfull : IsOraclePPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p : ℕ × List Bool =>
        signedDHToEUFCMA F S setupComp sigBound forBob ideal adversary p.1 p.2) := by
    have _ := hsetup
    have _ := S.keyGen_ppt
    have _ := hrun
    realize_ppt [signedDHToEUFCMA]
  exact hfull.isOraclePPT

/-- `signedDHToEUFCMAA` is uniform strict oracle-PPT whenever `setupComp`, `sigBound`, and
`adversary` are. -/
theorem isOraclePPT_signedDHToEUFCMAA (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (ideal : Bool)
    (adversary : BR93Adversary)
    (hsetup : IsPPTOn encUnary F.encDesc setupComp)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hadv : IsOraclePPT encBool adversary) :
    IsOraclePPT (encProd encBits encBits)
      (signedDHToEUFCMAA F S setupComp sigBound ideal adversary) :=
  isOraclePPT_signedDHToEUFCMA F S setupComp sigBound false ideal adversary hsetup hsigBound hadv

/-- `signedDHToEUFCMAB` is uniform strict oracle-PPT whenever `setupComp`, `sigBound`, and
`adversary` are. -/
theorem isOraclePPT_signedDHToEUFCMAB (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (ideal : Bool)
    (adversary : BR93Adversary)
    (hsetup : IsPPTOn encUnary F.encDesc setupComp)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hadv : IsOraclePPT encBool adversary) :
    IsOraclePPT (encProd encBits encBits)
      (signedDHToEUFCMAB F S setupComp sigBound ideal adversary) :=
  isOraclePPT_signedDHToEUFCMA F S setupComp sigBound true ideal adversary hsetup hsigBound hadv

private theorem toOuterMeasure_bool_eq_map_true {α : Type} (μ : PMF α) (p : α → Bool) :
    μ.toOuterMeasure {x | p x = true} = (μ.map p) true := by
  rw [PMF.toOuterMeasure_apply, PMF.map_apply]
  refine tsum_congr fun x => ?_
  cases h : p x <;> simp [Set.indicator, h]

private theorem map_true_le_of_support {α : Type} (μ : PMF α) (p q : α → Bool)
    (h : ∀ x ∈ μ.support, p x = true → q x = true) :
    (μ.map p) true ≤ (μ.map q) true := by
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : μ x = 0
  · simp [hx]
  · cases hp : p x
    · simp
    · simp [h x ((PMF.mem_support_iff μ x).mpr hx) hp]

/-- Per-step flagged kernel for Hop 2 (`forBob = false`: Alice-forgery hop; `forBob = true`:
Bob-forgery hop with Alice forgeries already rejected). When `rejectTarget = false` it answers
like the pre-hop challenger while flagging forgeries; when `rejectTarget = true` it rejects on
forgery and sets the flag. -/
private noncomputable def forgeFlagStep (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (forBob ideal rejectTarget : Bool)
    (q : BR93Op × List Bool) (s : BR93State) : PMF (List Bool × (BR93State × Bool)) :=
  let dK := if ideal then some (sampleExpKeyLaw F n d) else none
  let base := simBR93Challenger F S n d pkA skA pkB skB false (forBob || rejectTarget)
    (forBob && rejectTarget) dK q s
  let isForge : Bool :=
    match q.1 with
    | .sendRespond =>
      let w := decSignedDHWireMsg.decode q.2
      !forBob && encSignedDHWireMsg w == q.2 &&
        S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig &&
        !(s.alice.any fun a => a.share1 == w.share)
    | .sendFinish =>
      let f := decBR93FinishReq.decode q.2
      match s.alice[f.sessionIdx]? with
      | none => false
      | some slot =>
        forBob && slot.phase == .running &&
          (let w1 := decSignedDHWireMsg.decode slot.msg1
           let w2 := decSignedDHWireMsg.decode f.message
           encSignedDHWireMsg w2 == f.message &&
             S.verify pkB (encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share)) w2.sig &&
             !(s.bob.any fun b => b.share1 == w1.share && b.share2 == w2.share))
    | _ => false
  base.map fun p => (p.1, (p.2, isForge))

private theorem forgeFlagStep_map_fst (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (forBob ideal rejectTarget : Bool)
    (q : BR93Op × List Bool) (s : BR93State) :
    (forgeFlagStep F S n d pkA skA pkB skB forBob ideal rejectTarget q s).map
        (Prod.map id Prod.fst) =
      simBR93Challenger F S n d pkA skA pkB skB false (forBob || rejectTarget)
        (forBob && rejectTarget) (if ideal then some (sampleExpKeyLaw F n d) else none) q s := by
  simp only [forgeFlagStep, PMF.map_comp, Function.comp_def, Prod.map, id_eq]
  exact PMF.map_id _

private theorem forgeFlagStep_agree_false (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (forBob ideal : Bool)
    (q : BR93Op × List Bool) (s : BR93State) (a : List Bool) (s' : BR93State) :
    forgeFlagStep F S n d pkA skA pkB skB forBob ideal false q s (a, (s', false)) =
      forgeFlagStep F S n d pkA skA pkB skB forBob ideal true q s (a, (s', false)) := by
  rcases q with ⟨op, req⟩
  have hNo : ∀ (μ₁ μ₂ : PMF (List Bool × BR93State)) (b : Bool),
      (b = false → μ₁ = μ₂) →
      (μ₁.map fun p => (p.1, (p.2, b))) (a, (s', false)) =
        (μ₂.map fun p => (p.1, (p.2, b))) (a, (s', false)) := by
    intro μ₁ μ₂ b h
    cases b with
    | false => rw [h rfl]
    | true =>
      rw [PMF.map_apply, PMF.map_apply]
      simp
  refine hNo _ _ _ fun hbf => ?_
  cases op with
  | getParams | sendInit | reveal | corrupt | test => rfl
  | sendRespond =>
    cases forBob with
    | true => rfl
    | false =>
      simp only [simBR93Challenger, Bool.false_or, Bool.false_and]
      by_cases hver : (encSignedDHWireMsg (decSignedDHWireMsg.decode req) == req &&
          S.verify pkA (encSignedDHAuthPayload
            (.init pkA pkB (decSignedDHWireMsg.decode req).share))
            (decSignedDHWireMsg.decode req).sig) = true
      · rw [ite_eq_left hver, ite_eq_left hver]
        have hnot : (!(s.alice.any fun a =>
            a.share1 == (decSignedDHWireMsg.decode req).share)) = false := by
          dsimp only at hbf
          grind
        simp [hnot]
      · rw [ite_eq_right hver, ite_eq_right hver]
  | sendFinish =>
    cases forBob with
    | false => rfl
    | true =>
      simp only [simBR93Challenger, Bool.true_and]
      cases hget : s.alice[(decBR93FinishReq.decode req).sessionIdx]? with
      | none => rfl
      | some slot =>
        dsimp only
        by_cases hrun : (slot.phase == .running) = true
        · rw [ite_eq_left hrun, ite_eq_left hrun]
          by_cases hver : (encSignedDHWireMsg
              (decSignedDHWireMsg.decode (decBR93FinishReq.decode req).message) ==
              (decBR93FinishReq.decode req).message &&
              S.verify pkB (encSignedDHAuthPayload (.respond pkA pkB
                (decSignedDHWireMsg.decode slot.msg1).share
                (decSignedDHWireMsg.decode (decBR93FinishReq.decode req).message).share))
                (decSignedDHWireMsg.decode (decBR93FinishReq.decode req).message).sig) = true
          · rw [ite_eq_left hver, ite_eq_left hver]
            have hnot : (!(s.bob.any fun b =>
                b.share1 == (decSignedDHWireMsg.decode slot.msg1).share &&
                b.share2 ==
                  (decSignedDHWireMsg.decode (decBR93FinishReq.decode req).message).share)) =
                false := by
              simp only [hget] at hbf
              grind
            simp [hnot]
          · rw [ite_eq_right hver, ite_eq_right hver]
        · rw [ite_eq_right hrun, ite_eq_right hrun]

/-- Unified Hop 2 advantage bound: toggling `rejectForgeA` (`forBob = false`) or `rejectForgeB`
(`forBob = true`, with `rejectForgeA = true`) changes `simBR93Game` by at most the EUF-CMA success
probability of `signedDHToEUFCMA`. -/
private theorem advantage_simBR93Game_forge_le (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool)
    (adversary : BR93Adversary) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length) :
    Game.advantage
      (simBR93Game F S (fun m => ProbComp.eval (setupComp m)) forBob false
        (fun d => if ideal then some (sampleExpKeyLaw F n d) else none) adversary n)
      (simBR93Game F S (fun m => ProbComp.eval (setupComp m)) true forBob
        (fun d => if ideal then some (sampleExpKeyLaw F n d) else none) adversary n) ≤
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (signedDHToEUFCMA F S setupComp sigBound forBob ideal adversary) n)) := by
  have hInner (d : F.Desc) (pkA skA pkB skB : List Bool)
      (hBoundSelf : ∀ msg sig,
        sig ∈ (ProbComp.eval (S.sign (if forBob then skB else skA) msg)).support →
        sig.length ≤ sigBound n msg.length) :
      let dK := if ideal then some (sampleExpKeyLaw F n d) else none
      let pkSelf := if forBob then pkB else pkA
      let skSelf := if forBob then skB else skA
      let pkOther := if forBob then pkA else pkB
      let skOther := if forBob then skA else skB
      let ctx : ForgeSimCtx F := ⟨n, d, pkSelf, pkOther, skOther⟩
      Game.advantage
        ((ProbOracleComp.runWith
          (simBR93Challenger F S n d pkA skA pkB skB false forBob false dK)
          (adversary n []) {}).map fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob))
        ((ProbOracleComp.runWith
          (simBR93Challenger F S n d pkA skA pkB skB false true forBob dK)
          (adversary n []) {}).map fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob)) ≤
        Game.succProbability
          ((ProbOracleComp.runWith (fun q log => ProbComp.eval (S.signingOracle skSelf q log))
            ((OracleComp.interpret
              (OracleComp.sumHandler
                (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
                (forgeSimHandler F S sigBound forBob ideal ctx))
              (adversary n [])).run {}) []).map
            fun out => !out.2.contains out.1.2.forgedMsg &&
              S.verify pkSelf out.1.2.forgedMsg out.1.2.forgedSig) := by
    intro dK pkSelf skSelf pkOther skOther ctx
    let step0 := forgeFlagStep F S n d pkA skA pkB skB forBob ideal false
    let step1 := forgeFlagStep F S n d pkA skA pkB skB forBob ideal true
    let hBefore := OracleComp.withBadFlag step0
    let hAfter := OracleComp.withBadFlag step1
    let hStop : BR93Op × List Bool → StateT (BR93State × Bool) PMF (List Bool) :=
      fun q st => if st.2 then PMF.pure ([], (st.1, true)) else step1 q st.1
    have hiub01 : ProbOracleComp.IdenticalUntilBad hBefore hAfter OracleComp.FlagBad :=
      ProbOracleComp.identicalUntilBad_withBadFlag step0 step1
        (forgeFlagStep_agree_false F S n d pkA skA pkB skB forBob ideal)
    have hStopMono : OracleComp.IsFlagMonotone hStop := by
      intro q s x hx
      simp only [hStop, ↓reduceIte, PMF.mem_support_pure_iff] at hx
      rw [hx]
    have hiub1S : ProbOracleComp.IdenticalUntilBad hAfter hStop OracleComp.FlagBad :=
      ProbOracleComp.IdenticalUntilBad.of_flag (OracleComp.isFlagMonotone_withBadFlag step1)
        hStopMono fun q s a s' => by simp [hAfter, hStop]
    have hDrop0 : (ProbOracleComp.runWith hBefore (adversary n []) ({}, false)).map
        (Prod.map id Prod.fst) =
        ProbOracleComp.runWith
          (simBR93Challenger F S n d pkA skA pkB skB false forBob false dK)
          (adversary n []) {} := by
      simpa only [Bool.or_false, Bool.and_false] using
        ProbOracleComp.runWith_withBadFlag_map_fst step0
          (simBR93Challenger F S n d pkA skA pkB skB false (forBob || false) (forBob && false) dK)
          (forgeFlagStep_map_fst F S n d pkA skA pkB skB forBob ideal false)
          (adversary n []) {} false
    have hDrop1 : (ProbOracleComp.runWith hAfter (adversary n []) ({}, false)).map
        (Prod.map id Prod.fst) =
        ProbOracleComp.runWith
          (simBR93Challenger F S n d pkA skA pkB skB false true forBob dK)
          (adversary n []) {} := by
      simpa only [Bool.or_true, Bool.and_true] using
        ProbOracleComp.runWith_withBadFlag_map_fst step1
          (simBR93Challenger F S n d pkA skA pkB skB false (forBob || true) (forBob && true) dK)
          (forgeFlagStep_map_fst F S n d pkA skA pkB skB forBob ideal true)
          (adversary n []) {} false
    let next : Bool × (BR93State × Bool) → Game :=
      fun p => PMF.pure (p.1 && !(p.2.1.corruptedAlice || p.2.1.corruptedBob))
    have hBind0 : (ProbOracleComp.runWith hBefore (adversary n []) ({}, false)).bind next =
        (ProbOracleComp.runWith
          (simBR93Challenger F S n d pkA skA pkB skB false forBob false dK)
          (adversary n []) {}).map fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) := by
      rw [← hDrop0, PMF.map_comp, PMF.map]
      rfl
    have hBind1 : (ProbOracleComp.runWith hAfter (adversary n []) ({}, false)).bind next =
        (ProbOracleComp.runWith
          (simBR93Challenger F S n d pkA skA pkB skB false true forBob dK)
          (adversary n []) {}).map fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) := by
      rw [← hDrop1, PMF.map_comp, PMF.map]
      rfl
    have hAdvReal : (Game.advantage
        ((ProbOracleComp.runWith
          (simBR93Challenger F S n d pkA skA pkB skB false forBob false dK)
          (adversary n []) {}).map (fun p : Bool × BR93State =>
            p.1 && !(p.2.corruptedAlice || p.2.corruptedBob)))
        ((ProbOracleComp.runWith
          (simBR93Challenger F S n d pkA skA pkB skB false true forBob dK)
          (adversary n []) {}).map (fun p : Bool × BR93State =>
            p.1 && !(p.2.corruptedAlice || p.2.corruptedBob))) : ℝ) ≤
        (((ProbOracleComp.runWith hStop (adversary n []) ({}, false)).map
          (fun p : Bool × BR93State × Bool => p.2.2)).toOuterMeasure {true}).toReal := by
      -- Directly use `IdenticalUntilBad.advantage_le` + `bad_eq`.
      rw [← hBind0, ← hBind1]
      have h1 := hiub01.advantage_le (adversary n []) ({}, false) next
      have h2 := hiub01.bad_eq (adversary n []) ({}, false)
      have h3 := hiub1S.bad_eq (adversary n []) ({}, false)
      rw [h2, h3, toOuterMeasure_bool_eq_map_true] at h1
      simpa [PMF.toOuterMeasure_apply_singleton] using h1
    let signH : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) :=
      fun q log => ProbComp.eval (S.signingOracle skSelf q log)
    let hComb : BR93Op × List Bool → StateT (ForgeSimState × List (List Bool)) PMF (List Bool) :=
      fun q st => (ProbOracleComp.runWith signH
        (forgeSimHandler F S sigBound forBob ideal ctx q st.1) st.2).map
        fun ⟨⟨a, fs'⟩, log'⟩ => (a, fs', log')
    let inv (st : ForgeSimState × List (List Bool)) : Prop :=
      (∀ m ∈ st.2,
        if forBob then
          ∃ b ∈ st.1.st.bob, m = encSignedDHAuthPayload (.respond pkA pkB b.share1 b.share2)
        else
          ∃ a ∈ st.1.st.alice, m = encSignedDHAuthPayload (.init pkA pkB a.share1)) ∧
      (∀ a ∈ st.1.st.alice, (decSignedDHWireMsg.decode a.msg1).share = a.share1) ∧
      (st.1.forged = true →
        (!st.2.contains st.1.forgedMsg) = true ∧
          S.verify pkSelf st.1.forgedMsg st.1.forgedSig = true)
    have hInv0 : inv ({}, []) := ⟨fun _ h => by simp at h, fun _ h => by simp at h, by simp⟩
    have hStep (q : BR93Op × List Bool) (st : ForgeSimState × List (List Bool)) (hst : inv st) :
        (∀ a st', (a, st') ∈ (hComb q st).support → inv st') ∧
        (hComb q st).map (fun x => (x.1, (x.2.1.st, x.2.1.forged))) =
          hStop q (st.1.st, st.1.forged) := by
      rcases st with ⟨fs, log⟩
      rcases q with ⟨op, req⟩
      obtain ⟨hlog, hsh1, hfgOk⟩ := hst
      by_cases hfg : fs.forged = true
      · have hC : hComb (op, req) (fs, log) = PMF.pure ([], (fs, log)) := by
          simp [hComb, forgeSimHandler, hfg, ProbOracleComp.runWith_pure]
        refine ⟨fun a st' hm => ?_, ?_⟩
        · rw [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact ⟨hlog, hsh1, hfgOk⟩
        · simp [hC, hStop, hfg]
      · have hfgf : fs.forged = false := Bool.eq_false_iff.mpr hfg
        have hpkA : (if forBob then ctx.pkOther else ctx.pkSelf) = pkA := by
          cases forBob <;> rfl
        have hpkB : (if forBob then ctx.pkSelf else ctx.pkOther) = pkB := by
          cases forBob <;> rfl
        cases op with
        | getParams =>
          have hC : hComb (.getParams, req) (fs, log) =
              PMF.pure (encBR93Public F ⟨d, pkA, pkB⟩, (fs, log)) := by
            simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte,
              beq_self_eq_true, hpkA, hpkB, ctx, ProbOracleComp.runWith_pure, PMF.pure_map]
          refine ⟨fun a st' hm => ?_, ?_⟩
          · rw [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩; exact ⟨hlog, hsh1, hfgOk⟩
          · simp only [hC, hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1, forgeFlagStep,
              simBR93Challenger, PMF.pure_map]
        | sendInit =>
          have hC : hComb (.sendInit, req) (fs, log) =
              (ProbComp.eval (F.sampleExp n d)).bind fun a =>
                let shareX := F.smul (d, a, F.encode d (F.generator d))
                let payload := encSignedDHAuthPayload (.init pkA pkB shareX)
                (ProbComp.eval (S.sign skA payload)).map fun sigA =>
                  let msg1 := encSignedDHWireMsg ⟨shareX, sigA⟩
                  let slot : BR93Slot := ⟨encNat a, msg1, [], shareX, [], .running, [], false⟩
                  (msg1, ({ fs with st := { fs.st with alice := fs.st.alice ++ [slot] } },
                    if forBob then log else payload :: log)) := by
            cases forBob with
            | false =>
              simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte,
                show (BR93Op.sendInit == .getParams) = false from rfl, beq_self_eq_true,
                ctx, pkSelf, pkOther, skSelf, ProbOracleComp.runWith_bind,
                ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, signH,
                WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
                SignatureScheme.signingOracleOn, ProbComp.eval_bind, ProbComp.eval_pure,
                PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.map, id_eq, PMF.map]
              refine congrArg (PMF.bind _) (funext fun a =>
                PMF.bind_congr_on_support _ _ _ fun sigA hsigA => ?_)
              have hlen := hBoundSelf _ sigA hsigA
              simp only [List.take_of_length_le hlen]
            | true =>
              simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte,
                show (BR93Op.sendInit == .getParams) = false from rfl, beq_self_eq_true,
                ctx, pkSelf, pkOther, skOther, ProbOracleComp.runWith_bind,
                ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
                PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.map]
          refine ⟨fun a' st' hm => ?_, ?_⟩
          · rw [hC, PMF.mem_support_bind_iff] at hm
            rcases hm with ⟨a, _, hm⟩
            rw [PMF.mem_support_map_iff] at hm
            rcases hm with ⟨sigA, _, heq⟩
            cases heq
            refine ⟨fun m hm' => ?_, fun sl hsl => ?_, by simp [hfgf]⟩
            · cases forBob with
              | true =>
                simp only [↓reduceIte] at hm' ⊢
                exact hlog m hm'
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hm' ⊢
                rcases hm' with rfl | hm'
                · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
                · rcases hlog m hm' with ⟨sl, hsl, rfl⟩
                  exact ⟨sl, List.mem_append_left _ hsl, rfl⟩
            · simp only [List.mem_append, List.mem_singleton] at hsl
              rcases hsl with hsl | rfl
              · exact hsh1 sl hsl
              · dsimp only; exact congrArg SignedDHWireMsg.share (decSignedDHWireMsg.decode_enc _)
          · rw [hC]
            simp only [hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1, forgeFlagStep,
              simBR93Challenger, signedDH, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.bind_bind, PMF.pure_bind, Function.comp_def,
              decSignedDHWireMsg.decode_enc, PMF.map]
        | sendRespond =>
          let w := decSignedDHWireMsg.decode req
          have hOp1 : (BR93Op.sendRespond == .getParams) = false := rfl
          have hOp2 : (BR93Op.sendRespond == .sendInit) = false := rfl
          by_cases hver : (encSignedDHWireMsg w == req &&
              S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig) = true
          · by_cases hnof : (!(fs.st.alice.any fun a => a.share1 == w.share)) = true
            · cases forBob with
              | true =>
                have hC : hComb (.sendRespond, req) (fs, log) =
                    PMF.pure (encBR93RespondReply ⟨[], false⟩, (fs, log)) := by
                  simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte, hOp1,
                    hOp2, beq_self_eq_true, ctx, pkSelf, pkOther, w, hver, hnof,
                    ProbOracleComp.runWith_pure, PMF.pure_map]
                refine ⟨fun a' st' hm => ?_, ?_⟩
                · rw [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                  rcases hm with ⟨_, rfl⟩; exact ⟨hlog, hsh1, hfgOk⟩
                · simp only [hC, hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1, forgeFlagStep,
                    simBR93Challenger, w, hver, hnof, Bool.not_true, Bool.false_and, Bool.or_true,
                    Bool.true_and, PMF.pure_map]
              | false =>
                have hC : hComb (.sendRespond, req) (fs, log) =
                    PMF.pure (encBR93RespondReply ⟨[], false⟩,
                      ({ fs with
                          forged := true
                          forgedMsg := encSignedDHAuthPayload (.init pkA pkB w.share)
                          forgedSig := w.sig }, log)) := by
                  simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte, hOp1,
                    hOp2, beq_self_eq_true, ctx, pkSelf, pkOther, w, hver, hnof,
                    ProbOracleComp.runWith_pure, PMF.pure_map]
                refine ⟨fun a' st' hm => ?_, ?_⟩
                · rw [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                  rcases hm with ⟨_, rfl⟩
                  refine ⟨hlog, hsh1, fun _ => ?_⟩
                  have hnotMem : encSignedDHAuthPayload (.init pkA pkB w.share) ∉ log := by
                    intro hmem
                    have hlogF := hlog _ hmem
                    simp only [Bool.false_eq_true, ↓reduceIte] at hlogF
                    rcases hlogF with ⟨a, ha, heq⟩
                    have hinj := encSignedDHAuthPayload.injective heq
                    injection hinj with _ _ hshare
                    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hnof
                    exact hnof a ha hshare.symm
                  simp only [Bool.and_eq_true] at hver
                  exact ⟨by
                    rw [Bool.not_eq_true', Bool.eq_false_iff]
                    intro hc
                    exact hnotMem (List.contains_iff_mem.mp hc), hver.2⟩
                · simp only [Bool.and_eq_true] at hver
                  simp only [hC, hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1, forgeFlagStep,
                    simBR93Challenger, w, hver.1, hver.2, hnof, Bool.not_false, Bool.true_and,
                    Bool.false_or, PMF.pure_map]
            · have hC : hComb (.sendRespond, req) (fs, log) =
                  (ProbComp.eval (F.sampleExp n d)).bind fun b =>
                    let shareY := F.smul (d, b, F.encode d (F.generator d))
                    let payload := encSignedDHAuthPayload (.respond pkA pkB w.share shareY)
                    (ProbComp.eval (S.sign skB payload)).map fun sigB =>
                      let msg2 := encSignedDHWireMsg ⟨shareY, sigB⟩
                      let key := F.smul (d, b, w.share)
                      let slot : BR93Slot := ⟨[], req, msg2, w.share, shareY, .finished, key, false⟩
                      (encBR93RespondReply ⟨msg2, true⟩,
                        ({ fs with st := { fs.st with bob := fs.st.bob ++ [slot] } },
                          if forBob then payload :: log else log)) := by
                cases forBob with
                | false =>
                  simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte, hOp1,
                    hOp2, beq_self_eq_true, ctx, pkSelf, pkOther, skOther, w, hver,
                    ite_eq_right hnof, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
                    ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
                    PMF.map]
                | true =>
                  simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte, hOp1,
                    hOp2, beq_self_eq_true, ctx, pkSelf, pkOther, skSelf, w, hver,
                    ite_eq_right hnof, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
                    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
                    ProbOracleComp.runWith_pure, signH, WordSignatureScheme.signingOracle,
                    SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn,
                    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
                    Function.comp_def, Prod.map, id_eq, PMF.map]
                  refine congrArg (PMF.bind _) (funext fun b =>
                    PMF.bind_congr_on_support _ _ _ fun sigB hsigB => ?_)
                  have hlen := hBoundSelf _ sigB hsigB
                  simp only [List.take_of_length_le hlen]
              refine ⟨fun a' st' hm => ?_, ?_⟩
              · rw [hC, PMF.mem_support_bind_iff] at hm
                rcases hm with ⟨b, _, hm⟩
                rw [PMF.mem_support_map_iff] at hm
                rcases hm with ⟨sigB, _, heq⟩
                cases heq
                refine ⟨fun m hm' => ?_, hsh1, by simp [hfgf]⟩
                cases forBob with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hm' ⊢
                  exact hlog m hm'
                | true =>
                  simp only [↓reduceIte, List.mem_cons] at hm' ⊢
                  rcases hm' with rfl | hm'
                  · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
                  · rcases hlog m hm' with ⟨sl, hsl, rfl⟩
                    exact ⟨sl, List.mem_append_left _ hsl, rfl⟩
              · rw [hC]
                have hnofF : (!(fs.st.alice.any fun a => a.share1 == w.share)) = false :=
                  Bool.eq_false_iff.mpr hnof
                simp only [hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1, forgeFlagStep,
                  simBR93Challenger, w, hver, hnofF, Bool.and_false, Bool.or_true, Bool.true_and,
                  PMF.map_bind, PMF.map_comp, Function.comp_def]
          · have hC : hComb (.sendRespond, req) (fs, log) =
                PMF.pure (encBR93RespondReply ⟨[], false⟩, (fs, log)) := by
              simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte, hOp1, hOp2,
                beq_self_eq_true, hpkA, hpkB, w, ite_eq_right hver, ProbOracleComp.runWith_pure,
                PMF.pure_map]
            refine ⟨fun a' st' hm => ?_, ?_⟩
            · rw [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩; exact ⟨hlog, hsh1, hfgOk⟩
            · have hverF : (encSignedDHWireMsg w == req &&
                  S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig) = false :=
                Bool.eq_false_iff.mpr hver
              have hbf : (!forBob && encSignedDHWireMsg w == req &&
                  S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig &&
                  !(fs.st.alice.any fun a => a.share1 == w.share)) = false := by
                grind
              simp only [hC, hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1, forgeFlagStep,
                simBR93Challenger, w, ite_eq_right hver, hbf, PMF.pure_map]
        | sendFinish =>
          let f := decBR93FinishReq.decode req
          have hOp1 : (BR93Op.sendFinish == .getParams) = false := rfl
          have hOp2 : (BR93Op.sendFinish == .sendInit) = false := rfl
          have hOp3 : (BR93Op.sendFinish == .sendRespond) = false := rfl
          cases hget : fs.st.alice[f.sessionIdx]? with
          | none =>
            have hC : hComb (.sendFinish, req) (fs, log) = PMF.pure (encBool false, (fs, log)) := by
              simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte, hOp1, hOp2,
                hOp3, beq_self_eq_true, f, hget, ProbOracleComp.runWith_pure, PMF.pure_map]
            refine ⟨fun a' st' hm => ?_, ?_⟩
            · rw [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩; exact ⟨hlog, hsh1, hfgOk⟩
            · simp only [hC, hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1, forgeFlagStep,
                simBR93Challenger, f, hget, PMF.pure_map]
          | some slot =>
            by_cases hrun : (slot.phase == .running) = true
            · let w1 := decSignedDHWireMsg.decode slot.msg1
              let w2 := decSignedDHWireMsg.decode f.message
              by_cases hver : (encSignedDHWireMsg w2 == f.message &&
                  S.verify pkB (encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share))
                    w2.sig) = true
              · by_cases hfgB : (forBob && !(fs.st.bob.any fun b =>
                    b.share1 == w1.share && b.share2 == w2.share)) = true
                · have hC : hComb (.sendFinish, req) (fs, log) =
                      PMF.pure (encBool false,
                        ({ fs with
                            forged := true
                            forgedMsg :=
                              encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share)
                            forgedSig := w2.sig }, log)) := by
                    simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte, hOp1,
                      hOp2, hOp3, beq_self_eq_true, hpkA, hpkB, f, hget, hrun, w1, w2, hver, hfgB,
                      ProbOracleComp.runWith_pure, PMF.pure_map]
                  refine ⟨fun a' st' hm => ?_, ?_⟩
                  · rw [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                    rcases hm with ⟨_, rfl⟩
                    refine ⟨hlog, hsh1, fun _ => ?_⟩
                    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
                      Bool.and_eq_true, beq_iff_eq] at hfgB hver
                    obtain ⟨rfl, hnob⟩ := hfgB
                    have hnotMem :
                        encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share) ∉ log := by
                      intro hmem
                      have hlogT := hlog _ hmem
                      simp only [↓reduceIte] at hlogT
                      rcases hlogT with ⟨b, hb, heq⟩
                      have hinj := encSignedDHAuthPayload.injective heq
                      injection hinj with _ _ hsh1' hsh2'
                      exact hnob b hb ⟨hsh1'.symm, hsh2'.symm⟩
                    exact ⟨by
                      rw [Bool.not_eq_true', Bool.eq_false_iff]
                      intro hc
                      exact hnotMem (List.contains_iff_mem.mp hc), hver.2⟩
                  · simp only [hC, hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1,
                      forgeFlagStep, simBR93Challenger, f, hget, hrun, w1, w2, hver,
                      Bool.and_true, Bool.true_and, hfgB, PMF.pure_map]
                · have hC : hComb (.sendFinish, req) (fs, log) =
                      PMF.pure (encBool true,
                        ({ fs with
                            st := { fs.st with
                              alice := fs.st.alice.set f.sessionIdx
                                { slot with
                                  msg2 := f.message
                                  share2 := w2.share
                                  phase := .finished
                                  sessionKey := F.smul (d, ofBits slot.ephState, w2.share) } } },
                          log)) := by
                    simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte, hOp1,
                      hOp2, hOp3, beq_self_eq_true, hpkA, hpkB, ctx, f, hget, hrun, w1, w2, hver,
                      ite_eq_right hfgB, ProbOracleComp.runWith_pure, PMF.pure_map]
                  refine ⟨fun a' st' hm => ?_, ?_⟩
                  · rw [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                    rcases hm with ⟨_, rfl⟩
                    refine ⟨fun m hm' => ?_, fun sl hsl => ?_, by simp [hfgf]⟩
                    · cases forBob with
                      | true =>
                        simp only [↓reduceIte] at hlog ⊢
                        exact hlog m hm'
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hlog ⊢
                        rcases hlog m hm' with ⟨a, ha, rfl⟩
                        rw [List.mem_iff_getElem] at ha
                        rcases ha with ⟨j, hj, rfl⟩
                        by_cases hji : j = f.sessionIdx
                        · subst hji
                          have hEqSlot : fs.st.alice[f.sessionIdx] = slot := by
                            have := List.getElem?_eq_getElem hj
                            rw [hget] at this; exact Option.some.inj this.symm
                          refine ⟨{ slot with
                              msg2 := f.message, share2 := w2.share, phase := .finished,
                              sessionKey := F.smul (d, ofBits slot.ephState, w2.share) },
                            ?_, by rw [hEqSlot]⟩
                          rw [List.mem_iff_getElem]
                          exact ⟨f.sessionIdx, by simp [hj], by simp⟩
                        · refine ⟨fs.st.alice[j], ?_, rfl⟩
                          rw [List.mem_iff_getElem]
                          exact ⟨j, by simp [hj], by rw [List.getElem_set_ne (Ne.symm hji)]⟩
                    · rw [List.mem_iff_getElem] at hsl
                      rcases hsl with ⟨j, hj, rfl⟩
                      by_cases hji : j = f.sessionIdx
                      · subst hji; simp only [List.getElem_set_self]
                        exact hsh1 slot (List.mem_of_getElem? hget)
                      · rw [List.getElem_set_ne (Ne.symm hji)]
                        exact hsh1 _ (List.getElem_mem _)
                  · have hfgBF : (forBob && !(fs.st.bob.any fun b =>
                        b.share1 == w1.share && b.share2 == w2.share)) = false :=
                      Bool.eq_false_iff.mpr hfgB
                    simp only [hC, hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1,
                      forgeFlagStep, simBR93Challenger, f, hget, hrun, w1, w2, hver,
                      Bool.and_true, Bool.true_and, hfgBF, PMF.pure_map]
              · have hC : hComb (.sendFinish, req) (fs, log) =
                    PMF.pure (encBool false, (fs, log)) := by
                  simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte, hOp1,
                    hOp2, hOp3, beq_self_eq_true, hpkA, hpkB, f, hget, hrun, w1, w2,
                    ite_eq_right hver, ProbOracleComp.runWith_pure, PMF.pure_map]
                refine ⟨fun a' st' hm => ?_, ?_⟩
                · rw [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                  rcases hm with ⟨_, rfl⟩; exact ⟨hlog, hsh1, hfgOk⟩
                · have hbf : (forBob && true &&
                      (encSignedDHWireMsg w2 == f.message &&
                        S.verify pkB (encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share))
                          w2.sig &&
                        !(fs.st.bob.any fun b =>
                          b.share1 == w1.share && b.share2 == w2.share))) = false := by
                    grind
                  simp only [hC, hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1, forgeFlagStep,
                    simBR93Challenger, f, hget, hrun, w1, w2, ite_eq_right hver, hbf, PMF.pure_map]
            · have hC : hComb (.sendFinish, req) (fs, log) =
                  PMF.pure (encBool false, (fs, log)) := by
                simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte, hOp1, hOp2,
                  hOp3, beq_self_eq_true, f, hget, ite_eq_right hrun, ProbOracleComp.runWith_pure,
                  PMF.pure_map]
              refine ⟨fun a' st' hm => ?_, ?_⟩
              · rw [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                rcases hm with ⟨_, rfl⟩; exact ⟨hlog, hsh1, hfgOk⟩
              · have hrunF : (slot.phase == .running) = false := Bool.eq_false_iff.mpr hrun
                simp only [hC, hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1, forgeFlagStep,
                  simBR93Challenger, f, hget, hrunF, Bool.and_false, Bool.false_and, PMF.pure_map]
        | reveal =>
          let r := decBR93SessionRef.decode req
          have hOp1 : (BR93Op.reveal == .getParams) = false := rfl
          have hOp2 : (BR93Op.reveal == .sendInit) = false := rfl
          have hOp3 : (BR93Op.reveal == .sendRespond) = false := rfl
          have hOp4 : (BR93Op.reveal == .sendFinish) = false := rfl
          cases hget : fs.st.getSlot r.role r.sessionIdx with
          | none =>
            have hC : hComb (.reveal, req) (fs, log) = PMF.pure ([], (fs, log)) := by
              simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte, hOp1, hOp2,
                hOp3, hOp4, beq_self_eq_true, r, hget, ProbOracleComp.runWith_pure, PMF.pure_map]
            refine ⟨fun a' st' hm => ?_, ?_⟩
            · rw [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩; exact ⟨hlog, hsh1, hfgOk⟩
            · simp only [hC, hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1, forgeFlagStep,
                simBR93Challenger, r, hget, PMF.pure_map]
          | some slot =>
            by_cases hok : (slot.phase == .finished &&
                !fs.st.isTestedOrPartner r.role r.sessionIdx slot) = true
            · have hC : hComb (.reveal, req) (fs, log) = PMF.pure (slot.sessionKey,
                  ({ fs with
                      st := fs.st.setSlot r.role r.sessionIdx { slot with revealed := true } },
                    log)) := by
                simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte, hOp1, hOp2,
                  hOp3, hOp4, beq_self_eq_true, r, hget, hok, ProbOracleComp.runWith_pure,
                  PMF.pure_map]
              refine ⟨fun a' st' hm => ?_, ?_⟩
              · rw [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                rcases hm with ⟨_, rfl⟩
                have hMemPres (l : List BR93Slot) (i : ℕ) (hgi : l[i]? = some slot)
                    {P : BR93Slot → Prop} (hP : ∀ x, P { x with revealed := true } ↔ P x) :
                    (∀ x ∈ l, P x) → ∀ x ∈ l.set i { slot with revealed := true }, P x := by
                  intro hAll x hx
                  rw [List.mem_iff_getElem] at hx
                  rcases hx with ⟨j, hj, rfl⟩
                  by_cases hji : j = i
                  · subst hji; simp only [List.getElem_set_self]
                    exact (hP slot).mpr (hAll slot (List.mem_of_getElem? hgi))
                  · rw [List.getElem_set_ne (Ne.symm hji)]; exact hAll _ (List.getElem_mem _)
                have hExPres (l : List BR93Slot) (i : ℕ) (hgi : l[i]? = some slot)
                    {P : BR93Slot → Prop} (hP : ∀ x, P { x with revealed := true } ↔ P x) :
                    (∃ x ∈ l, P x) → ∃ x ∈ l.set i { slot with revealed := true }, P x := by
                  rintro ⟨x, hx, hPx⟩
                  rw [List.mem_iff_getElem] at hx
                  rcases hx with ⟨j, hj, rfl⟩
                  by_cases hji : j = i
                  · subst hji
                    have hEqS : l[j] = slot := by
                      have := List.getElem?_eq_getElem hj
                      rw [hgi] at this; exact Option.some.inj this.symm
                    refine ⟨{ slot with revealed := true }, ?_, (hP slot).mpr (hEqS ▸ hPx)⟩
                    rw [List.mem_iff_getElem]; exact ⟨j, by simp [hj], by simp⟩
                  · refine ⟨l[j], ?_, hPx⟩
                    rw [List.mem_iff_getElem]
                    exact ⟨j, by simp [hj], by rw [List.getElem_set_ne (Ne.symm hji)]⟩
                cases hr : r.role with
                | left =>
                  simp only [BR93State.getSlot, hr, beq_self_eq_true, ↓reduceIte] at hget
                  refine ⟨fun m hm' => ?_, ?_, by simp [hfgf]⟩
                  · cases forBob with
                    | true =>
                      simp only [BR93State.setSlot, beq_self_eq_true, ↓reduceIte] at hm' ⊢
                      have hlogT := hlog m hm'
                      simp only [↓reduceIte] at hlogT
                      exact hlogT
                    | false =>
                      simp only [BR93State.setSlot, beq_self_eq_true, ↓reduceIte,
                        Bool.false_eq_true]
                      have hlogF := hlog m hm'
                      simp only [Bool.false_eq_true, ↓reduceIte] at hlogF
                      exact hExPres fs.st.alice r.sessionIdx hget (fun _ => Iff.rfl) hlogF
                  · simp only [BR93State.setSlot, beq_self_eq_true, ↓reduceIte]
                    exact hMemPres fs.st.alice r.sessionIdx hget (fun _ => Iff.rfl) hsh1
                | right =>
                  simp only [BR93State.getSlot, hr, beq_iff_eq, reduceCtorEq, ↓reduceIte] at hget
                  refine ⟨fun m hm' => ?_, ?_, by simp [hfgf]⟩
                  · cases forBob with
                    | false =>
                      simp only [BR93State.setSlot, beq_iff_eq, reduceCtorEq, ↓reduceIte,
                        Bool.false_eq_true]
                      have hlogF := hlog m hm'
                      simp only [Bool.false_eq_true, ↓reduceIte] at hlogF
                      exact hlogF
                    | true =>
                      simp only [BR93State.setSlot, beq_iff_eq, reduceCtorEq, ↓reduceIte]
                      have hlogT := hlog m hm'
                      simp only [↓reduceIte] at hlogT
                      exact hExPres fs.st.bob r.sessionIdx hget (fun _ => Iff.rfl) hlogT
                  · simp only [BR93State.setSlot, beq_iff_eq, reduceCtorEq, ↓reduceIte]
                    exact hsh1
              · simp only [hC, hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1, forgeFlagStep,
                  simBR93Challenger, r, hget, hok, PMF.pure_map]
            · have hC : hComb (.reveal, req) (fs, log) = PMF.pure ([], (fs, log)) := by
                simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte, hOp1, hOp2,
                  hOp3, hOp4, beq_self_eq_true, r, hget, ite_eq_right hok,
                  ProbOracleComp.runWith_pure, PMF.pure_map]
              refine ⟨fun a' st' hm => ?_, ?_⟩
              · rw [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                rcases hm with ⟨_, rfl⟩; exact ⟨hlog, hsh1, hfgOk⟩
              · simp only [hC, hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1, forgeFlagStep,
                  simBR93Challenger, r, hget, ite_eq_right hok, PMF.pure_map]
        | corrupt =>
          have hOp1 : (BR93Op.corrupt == .getParams) = false := rfl
          have hOp2 : (BR93Op.corrupt == .sendInit) = false := rfl
          have hOp3 : (BR93Op.corrupt == .sendRespond) = false := rfl
          have hOp4 : (BR93Op.corrupt == .sendFinish) = false := rfl
          have hOp5 : (BR93Op.corrupt == .reveal) = false := rfl
          by_cases ht : fs.st.tested = true
          · have hC : hComb (.corrupt, req) (fs, log) = PMF.pure ([], (fs, log)) := by
              simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte, hOp1, hOp2,
                hOp3, hOp4, hOp5, beq_self_eq_true, ht, ProbOracleComp.runWith_pure, PMF.pure_map]
            refine ⟨fun a' st' hm => ?_, ?_⟩
            · rw [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩; exact ⟨hlog, hsh1, hfgOk⟩
            · simp only [hC, hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1, forgeFlagStep,
                simBR93Challenger, ht, PMF.pure_map]
          · cases hrole : decRole.decode req with
            | left =>
              have hC : hComb (.corrupt, req) (fs, log) =
                  PMF.pure ([],
                    ({ fs with st := { fs.st with corruptedAlice := true } }, log)) := by
                simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte, hOp1, hOp2,
                  hOp3, hOp4, hOp5, beq_self_eq_true, ite_eq_right ht, hrole,
                  ProbOracleComp.runWith_pure, PMF.pure_map]
              refine ⟨fun a' st' hm => ?_, ?_⟩
              · rw [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                rcases hm with ⟨_, rfl⟩; exact ⟨hlog, hsh1, by simp [hfgf]⟩
              · simp only [hC, hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1, forgeFlagStep,
                  simBR93Challenger, ite_eq_right ht, hrole, PMF.pure_map]
            | right =>
              have hC : hComb (.corrupt, req) (fs, log) =
                  PMF.pure ([], ({ fs with st := { fs.st with corruptedBob := true } }, log)) := by
                simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte, hOp1, hOp2,
                  hOp3, hOp4, hOp5, beq_self_eq_true, ite_eq_right ht, hrole,
                  show (Role.right == Role.left) = false from rfl,
                  ProbOracleComp.runWith_pure, PMF.pure_map]
              refine ⟨fun a' st' hm => ?_, ?_⟩
              · rw [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                rcases hm with ⟨_, rfl⟩; exact ⟨hlog, hsh1, by simp [hfgf]⟩
              · simp only [hC, hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1, forgeFlagStep,
                  simBR93Challenger, ite_eq_right ht, hrole, PMF.pure_map]
        | test =>
          let r := decBR93SessionRef.decode req
          have hOp1 : (BR93Op.test == .getParams) = false := rfl
          have hOp2 : (BR93Op.test == .sendInit) = false := rfl
          have hOp3 : (BR93Op.test == .sendRespond) = false := rfl
          have hOp4 : (BR93Op.test == .sendFinish) = false := rfl
          have hOp5 : (BR93Op.test == .reveal) = false := rfl
          have hOp6 : (BR93Op.test == .corrupt) = false := rfl
          by_cases hguard : (fs.st.tested || fs.st.corruptedAlice || fs.st.corruptedBob) = true
          · have hC : hComb (.test, req) (fs, log) = PMF.pure ([], (fs, log)) := by
              simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte, hOp1, hOp2,
                hOp3, hOp4, hOp5, hOp6, hguard, ProbOracleComp.runWith_pure, PMF.pure_map]
            refine ⟨fun a' st' hm => ?_, ?_⟩
            · rw [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩; exact ⟨hlog, hsh1, hfgOk⟩
            · simp only [hC, hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1, forgeFlagStep,
                simBR93Challenger, hguard, PMF.pure_map]
          · cases hget : fs.st.getSlot r.role r.sessionIdx with
            | none =>
              have hC : hComb (.test, req) (fs, log) = PMF.pure ([], (fs, log)) := by
                simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte, hOp1, hOp2,
                  hOp3, hOp4, hOp5, hOp6, ite_eq_right hguard, r, hget,
                  ProbOracleComp.runWith_pure, PMF.pure_map]
              refine ⟨fun a' st' hm => ?_, ?_⟩
              · rw [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                rcases hm with ⟨_, rfl⟩; exact ⟨hlog, hsh1, hfgOk⟩
              · simp only [hC, hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1, forgeFlagStep,
                  simBR93Challenger, ite_eq_right hguard, r, hget, PMF.pure_map]
            | some slot =>
              by_cases hfr : (slot.phase == .finished && !slot.revealed &&
                  !fs.st.hasPartnerRevealed r.role slot) = true
              · let st' : BR93State :=
                  { fs.st with tested := true, testRole := r.role, testIdx := r.sessionIdx }
                cases ideal with
                | false =>
                  have hC : hComb (.test, req) (fs, log) =
                      PMF.pure (encSilentOption encBits (some slot.sessionKey),
                        ({ fs with st := st' }, log)) := by
                    simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte, hOp1,
                      hOp2, hOp3, hOp4, hOp5, hOp6, ite_eq_right hguard, r, hget, hfr, st',
                      Bool.not_false, ProbOracleComp.runWith_pure, PMF.pure_map]
                  refine ⟨fun a' st'' hm => ?_, ?_⟩
                  · rw [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                    rcases hm with ⟨_, rfl⟩; exact ⟨hlog, hsh1, by simp [hfgf]⟩
                  · simp only [hC, hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1,
                      forgeFlagStep, simBR93Challenger, ite_eq_right hguard, r, hget, hfr, st',
                      PMF.pure_map]
                | true =>
                  by_cases hau : fs.st.isAuthenticated r.role slot = true
                  · have hC : hComb (.test, req) (fs, log) =
                        (ProbComp.eval (F.sampleExp n d)).map fun c =>
                          (encSilentOption encBits
                              (some (F.smul (d, c, F.encode d (F.generator d)))),
                            ({ fs with st := st' }, log)) := by
                      simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte, hOp1,
                        hOp2, hOp3, hOp4, hOp5, hOp6, ite_eq_right hguard, r, hget, hfr, hau, st',
                        ctx, Bool.not_true, ProbOracleComp.runWith_bind,
                        ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
                        PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.map]
                    refine ⟨fun a' st'' hm => ?_, ?_⟩
                    · rw [hC, PMF.mem_support_map_iff] at hm
                      rcases hm with ⟨_, _, heq⟩; cases heq
                      exact ⟨hlog, hsh1, by simp [hfgf]⟩
                    · simp only [hC, hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1,
                        forgeFlagStep, simBR93Challenger, sampleExpKeyLaw, ite_eq_right hguard, r,
                        hget, hfr, hau, st', PMF.map_comp, Function.comp_def]
                  · have hC : hComb (.test, req) (fs, log) =
                        PMF.pure (encSilentOption encBits none, ({ fs with st := st' }, log)) := by
                      simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte, hOp1,
                        hOp2, hOp3, hOp4, hOp5, hOp6, ite_eq_right hguard, r, hget, hfr,
                        ite_eq_right hau, st', Bool.not_true, ProbOracleComp.runWith_pure,
                        PMF.pure_map]
                    refine ⟨fun a' st'' hm => ?_, ?_⟩
                    · rw [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                      rcases hm with ⟨_, rfl⟩; exact ⟨hlog, hsh1, by simp [hfgf]⟩
                    · simp only [hC, hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1,
                        forgeFlagStep, simBR93Challenger, ite_eq_right hguard, r, hget, hfr,
                        ite_eq_right hau, st', PMF.pure_map]
              · have hC : hComb (.test, req) (fs, log) = PMF.pure ([], (fs, log)) := by
                  simp only [hComb, forgeSimHandler, hfgf, Bool.false_eq_true, ↓reduceIte, hOp1,
                    hOp2, hOp3, hOp4, hOp5, hOp6, ite_eq_right hguard, r, hget, ite_eq_right hfr,
                    ProbOracleComp.runWith_pure, PMF.pure_map]
                refine ⟨fun a' st' hm => ?_, ?_⟩
                · rw [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                  rcases hm with ⟨_, rfl⟩; exact ⟨hlog, hsh1, hfgOk⟩
                · simp only [hC, hStop, hfgf, Bool.false_eq_true, ↓reduceIte, step1, forgeFlagStep,
                    simBR93Challenger, ite_eq_right hguard, r, hget, ite_eq_right hfr, PMF.pure_map]
    have hSim : (ProbOracleComp.runWith hComb (adversary n []) ({}, [])).map
        (fun x => (x.1, (x.2.1.st, x.2.1.forged))) =
        ProbOracleComp.runWith hStop (adversary n []) ({}, false) :=
      ProbOracleComp.runWith_map_state_of_invariant hComb hStop
        (fun st => (st.1.st, st.1.forged)) inv
        (fun q st hst a st' hm => (hStep q st hst).1 a st' hm)
        (fun q st hst => (hStep q st hst).2) (adversary n []) ({}, []) hInv0
    have hRunInterp := ProbOracleComp.runWith_run_interpret
      (forgeSimHandler F S sigBound forBob ideal ctx) signH (adversary n []) {} []
    have hProb : ((ProbOracleComp.runWith hStop (adversary n []) ({}, false)).map
        fun p => p.2.2) true ≤
        ((ProbOracleComp.runWith signH
          ((OracleComp.interpret
            (OracleComp.sumHandler
              (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
              (forgeSimHandler F S sigBound forBob ideal ctx))
            (adversary n [])).run {}) []).map
          fun out => !out.2.contains out.1.2.forgedMsg &&
            S.verify pkSelf out.1.2.forgedMsg out.1.2.forgedSig) true := by
      rw [← hSim, hRunInterp, PMF.map_comp, PMF.map_comp]
      refine map_true_le_of_support _ _ _ fun x hx hfg => ?_
      have hInvEnd := ProbOracleComp.runWith_invariant hComb inv
        (fun q st hst a st' hm => (hStep q st hst).1 a st' hm)
        (adversary n []) ({}, []) hInv0 x.1 x.2 hx
      obtain ⟨hnot, hver⟩ := hInvEnd.2.2 hfg
      simp only [Function.comp_def, hnot, hver, Bool.and_self]
    rw [← NNReal.coe_le_coe]
    refine hAdvReal.trans ?_
    rw [PMF.toOuterMeasure_apply_singleton, Game.coe_succProbability]
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hProb
  have hEuf : ProbComp.eval
      (S.eufCmaGame (signedDHToEUFCMA F S setupComp sigBound forBob ideal adversary) n) =
      (ProbComp.eval (setupComp n)).bind fun d =>
        (ProbComp.eval (S.keyGen n)).bind fun keysA =>
          (ProbComp.eval (S.keyGen n)).bind fun keysB =>
            let pkSelf := if forBob then keysB.1 else keysA.1
            let skSelf := if forBob then keysB.2 else keysA.2
            let pkOther := if forBob then keysA.1 else keysB.1
            let skOther := if forBob then keysA.2 else keysB.2
            (ProbOracleComp.runWith (fun q log => ProbComp.eval (S.signingOracle skSelf q log))
              ((OracleComp.interpret
                (OracleComp.sumHandler
                  (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
                  (forgeSimHandler F S sigBound forBob ideal ⟨n, d, pkSelf, pkOther, skOther⟩))
                (adversary n [])).run {}) []).map
              fun out => !out.2.contains out.1.2.forgedMsg &&
                S.verify pkSelf out.1.2.forgedMsg out.1.2.forgedSig := by
    simp only [WordSignatureScheme.eufCmaGame, signedDHToEUFCMA, ProbComp.eval_bind,
      ProbComp.eval_pure]
    have hInnerEval (keysSelf : List Bool × List Bool) :
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (S.signingOracle keysSelf.2))
          (do
            let d ← ProbOracleComp.sample (setupComp n)
            let keysOther ← ProbOracleComp.sample (S.keyGen n)
            let ctx : ForgeSimCtx F := ⟨n, d, keysSelf.1, keysOther.1, keysOther.2⟩
            let out ← (OracleComp.interpret
              (OracleComp.sumHandler
                (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
                (forgeSimHandler F S sigBound forBob ideal ctx))
              (adversary n [])).run {}
            return (out.2.forgedMsg, out.2.forgedSig))).run [])).bind
          (fun out => PMF.pure (!out.2.contains out.1.1 && S.verify keysSelf.1 out.1.1 out.1.2)) =
        (ProbComp.eval (setupComp n)).bind fun d =>
          (ProbComp.eval (S.keyGen n)).bind fun keysOther =>
            (ProbOracleComp.runWith
              (fun q log => ProbComp.eval (S.signingOracle keysSelf.2 q log))
              ((OracleComp.interpret
                (OracleComp.sumHandler
                  (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
                  (forgeSimHandler F S sigBound forBob ideal
                    ⟨n, d, keysSelf.1, keysOther.1, keysOther.2⟩))
                (adversary n [])).run {}) []).map
              fun out => !out.2.contains out.1.2.forgedMsg &&
                S.verify keysSelf.1 out.1.2.forgedMsg out.1.2.forgedSig := by
      rw [ProbOracleComp.eval_run_interpret_eq_runWith]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.map]
    simp_rw [hInnerEval]
    rw [PMF.bind_comm (ProbComp.eval (S.keyGen n)) (ProbComp.eval (setupComp n))]
    refine congrArg (PMF.bind _) (funext fun d => ?_)
    cases forBob with
    | false => rfl
    | true =>
      rw [PMF.bind_comm (ProbComp.eval (S.keyGen n)) (ProbComp.eval (S.keyGen n))]
      rfl
  have hBindAdv : ∀ {α : Type} (μ : PMF α) (g₁ g₂ e : α → Game),
      (∀ x ∈ μ.support, Game.advantage (g₁ x) (g₂ x) ≤ Game.succProbability (e x)) →
      Game.advantage (μ.bind g₁) (μ.bind g₂) ≤ Game.succProbability (μ.bind e) := by
    intro α μ g₁ g₂ e hle
    have h1 : Game.succProbability (μ.bind g₁) ≤
        Game.succProbability (μ.bind g₂) + Game.succProbability (μ.bind e) :=
      Game.succProbability_bind_le_add_on_support μ fun x hx => by
        have h := NNReal.coe_le_coe.mpr (hle x hx)
        rw [Game.coe_advantage] at h
        have hr : (Game.succProbability (g₁ x) : ℝ) ≤
            Game.succProbability (g₂ x) + Game.succProbability (e x) := by
          linarith [(abs_le.mp h).2]
        exact_mod_cast hr
    have h2 : Game.succProbability (μ.bind g₂) ≤
        Game.succProbability (μ.bind g₁) + Game.succProbability (μ.bind e) :=
      Game.succProbability_bind_le_add_on_support μ fun x hx => by
        have h := NNReal.coe_le_coe.mpr (hle x hx)
        rw [Game.coe_advantage] at h
        have hr : (Game.succProbability (g₂ x) : ℝ) ≤
            Game.succProbability (g₁ x) + Game.succProbability (e x) := by
          linarith [(abs_le.mp h).1]
        exact_mod_cast hr
    rw [← NNReal.coe_le_coe, Game.coe_advantage, abs_le]
    have h1' : (Game.succProbability (μ.bind g₁) : ℝ) ≤
        Game.succProbability (μ.bind g₂) + Game.succProbability (μ.bind e) := by exact_mod_cast h1
    have h2' : (Game.succProbability (μ.bind g₂) : ℝ) ≤
        Game.succProbability (μ.bind g₁) + Game.succProbability (μ.bind e) := by exact_mod_cast h2
    constructor <;> linarith
  rw [hEuf]
  simp only [simBR93Game]
  refine hBindAdv (ProbComp.eval (setupComp n)) _ _ _ fun d _ => ?_
  refine hBindAdv (ProbComp.eval (S.keyGen n)) _ _ _ fun keysA hA => ?_
  refine hBindAdv (ProbComp.eval (S.keyGen n)) _ _ _ fun keysB hB => ?_
  exact hInner d keysA.1 keysA.2 keysB.1 keysB.2 (by
    cases forBob
    · exact hsigBound keysA hA
    · exact hsigBound keysB hB)


/-- Hop 2a advantage bound: rejecting forged Alice shares (`rejectForgeA`: `false → true`) changes
`simBR93Game` by at most the EUF-CMA success probability of `signedDHToEUFCMAA`. -/
theorem advantage_simBR93Game_forgeA_le (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (ideal : Bool)
    (adversary : BR93Adversary) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length) :
    Game.advantage
      (simBR93Game F S (fun m => ProbComp.eval (setupComp m)) false false
        (fun d => if ideal then some (sampleExpKeyLaw F n d) else none) adversary n)
      (simBR93Game F S (fun m => ProbComp.eval (setupComp m)) true false
        (fun d => if ideal then some (sampleExpKeyLaw F n d) else none) adversary n) ≤
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (signedDHToEUFCMAA F S setupComp sigBound ideal adversary) n)) :=
  advantage_simBR93Game_forge_le F S setupComp sigBound false ideal adversary n hsigBound

/-- Hop 2b advantage bound: with forged Alice shares already rejected, rejecting forged Bob
responses (`rejectForgeB`: `false → true`) changes `simBR93Game` by at most the EUF-CMA success
probability of `signedDHToEUFCMAB`. -/
theorem advantage_simBR93Game_forgeB_le (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (ideal : Bool)
    (adversary : BR93Adversary) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length) :
    Game.advantage
      (simBR93Game F S (fun m => ProbComp.eval (setupComp m)) true false
        (fun d => if ideal then some (sampleExpKeyLaw F n d) else none) adversary n)
      (simBR93Game F S (fun m => ProbComp.eval (setupComp m)) true true
        (fun d => if ideal then some (sampleExpKeyLaw F n d) else none) adversary n) ≤
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (signedDHToEUFCMAB F S setupComp sigBound ideal adversary) n)) :=
  advantage_simBR93Game_forge_le F S setupComp sigBound true ideal adversary n hsigBound

end Cslib.Crypto.Protocols.AKE
