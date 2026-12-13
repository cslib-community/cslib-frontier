/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Invariant
-- Internal CommittedOT proof modules: reads unexposed definitions and private proof lemmas.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Protocol
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Simulator
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Steps
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Tape
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MidMachine
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Invariant
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantFrame
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantSub
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantSenderBase
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantSender
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantRecvBase

/-!
# Invariant Preservation: Receiver Completion and Master `midInv_step`

This internal proof-support module completes the inductive invariant proof for
`midMachine cap otCap κ C`:

* `runWith_recvFinish_commit`: exact deterministic evaluation of `simHandleRecvFinish`'s
  ideal-functionality sequence (`comOTSend` if `sender ∈ C`, `deliverRecvOT`, `commitOutOT`),
  reused directly by Hop 1.
* `goodInv_recvFinish_step`: preserves `GoodInv` across honest-receiver completion, including the
  honest-honest `waitFinalMatch` deduction (`honestEOpenDom` + `rDeltaOpenDom` + `rDOpenDom`).
* `midInv_step_recvStep` and `midInv_step_recvFinish`: top-level `midMachine` step preservation
  for `recvStep` and `recvFinish`.
* `midInv_step`: master inductive invariant theorem covering every query of `midMachine`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Exact evaluation of `simHandleRecvFinish`'s ideal-functionality commit sequence -/

/-- Exact deterministic evaluation of the `fComOT` interaction inside `simHandleRecvFinish`
(`comOTSend` when `sender ∈ C`, `deliverRecvOT`, `commitOutOT`). Reused by both `InvariantStep`
and `Hop1`. -/
private theorem runWith_recvFinish_commit {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId slot0 slot1 : ℕ} (hot : otId < otCap κ) (h0 : slot0 < cap κ) (h1 : slot1 < cap κ)
    {d : SimRecvData} (hph : sim.simRecv sender otId = .stage6Finish d)
    (hAuth : sender ∉ C → sim.simSenderAnn sender otId = some ⟨slot0, slot1, d.slotOut⟩)
    (hDel0 : (sim.simHCom.hcom.bank sender).comDelivered slot0 = true)
    (hDel1 : (sim.simHCom.hcom.bank sender).comDelivered slot1 = true) :
    let m0 := ((ideal.hcomAnd.hcom.bank sender).bits slot0).getD false
    let m1 := ((ideal.hcomAnd.hcom.bank sender).bits slot1).getD false
    let cBit := ((ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotC).getD false
    let z := if cBit then m1 else m0
    let rBank := ideal.hcomAnd.hcom.bank (1 - sender)
    let ok := match rBank.bits d.slotOut with | none => true | some b' => decide (b' = z)
    let st1 : ComOTSlotState :=
      { ideal.otSlots sender otId with
        senderSub := some ⟨slot0, slot1, d.slotOut⟩
        recvDelivered := true
        outputBit := some z }
    let ideal1 := ideal.setOT sender otId st1
    let ideal' := match rBank.bits d.slotOut with
      | none =>
        let rb' := { rBank with bits := Function.update rBank.bits d.slotOut (some z) }
        { ideal1 with hcomAnd := { ideal1.hcomAnd with
            hcom := { bank := Function.update ideal1.hcomAnd.hcom.bank (1 - sender) rb' } } }
      | some _ => ideal1
    ProbOracleComp.runWith (idealPureOracle C) (do
      let _ ← if sender ∈ C then
          queryNet (.inl (sender, .comOTSend otId slot0 slot1 d.slotOut))
        else pure (.inl none)
      let _ ← queryNet (.inr (.deliverRecvOT sender otId))
      let rMatch ← queryNet (.inr (.commitOutOT sender otId))
      pure (match rMatch with | .inr (.outMatch (some b)) => b | _ => true)) ideal =
      PMF.pure (ok, ideal') := by
  intro m0 m1 cBit z rBank ok st1 ideal1 ideal'
  have hR0 := hInv.recvSlot sender hr otId hot
  have hRSub := hR0.dataSub d (by simp [hph, SimRecvPhase.data?])
  have hRVal := hR0.idealSubValid _ hRSub
  have hRDelF := hR0.notDelivered_of_ne_done (fun _ _ _ => by simp [hph])
  have hRAbF := hR0.notAborted_of_ne_aborted (by simp [hph])
  obtain ⟨cV, hcV⟩ := Option.isSome_iff_exists.mp hRVal.2.2
  have hCapS : (ideal.hcomAnd.hcom.bank sender).cap = cap κ := (hInv.bankRel sender).idealCap
  have hCapR : rBank.cap = cap κ := (hInv.bankRel (1 - sender)).idealCap
  have hStep1 :
      ∃ idA : ComOTState,
        ProbOracleComp.runWith (idealPureOracle C)
          (if sender ∈ C then queryNet (.inl (sender, .comOTSend otId slot0 slot1 d.slotOut))
           else pure (.inl none)) ideal = PMF.pure (.inl none, idA) ∧
        idA.hcomAnd = ideal.hcomAnd ∧ idA.otCap = otCap κ ∧
        idA.otSlots sender otId =
          { ideal.otSlots sender otId with senderSub := some ⟨slot0, slot1, d.slotOut⟩ } ∧
        (∀ s2 ot2, s2 ≠ sender ∨ ot2 ≠ otId → idA.otSlots s2 ot2 = ideal.otSlots s2 ot2) ∧
        ((ideal.hcomAnd.hcom.bank sender).bits slot0).isSome = true ∧
        ((ideal.hcomAnd.hcom.bank sender).bits slot1).isSome = true := by
    by_cases hs : sender ∈ C
    · have hSNone := hR0.corruptSenderNoEarlySub hs (by simp [hph, SimRecvPhase.stage])
      have hb0 : ((ideal.hcomAnd.hcom.bank sender).bits slot0).isSome = true := by
        rw [← (hInv.bankRel sender).corruptBits hs slot0 h0]
        exact (hInv.bankRel sender).comDelBits _ hDel0
      have hb1 : ((ideal.hcomAnd.hcom.bank sender).bits slot1).isSome = true := by
        rw [← (hInv.bankRel sender).corruptBits hs slot1 h1]
        exact (hInv.bankRel sender).comDelBits _ hDel1
      let idA := ideal.setOT sender otId
        { ideal.otSlots sender otId with senderSub := some ⟨slot0, slot1, d.slotOut⟩ }
      refine ⟨idA, ?_, rfl, hInv.otCapEq, by simp [idA, ComOTState.setOT],
        fun s2 ot2 hne => setOT_ne ideal sender s2 otId ot2 _ hne, hb0, hb1⟩
      simp only [hs, ↓reduceIte]; erw [ProbOracleComp.runWith_query]
      simp [idealPureOracle, routedPure, hs, ComOTState.stepInput, hInv.otCapEq, hot, hCapS, h0, h1,
        hRVal.2.1, hSNone, hb0, hb1, idA]
    · obtain ⟨hSSub, _, _, _, hb0,
        hb1⟩ := (hInv.senderSlot sender hs otId hot).annMatch _ (hAuth hs)
      refine ⟨ideal, ?_, rfl, hInv.otCapEq, by cases h : ideal.otSlots sender otId; simp_all,
        fun _ _ _ => rfl, hb0, hb1⟩
      simp [hs, ProbOracleComp.runWith_pure]
  obtain ⟨idA, hRun1, hAHCom, hACap, hASelf, hANe, hb0, hb1⟩ := hStep1
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hb0
  obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp hb1
  have hzEq : z = if cV then v1 else v0 := by simp [z, cBit, m0, m1, hcV, hv0, hv1]
  have hStep2 : routedPure C ComOTState.stepInput ComOTState.stepBackdoor
      (.inr (.deliverRecvOT sender otId)) idA = (.inr .ack, ideal1) := by
    have hId1Eq : idA.setOT sender otId
        { idA.otSlots sender otId with recvDelivered := true, outputBit := some z } = ideal1 := by
      cases ideal; cases idA
      simp only [ideal1, ComOTState.setOT, ComOTState.mk.injEq] at hAHCom hACap hASelf hANe ⊢
      refine ⟨hAHCom, hACap.trans hInv.otCapEq.symm, ?_⟩
      funext s2 ot2
      by_cases hEq : s2 = sender ∧ ot2 = otId
      · rcases hEq with ⟨rfl, rfl⟩; simp [hASelf, st1]
      · have hne := not_and_or.mp hEq
        rw [update₂_of_ne _ sender s2 otId ot2 _ hne, update₂_of_ne _ sender s2 otId ot2 _ hne]
        exact hANe s2 ot2 hne
    rw [← hId1Eq]
    simp [routedPure, ComOTState.stepBackdoor, hACap, hot, hASelf, hRAbF, hRDelF,
      ComOTState.evalOT?, hRSub, hAHCom, hv0, hv1, hcV, hzEq]
  have hRunBody : ProbOracleComp.runWith (idealPureOracle C) (do
      let _ ← queryNet (.inr (.deliverRecvOT sender otId))
      let rMatch ← queryNet (.inr (.commitOutOT sender otId))
      pure (match rMatch with | .inr (.outMatch (some b)) => b | _ => true)) idA =
      PMF.pure (ok, ideal') := by
    erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    simp only [idealPureOracle, PMF.pure_bind, hStep2]
    erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    have hLtCapR : d.slotOut < (ideal.hcomAnd.hcom.bank (1 - sender)).cap := by
      rw [hCapR]; exact hRVal.2.1
    simp only [idealPureOracle, PMF.pure_bind, routedPure_inr, ComOTState.stepBackdoor,
      ideal1, ComOTState.setOT, Function.update_self, hInv.otCapEq, hot, st1, hRSub,
      hLtCapR, decide_true, Bool.and_true, ↓reduceIte]
    cases hOut : rBank.bits d.slotOut <;>
      simp [ok, ideal', ideal1, st1, rBank, hOut, hInv.otCapEq, ComOTState.setOT, hRSub,
        ProbOracleComp.runWith_pure]
  by_cases hs : sender ∈ C
  · simp only [hs, ↓reduceIte] at hRun1 ⊢
    erw [ProbOracleComp.runWith_bind]; rw [hRun1, PMF.pure_bind]; exact hRunBody
  · simp only [hs, ↓reduceIte] at hRun1 ⊢
    erw [ProbOracleComp.runWith_bind]; rw [hRun1, PMF.pure_bind]; exact hRunBody

/-! ### `GoodInv` preservation across honest-receiver completion (`goodInv_recvFinish_step`) -/

/-- `BankRel` on honest receiver `r = 1 - sender ∉ C` across `simHandleRecvFinish`. -/
private theorem BankRel.of_recvFinish_r {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 : ℕ} {d : SimRecvData} {e0 e1 ok z : Bool}
    {sim sim' : ComOTSimState} {ideal ideal' : ComOTState}
    (hb : BankRel C c oc κ (1 - sender) sim ideal) (hr : (1 - sender) ∉ C)
    (hSlotOut : d.slotOut < c) (hph : sim.simRecv sender otId = .stage6Finish d)
    (hPhSelf : sim'.simRecv sender otId = .done slot0 slot1 d.slotOut)
    (hPhNe : ∀ ot' ≠ otId, sim'.simRecv sender ot' = sim.simRecv sender ot')
    (hSameS : sim'.simSender = sim.simSender)
    (hAndS : sim'.simHCom.andSlots = sim.simHCom.andSlots)
    (hAndI : ideal'.hcomAnd.andSlots = ideal.hcomAnd.andSlots)
    (hSimB : sim'.simHCom.hcom.bank (1 - sender) =
      { sim.simHCom.hcom.bank (1 - sender) with
        bits := if ((sim.simHCom.hcom.bank (1 - sender)).bits d.slotOut).isNone then
            Function.update (sim.simHCom.hcom.bank (1 - sender)).bits d.slotOut (some false)
          else (sim.simHCom.hcom.bank (1 - sender)).bits
        opened := Function.update (sim.simHCom.hcom.bank (1 - sender)).opened
          (finalCheckList c κ otId d.slotOut d.slotC e0 e1) (some (if ok then e0 else !e0)) })
    (hIdB : ideal'.hcomAnd.hcom.bank (1 - sender) =
      match (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut with
      | none =>
        { ideal.hcomAnd.hcom.bank (1 - sender) with
          bits := Function.update (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut (some z) }
      | some _ => ideal.hcomAnd.hcom.bank (1 - sender)) :
    BankRel C c oc κ (1 - sender) sim' ideal' := by
  have hIdExt : ∀ id, ((ideal.hcomAnd.hcom.bank (1 - sender)).bits id).isSome = true →
      (ideal'.hcomAnd.hcom.bank (1 - sender)).bits id =
        (ideal.hcomAnd.hcom.bank (1 - sender)).bits id := fun id hid => by
    rw [hIdB]; cases h : (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut with
    | none => exact Function.update_of_ne (fun hEq => by subst hEq; simp [h] at hid) _ _
    | some _ => rfl
  have hIdOutSome : ((ideal'.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut).isSome = true := by
    rw [hIdB]; cases h : (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut <;> simp [h]
  have hFinNotUser : ∀ l : List ℕ, l.all (· < c) = true →
      l ≠ finalCheckList c κ otId d.slotOut d.slotC e0 e1 := fun l hl =>
    allUser_ne_of_exists_ge hl ⟨majWireSlot c κ otId (majCircuit κ).outWire,
      by simp [finalCheckList], by unfold majWireSlot zSlot circWireSlot otBase; split_ifs <;>
        omega⟩
  have hSimExt : ∀ id, ((sim.simHCom.hcom.bank (1 - sender)).bits id).isSome = true →
      (sim'.simHCom.hcom.bank (1 - sender)).bits id =
        (sim.simHCom.hcom.bank (1 - sender)).bits id := fun id hid => by
    rw [hSimB]; dsimp only; split_ifs with hn
    · exact Function.update_of_ne (fun hEq => by subst hEq; simp_all) _ _
    · rfl
  have hIdFields : (ideal'.hcomAnd.hcom.bank (1 - sender)).cap = c ∧
      (ideal'.hcomAnd.hcom.bank (1 - sender)).aborted =
        (ideal.hcomAnd.hcom.bank (1 - sender)).aborted ∧
      (ideal'.hcomAnd.hcom.bank (1 - sender)).comDelivered =
        (ideal.hcomAnd.hcom.bank (1 - sender)).comDelivered ∧
      (ideal'.hcomAnd.hcom.bank (1 - sender)).opened =
        (ideal.hcomAnd.hcom.bank (1 - sender)).opened ∧
      (ideal'.hcomAnd.hcom.bank (1 - sender)).openDelivered =
        (ideal.hcomAnd.hcom.bank (1 - sender)).openDelivered := by
    rw [hIdB]; cases (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut <;>
      exact ⟨hb.idealCap, rfl, rfl, rfl, rfl⟩
  exact
    { simCap := by rw [hSimB]; exact hb.simCap
      idealCap := hIdFields.1
      abortedEq := by rw [hSimB, hIdFields.2.1]; exact hb.abortedEq
      comDelUser := fun id hid => by rw [hSimB, hIdFields.2.2.1]; exact hb.comDelUser id hid
      openDelUser := fun ids h => by rw [hSimB, hIdFields.2.2.2.2]; exact hb.openDelUser ids h
      simBitsLt := fun id h => by
        rw [hSimB] at h; dsimp only at h; split_ifs at h
        · by_cases hEq : id = d.slotOut
          · subst hEq; omega
          · rw [Function.update_of_ne hEq] at h; exact hb.simBitsLt id h
        · exact hb.simBitsLt id h
      idealBitsLt := fun id h => by
        rw [hIdB] at h; cases hOld : (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut with
        | none =>
          simp only [hOld] at h
          by_cases hEq : id = d.slotOut
          · subst hEq; exact hSlotOut
          · rw [Function.update_of_ne hEq] at h; exact hb.idealBitsLt id h
        | some _ => simp only [hOld] at h; exact hb.idealBitsLt id h
      comDelBits := fun id h => by
        rw [hSimB] at h; rw [hSimExt id (hb.comDelBits id h)]; exact hb.comDelBits id h
      openDelOpened := fun ids h => by
        rw [hSimB] at h ⊢; dsimp only at h ⊢
        by_cases hEq : ids = finalCheckList c κ otId d.slotOut d.slotC e0 e1
        · simp [hEq]
        · rw [Function.update_of_ne hEq]; exact hb.openDelOpened ids h
      idealComDelBits := fun id h => by
        rw [hIdFields.2.2.1] at h; rw [hIdExt id (hb.idealComDelBits id h)]
        exact hb.idealComDelBits id h
      idealOpenDelOpened := fun ids h => by
        rw [hIdFields.2.2.2.2] at h; rw [hIdFields.2.2.2.1]; exact hb.idealOpenDelOpened ids h
      idealOpenedXor := fun ids v h => by
        rw [hIdFields.2.2.2.1] at h
        obtain ⟨hAll, hXor⟩ := hb.idealOpenedXor ids v h
        obtain ⟨hAll', hXor'⟩ := allCommitted_and_xorBits_of_bits_ext hIdExt hAll
        exact ⟨hAll', hXor.trans hXor'.symm⟩
      corruptBits := fun hC => absurd hC hr, corruptOpened := fun hC => absurd hC hr
      corruptOpenedXor := fun hC => absurd hC hr, corruptAndHolds := fun hC => absurd hC hr
      corruptAndUser := fun hC => absurd hC hr
      honestBitsSub := fun _ id hid h => by
        by_cases hEq : id = d.slotOut
        · subst hEq; exact hIdOutSome
        · rw [hSimB] at h; dsimp only at h; split_ifs at h
          · rw [Function.update_of_ne hEq] at h
            rw [hIdExt id (hb.honestBitsSub hr id hid h)]; exact hb.honestBitsSub hr id hid h
          · rw [hIdExt id (hb.honestBitsSub hr id hid h)]; exact hb.honestBitsSub hr id hid h
      honestOpenedSub := fun _ ids v hall h => by
        rw [hSimB] at h; dsimp only at h
        rw [Function.update_of_ne (hFinNotUser ids hall)] at h
        rw [hIdFields.2.2.2.1]; exact hb.honestOpenedSub hr ids v hall h
      honestAndUser := fun _ idD hidD => by rw [hAndS, hAndI]; exact hb.honestAndUser hr idD hidD
      honestScratchBits := fun _ id hge hlt exp hexp => by
        have hneOut : id ≠ d.slotOut := by omega
        have hBitEq : (sim'.simHCom.hcom.bank (1 - sender)).bits id =
            (sim.simHCom.hcom.bank (1 - sender)).bits id := by
          rw [hSimB]; dsimp only; split_ifs
          · exact Function.update_of_ne hneOut _ _
          · rfl
        rw [hBitEq]; rw [hSameS, fin2_sub_self] at hexp
        have hOccEq : scratchOcc κ (sim.simSender (1 - sender) (slotOTId c κ id))
            (sim.simRecv sender (slotOTId c κ id)) (slotOff c κ id) = some exp := by
          by_cases hotEq : slotOTId c κ id = otId
          · rw [hotEq, hPhSelf] at hexp; rw [hotEq, hph]
            unfold scratchOcc at hexp ⊢
            simp only [recvBLim, recvYLim, recvULim, recvWireLim] at hexp ⊢
            exact hexp
          · rwa [hPhNe _ hotEq] at hexp
        have h0 := hb.honestScratchBits hr id hge hlt exp
        rw [fin2_sub_self] at h0; exact h0 hOccEq }

/-- Honest-honest `waitFinalMatch` preservation across `simHandleRecvFinish`: opening
`finalCheckList` to `if ok then e0 else !e0` forces `ok = true` whenever it matches `e0'`. -/
private theorem SenderSlotInv.of_recvFinish {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 : ℕ} {d : SimRecvData} {e0 e1 ok z : Bool}
    {sim sim' : ComOTSimState} {ideal ideal' : ComOTState} {track : MidTrack}
    (hS : SenderSlotInv C c oc κ sender otId sim ideal track)
    (hR : RecvSlotInv C c oc κ sender otId sim ideal track)
    (hr : (1 - sender) ∉ C) (h0 : slot0 < c) (hph : sim.simRecv sender otId = .stage6Finish d)
    (hAuth : sim.simSenderAnn sender otId = some ⟨slot0, slot1, d.slotOut⟩)
    (he0 : (sim.simHCom.hcom.bank sender).opened
      (eOpenList c κ otId (survSide κ d.cSBits d.cRBits 0)
        (fun k => d.deltaBits (pairIdx κ 0 k)) d.dBit slot0) = some e0)
    (hKeep : sim'.simSender sender otId = sim.simSender sender otId ∧
      sim'.simSenderAnn sender otId = sim.simSenderAnn sender otId ∧
      sim'.simSentCoinR sender otId = sim.simSentCoinR sender otId ∧
      sim'.simABits sender otId = sim.simABits sender otId ∧
      sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender)
    (hRBOp : (sim'.simHCom.hcom.bank (1 - sender)).opened =
      Function.update (sim.simHCom.hcom.bank (1 - sender)).opened
        (finalCheckList c κ otId d.slotOut d.slotC e0 e1) (some (if ok then e0 else !e0)))
    (hIdS : ideal'.hcomAnd.hcom.bank sender = ideal.hcomAnd.hcom.bank sender)
    (hIdOT : ideal'.otSlots sender otId =
      { ideal.otSlots sender otId with
        senderSub := some ⟨slot0, slot1, d.slotOut⟩
        recvDelivered := true
        outputBit := some z })
    (hOkBit : ok = true → (ideal'.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut = some z) :
    SenderSlotInv C c oc κ sender otId sim' ideal' track := by
  have hSlotOut : d.slotOut < c := (hR.idealSubValid _ (hR.dataSub d (by simp [hph,
      SimRecvPhase.data?]))).2.1
  have hSSubOld := (hS.annMatch _ hAuth).1
  have hSameSSub : (ideal'.otSlots sender otId).senderSub =
      (ideal.otSlots sender otId).senderSub := by
    rw [hIdOT, hSSubOld]
  have hT0 := hR.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  have hDelR : (track sender otId).rOpenedDelta = numPairs κ := by
    simpa [hph] using hR.rOpenedDeltaEq
  have hDBitR : (track sender otId).rDBit = d.dBit := hT0.2.2.2.2.2.2.2 hph
  have hNeDelta : ∀ j k side, [bSlot c κ otId j k side, uSlot c κ otId] ≠
      finalCheckList c κ otId d.slotOut d.slotC e0 e1 := fun j k side =>
    (list_ne_of_head_lt hSlotOut fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · unfold bSlot otBase; omega
      · unfold uSlot otBase; omega).symm
  exact
    { annMatch := fun sub h => by rw [hKeep.2.1] at h; rw [hSameSSub, hIdS]; exact hS.annMatch sub h
      idealSubValid := fun sub h => by rw [hSameSSub] at h; rw [hIdS]; exact hS.idealSubValid sub h
      idleIff := by rw [hKeep.1, hKeep.2.1]; exact hS.idleIff
      dataSub := fun dS h => by rw [hKeep.1] at h; rw [hSameSSub]; exact hS.dataSub dS h
      doneIff := fun sc sl => by rw [hKeep.1, hIdOT, ← hSSubOld]; exact hS.doneIff sc sl
      delHasSub := by rw [hIdOT, ← hSSubOld]; exact hS.delHasSub
      abortedIff := by rw [hKeep.1, hIdOT]; exact hS.abortedIff
      notBothDoneAborted := by rw [hIdOT]; exact hS.notBothDoneAborted
      idxBounds := by rw [hKeep.1]; exact hS.idxBounds
      sOpenedCoinEq := by dsimp only; rw [hKeep.1]; exact hS.sOpenedCoinEq
      sOpenedAlignEq := by dsimp only; rw [hKeep.1]; exact hS.sOpenedAlignEq
      sOpenedEEq := by dsimp only; rw [hKeep.1]; exact hS.sOpenedEEq
      sAlignZero := hS.sAlignZero
      trackDataMatch := fun dS hdS => by
        rw [hKeep.1] at hdS ⊢
        obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := hS.trackDataMatch dS hdS
        refine ⟨t1, t2, fun p hp => ?_, t4, t5, t6, t7, t8⟩
        obtain ⟨hd1, hd2⟩ := t3 p hp
        refine ⟨hd1, ?_⟩
        dsimp only [decodePair] at hd2 ⊢
        rw [hRBOp, Function.update_of_ne (hNeDelta _ _ _)]; exact hd2
      waitFinalMatch := fun dS sc e0' e1' hphS => by
        rw [hKeep.1] at hphS
        obtain ⟨w1, w2, w3, _, w5⟩ := hS.waitFinalMatch dS sc e0' e1' hphS
        have hscLt : sc < c := by simpa [hphS] using hS.idxBounds
        have hdSO : dS.slotOut = d.slotOut := by
          have h1 := hS.dataSub dS (by simp [hphS, SimSenderPhase.data?])
          rw [hSSubOld, Option.some.injEq] at h1
          exact (congrArg ComOTSenderSub.slotOut h1).symm
        refine ⟨w1, w2, by rw [hRBOp,
          Function.update_of_ne (dOpenList_ne_finalCheck hSlotOut e0 e1).symm]; exact w3,
          fun hC => absurd hC hr, fun _ => ⟨by rw [hIdOT]; exact (w5 hr).1, fun hFin => ?_⟩⟩
        rw [hRBOp] at hFin
        have hOldNone : (sim.simHCom.hcom.bank (1 - sender)).opened
            (finalCheckList c κ otId dS.slotOut sc e0' e1') = none :=
          hR.noEarlyFinalOpen dS.slotOut sc e0' e1' (hdSO ▸ hSlotOut) (Or.inl fun _ _ _ =>
            by simp [hph])
        have hListEq : finalCheckList c κ otId dS.slotOut sc e0' e1' =
            finalCheckList c κ otId d.slotOut d.slotC e0 e1 := by
          by_contra hne; rw [Function.update_of_ne hne, hOldNone] at hFin; cases hFin
        rw [hListEq, Function.update_self, Option.some.injEq] at hFin
        have hsDBitEq : (track sender otId).sDBit = d.dBit :=
          (hR.rDOpenDom sc hscLt _ w3).2.trans hDBitR
        have hsDel0 : (track sender otId).sDelta (pairIdx κ 0 0) = d.deltaBits (pairIdx κ 0 0) := by
          have hp0 : pairIdx κ 0 0 < numPairs κ :=
              pairIdx_lt (by unfold majWidth; omega) (privRep_pos κ)
          have hST := (hS.trackDataMatch dS (by simp [hphS, SimSenderPhase.data?])).2.2.1
            (pairIdx κ 0 0) (by simp [hphS, SimSenderPhase.stage])
          dsimp only at hST
          rw [show pairIdx κ 0 0 / privRep κ =
            0 from congrArg Prod.fst (decodePair_pairIdx (privRep_pos κ)),
            show pairIdx κ 0 0 % privRep κ =
              0 from congrArg Prod.snd (decodePair_pairIdx (privRep_pos κ))] at hST
          have hDom :=
              (hR.rDeltaOpenDom 0 (by unfold majWidth; omega) 0 (privRep_pos κ) _ _ hST.2).2.2
          exact hDom.trans (hT0.2.2.2.1 _ (hDelR ▸ hp0)).symm
        obtain ⟨_, br0, _, _, hM, hDisj⟩ := hS.honestEOpenDom hr _ _ d.dBit slot0 h0 e0 he0
        have hbr0 : br0 = (track sender otId).sDBit := by
          have hm0 := (hM 0 (privRep_pos κ)).2
          rw [hsDel0, ← hsDBitEq] at hm0
          generalize d.deltaBits (pairIdx κ 0 0) = del at hm0
          generalize (track sender otId).sDBit = db at hm0 ⊢
          cases del <;> cases db <;> cases br0 <;> simp at hm0 ⊢
        have he0Eq : e0 = e0' := by
          rcases hDisj with ⟨_, _, heq⟩ | ⟨hContra, _, _⟩
          · exact heq.trans w1
          · rw [hbr0] at hContra; cases (track sender otId).sDBit <;> simp at hContra
        have hOkTrue : ok = true := by
          rw [he0Eq] at hFin; cases ok
          · cases e0' <;> simp at hFin
          · rfl
        exact ⟨by simp [hIdOT], z, by simp [hIdOT], hdSO ▸ hOkBit hOkTrue⟩
      noEscapeRecv := fun hC => absurd hC hr, afterWaitRecvRot := fun hC => absurd hC hr
      rFailedAnyWitness := fun hC => absurd hC hr, corruptRecvDeltaOpened := fun hC => absurd hC hr
      pivotValid := fun hC => absurd hC hr, corruptRecvCoinOpenTrack := fun hC => absurd hC hr
      corruptRecvAudPassed := fun hC => absurd hC hr,
        corruptRecvNoFailAfterAudit := fun hC => absurd hC hr
      corruptRecvVerZ := fun hC => absurd hC hr, corruptRecvAlignMatch := fun hC => absurd hC hr
      corruptRecvVerCirc := fun hC => absurd hC hr, corruptRecvNoEarlySub := fun hC => absurd hC hr
      honestAudOpened := fun _ p hp => by
        rw [hKeep.2.2.2.1, hKeep.2.2.2.2]; exact hS.honestAudOpened hr p hp
      honestCSOpenDom := fun p hp v hv =>
        by rw [hKeep.2.2.2.2] at hv; exact hS.honestCSOpenDom p hp v hv
      honestCRSync := fun _ p hp hSt => by
        rw [hKeep.1] at hSt; rw [hKeep.2.2.1]; exact hS.honestCRSync hr p hp hSt
      noEarlyEOpen := fun s0 d0 br sl hsl hSt => by
        rw [hKeep.1] at hSt; rw [hKeep.2.2.2.2]; exact hS.noEarlyEOpen s0 d0 br sl hsl hSt
      honestEOpened := fun dS sc e0' e1' hphS => by
        rw [hKeep.1] at hphS; rw [hKeep.2.2.2.2]; exact hS.honestEOpened dS sc e0' e1' hphS
      honestAlignOpenDom := fun _ sA dA br j hj1 hj2 v hv => by
        rw [hKeep.2.2.2.2] at hv; exact hS.honestAlignOpenDom hr sA dA br j hj1 hj2 v hv
      honestEOpenDom := fun _ s0 d0 br sl hsl v hv => by
        rw [hKeep.2.2.2.2] at hv; rw [hSameSSub]; exact hS.honestEOpenDom hr s0 d0 br sl hsl v hv }

/-- `GoodInv` preservation across honest-receiver completion (`simHandleRecvFinish`). -/
private theorem goodInv_recvFinish_step {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal ideal' : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId slot0 slot1 : ℕ} (hot : otId < otCap κ) (h0 : slot0 < cap κ) (_h1 : slot1 < cap κ)
    {d : SimRecvData} {e0 e1 ok z : Bool}
    (hph : sim.simRecv sender otId = .stage6Finish d)
    (hAuth : sender ∉ C → sim.simSenderAnn sender otId = some ⟨slot0, slot1, d.slotOut⟩)
    (hDel0 : (sim.simHCom.hcom.bank sender).comDelivered slot0 = true)
    (hDel1 : (sim.simHCom.hcom.bank sender).comDelivered slot1 = true)
    (he0 : (sim.simHCom.hcom.bank sender).opened
      (eOpenList (cap κ) κ otId (survSide κ d.cSBits d.cRBits 0)
        (fun k => d.deltaBits (pairIdx κ 0 k)) d.dBit slot0) = some e0)
    (hIdCap : ideal'.otCap = otCap κ)
    (hIdAnd : ideal'.hcomAnd.andSlots = ideal.hcomAnd.andSlots)
    (hIdBS : ideal'.hcomAnd.hcom.bank sender = ideal.hcomAnd.hcom.bank sender)
    (hIdBR : ideal'.hcomAnd.hcom.bank (1 - sender) =
      match (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut with
      | none =>
        { ideal.hcomAnd.hcom.bank (1 - sender) with
          bits := Function.update (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut (some z) }
      | some _ => ideal.hcomAnd.hcom.bank (1 - sender))
    (hIdOTSelf : ideal'.otSlots sender otId =
      { ideal.otSlots sender otId with
        senderSub := some ⟨slot0, slot1, d.slotOut⟩
        recvDelivered := true
        outputBit := some z })
    (hIdOTNe : ∀ s2 ot2, s2 ≠ sender ∨ ot2 ≠ otId → ideal'.otSlots s2 ot2 = ideal.otSlots s2 ot2)
    (hOkBit : ok = true → (ideal'.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut = some z) :
    let s1 := if ((sim.simHCom.hcom.bank (1 - sender)).bits d.slotOut).isNone then
        sim.commitSlot (1 - sender) d.slotOut false
      else sim
    let s2 := s1.openSlot (1 - sender) (finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1)
      (if ok then e0 else !e0)
    GoodInv C cap otCap κ (s2.setRecv sender otId (.done slot0 slot1 d.slotOut)) ideal' track := by
  intro s1 s2
  let sim' := s2.setRecv sender otId (.done slot0 slot1 d.slotOut)
  change GoodInv C cap otCap κ sim' ideal' track
  have hR0 := hInv.recvSlot sender hr otId hot
  have hRSub := hR0.dataSub d (by simp [hph, SimRecvPhase.data?])
  have hRVal := hR0.idealSubValid _ hRSub
  have hSlotC : d.slotC < cap κ := hRVal.1
  have hSlotOut : d.slotOut < cap κ := hRVal.2.1
  have hRAbF := hR0.notAborted_of_ne_aborted (by simp [hph])
  have hS1Fields : s1.simRecv = sim.simRecv ∧ s1.simSender = sim.simSender ∧
      s1.simSenderAnn = sim.simSenderAnn ∧ s1.simRecvAnn = sim.simRecvAnn ∧
      s1.simSentCoinR = sim.simSentCoinR ∧ s1.simABits = sim.simABits ∧
      s1.simFOT = sim.simFOT ∧ s1.simHCom.andSlots = sim.simHCom.andSlots ∧
      s1.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender := by
    dsimp only [s1]; split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        by simp [ComOTSimState.commitSlot, ComOTSimState.setBank,
          Function.update_of_ne (show sender ≠ 1 - sender by omega)]⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hSB : sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender := by
    simp [sim', s2, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank,
      Function.update_of_ne (show sender ≠ 1 - sender by omega), hS1Fields.2.2.2.2.2.2.2.2]
  have hSimB : sim'.simHCom.hcom.bank (1 - sender) =
      { sim.simHCom.hcom.bank (1 - sender) with
        bits := if ((sim.simHCom.hcom.bank (1 - sender)).bits d.slotOut).isNone then
            Function.update (sim.simHCom.hcom.bank (1 - sender)).bits d.slotOut (some false)
          else (sim.simHCom.hcom.bank (1 - sender)).bits
        opened := Function.update (sim.simHCom.hcom.bank (1 - sender)).opened
          (finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1) (some (if ok then e0
            else !e0)) } := by
    dsimp only [sim', s2, s1]; split_ifs <;>
      simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
        ComOTSimState.setBank]
  have hRBOp : (sim'.simHCom.hcom.bank (1 - sender)).opened =
      Function.update (sim.simHCom.hcom.bank (1 - sender)).opened
        (finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1) (some (if ok then e0
          else !e0)) := by
    rw [hSimB]
  have hPhNe : ∀ s' ot', s' ≠ sender ∨ ot' ≠ otId → sim'.simRecv s' ot' = sim.simRecv s' ot' :=
    fun s' ot' hne => by
      change (s2.setRecv sender otId _).simRecv s' ot' = _
      rw [setRecv_ne s2 sender s' otId ot' _ hne]; exact congrFun (congrFun hS1Fields.1 s') ot'
  have hIdExt : ∀ q id, ((ideal.hcomAnd.hcom.bank q).bits id).isSome = true →
      (ideal'.hcomAnd.hcom.bank q).bits id = (ideal.hcomAnd.hcom.bank q).bits id := fun q id hid =>
        by
    by_cases hqr : q = 1 - sender
    · subst hqr; rw [hIdBR]; cases h : (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut with
      | none => exact Function.update_of_ne (fun hEq => by subst hEq; simp [h] at hid) _ _
      | some _ => rfl
    · have hqs : q = sender := by fin_cases sender <;> fin_cases q <;> simp_all
      rw [hqs, hIdBS]
  have hSimExtR : ∀ id, ((sim.simHCom.hcom.bank (1 - sender)).bits id).isSome = true →
      (sim'.simHCom.hcom.bank (1 - sender)).bits id =
        (sim.simHCom.hcom.bank (1 - sender)).bits id := fun id hid => by
    rw [hSimB]; dsimp only; split_ifs with hn
    · exact Function.update_of_ne (fun hEq => by subst hEq; simp_all) _ _
    · rfl
  have hFinRng : ∀ x ∈ finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1,
      x < cap κ ∨ (otBase (cap κ) κ otId + 5 * numPairs κ ≤ x ∧
        x < otBase (cap κ) κ otId + comOTStride κ) := fun x hx => by
    simp only [finalCheckList, List.mem_cons] at hx
    rcases hx with rfl | rfl | hrest
    · exact Or.inl hSlotOut
    · exact Or.inr (majWireSlot_in_recvWindow (by
        have hOut : (majCircuit κ).outWire < majWidth κ + (majCircuit κ).gates.length :=
          (majCircuit_wf κ).2.2
        have hLe := majCircuit_gates_le κ; omega))
    · split_ifs at hrest
      · simp only [List.mem_singleton] at hrest; subst hrest; exact Or.inl hSlotC
      · simp at hrest
  have hNeDelta : ∀ j k side, [bSlot (cap κ) κ otId j k side, uSlot (cap κ) κ otId] ≠
      finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1 := fun j k side =>
    (list_ne_of_head_lt hSlotOut fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · unfold bSlot otBase; omega
      · unfold uSlot otBase; omega).symm
  refine
    { otCapEq := hIdCap
      bankRel := fun q => by
        by_cases hqr : q = 1 - sender
        · subst hqr
          exact (hInv.bankRel (1 - sender)).of_recvFinish_r hr hSlotOut hph
            (slot0 := slot0) (slot1 := slot1)
            (by simp [sim', ComOTSimState.setRecv]) (fun ot' hne => hPhNe sender ot' (Or.inr hne))
            (by change s1.simSender = _; exact hS1Fields.2.1)
            (by change s1.simHCom.andSlots = _; exact hS1Fields.2.2.2.2.2.2.2.1)
            hIdAnd hSimB hIdBR
        · have hqs : q = sender := by fin_cases sender <;> fin_cases q <;> simp_all
          rw [hqs]
          exact (hInv.bankRel sender).congr hSB hIdBS
            (by change s1.simHCom.andSlots sender = _; rw [hS1Fields.2.2.2.2.2.2.2.1])
            (by rw [hIdAnd]) (by change s1.simSender sender = _; rw [hS1Fields.2.1])
            (funext fun ot => hPhNe (1 - sender) ot (Or.inl (by omega)))
      fotRel := by
        have hF := hInv.fotRel.of_recv_sameBLim hr (by simp [hph])
          (by simp [sim', ComOTSimState.setRecv])
          (by simp [sim', ComOTSimState.setRecv, hph, recvBLim]) hPhNe
          ⟨hS1Fields.2.2.2.2.2.2.1, hS1Fields.2.1, hS1Fields.2.2.2.2.2.1, hSB⟩ ⟨rfl, rfl, rfl⟩
        rwa [MidTrack.set_self_eq] at hF
      senderSlot := fun s' hs' ot' hot' => by
        by_cases hEq : sender = s' ∧ otId = ot'
        · rcases hEq with ⟨rfl, rfl⟩
          exact (hInv.senderSlot sender hs' otId hot').of_recvFinish hR0 hr h0 hph (hAuth hs') he0
            ⟨by change s1.simSender sender otId = _; rw [hS1Fields.2.1],
             by change s1.simSenderAnn sender otId = _; rw [hS1Fields.2.2.1],
             by change s1.simSentCoinR sender otId = _; rw [hS1Fields.2.2.2.2.1],
             by change s1.simABits sender otId = _; rw [hS1Fields.2.2.2.2.2.1], hSB⟩
            hRBOp hIdBS hIdOTSelf hOkBit
        · have hne' : s' ≠ sender ∨ ot' ≠ otId := (not_and_or.mp hEq).imp Ne.symm Ne.symm
          exact (hInv.senderSlot s' hs' ot' hot').of_other_open
            (by change s1.simSender s' ot' = _; rw [hS1Fields.2.1])
            (by change s1.simSenderAnn s' ot' = _; rw [hS1Fields.2.2.1])
            (by change s1.simSentCoinR s' ot' = _; rw [hS1Fields.2.2.2.2.1])
            (by change s1.simABits s' ot' = _; rw [hS1Fields.2.2.2.2.2.1])
            (fun _ _ _ => by change s1.simFOT s' _ = _; rw [hS1Fields.2.2.2.2.2.2.1])
            (hIdOTNe s' ot' hne') rfl
            (fun id hid => hIdExt s' id hid) (fun id hid => hIdExt (1 - s') id hid)
            (fun id hid => by
              by_cases hqr : 1 - s' = 1 - sender
              · rw [hqr]; exact hSimExtR id (by rwa [← hqr])
              · have hqs : 1 - s' = sender := by fin_cases sender <;> fin_cases s' <;> simp_all
                rw [hqs, hSB])
            (fun ids hRec => by
              by_cases hqr : 1 - s' = 1 - sender
              · have hsEq : s' = sender := by rw [← fin2_sub_self s', hqr, fin2_sub_self]
                subst hsEq
                have hne : ot' ≠ otId := hne'.resolve_left (not_not.mpr rfl)
                rw [hRBOp]
                exact Function.update_of_ne (isRecvList_ne_of_range hFinRng hRec hne.symm) _ _
              · have hqs : 1 - s' = sender := by fin_cases sender <;> fin_cases s' <;> simp_all
                rw [hqs, hSB])
            (fun ids hSnd => by
              by_cases hqr : s' = 1 - sender
              · rw [hqr, hRBOp]
                exact Function.update_of_ne (isSenderList_ne_of_recvRange hFinRng hSnd) _ _
              · have hqs : s' = sender := by fin_cases sender <;> fin_cases s' <;> simp_all
                rw [hqs, hSB])
            (fun _ _ _ _ h =>
              by change s1.simHCom.andSlots _ _ = _; rw [hS1Fields.2.2.2.2.2.2.2.1]; exact h)
            (fun hC1 hPast => corruptRecv_uSlot_isSome hInv hs' hC1 hot' hPast)
      recvSlot := fun s' hr' ot' hot' => by
        by_cases hEq : sender = s' ∧ otId = ot'
        · rcases hEq with ⟨rfl, rfl⟩
          have hPh' : sim'.simRecv sender otId = .done slot0 slot1 d.slotOut := by
            simp [sim', ComOTSimState.setRecv]
          have hSSubValid : ∀ sub, (ideal'.otSlots sender otId).recvSub = some sub →
              sub.slotC < cap κ ∧ sub.slotOut < cap κ ∧
              ((ideal'.hcomAnd.hcom.bank (1 - sender)).bits sub.slotC).isSome = true := fun sub h =>
                by
            rw [hIdOTSelf] at h
            obtain ⟨a, b, hc⟩ := hR0.idealSubValid sub h
            exact ⟨a, b, by rw [hIdExt (1 - sender) sub.slotC hc]; exact hc⟩
          have hSide : ∀ j k side β, sideDisagree sim' (cap κ) κ sender otId j k side β =
              sideDisagree sim (cap κ) κ sender otId j k side β := by
            intro j k side β
            unfold sideDisagree
            rw [hSB]
            have hF : sim'.simFOT sender ⟨otId, j, k, side⟩ = sim.simFOT sender ⟨otId, j, k,
                side⟩ := by
              change s1.simFOT sender _ = _; rw [hS1Fields.2.2.2.2.2.2.1]
            rw [hF]
          exact
            { annMatch := fun sub h => by
                change s1.simRecvAnn sender otId = some sub at h; rw [hS1Fields.2.2.2.1] at h
                obtain ⟨h1, h2, h3, h4⟩ := hR0.annMatch sub h
                exact ⟨by rw [hIdOTSelf]; exact h1, h2, h3,
                  by rw [hIdExt (1 - sender) sub.slotC h4]; exact h4⟩
              idealSubValid := hSSubValid
              idleIff := by
                rw [hPh']; change _ ↔ s1.simRecvAnn sender otId = none; rw [hS1Fields.2.2.2.1]
                simp [hR0.annSome_of_ne_idle (by simp [hph])]
              dataSub := fun _ h => by simp [hPh', SimRecvPhase.data?] at h
              doneIff := fun s0' s1' sl' => by
                rw [hPh', hIdOTSelf]; dsimp only
                constructor
                · intro h; injection h with a b c; subst a b c
                  exact ⟨rfl, ⟨⟨slot0, slot1, d.slotOut⟩, rfl, rfl, rfl⟩, ⟨⟨d.slotC, d.slotOut⟩,
                    hRSub, rfl⟩⟩
                · rintro ⟨_, ⟨sSub, hsSub, rfl, rfl⟩, ⟨rSub, hrSub, rfl⟩⟩
                  injection hsSub with h1'; subst h1'
                  rw [hRSub, Option.some.injEq] at hrSub; subst hrSub; rfl
              doneHasOut := fun _ _ _ _ => ⟨z, by simp [hIdOTSelf]⟩
              delHasSub := fun _ => by simp [hIdOTSelf, hRSub]
              abortedIff := by rw [hPh', hIdOTSelf]; simp [hRAbF]
              notBothDoneAborted := fun _ => by simp [hIdOTSelf, hRAbF]
              idxBounds := by simp [hPh']
              rCoinSentEq := by rw [hPh']; simpa [hph] using hR0.rCoinSentEq
              rAuditedEq := fun hNC => by rw [hPh']; simpa [hph] using hR0.rAuditedEq hNC
              rOpenedDeltaEq := by rw [hPh']; simpa [hph] using hR0.rOpenedDeltaEq
              rOpenedDEq := by rw [hPh']; simpa [hph] using hR0.rOpenedDEq
              rAlignZero := hR0.rAlignZero
              sentCoinRDom := fun p => by
                change (s1.simSentCoinR sender otId p).isSome = _; rw [hS1Fields.2.2.2.2.1]
                exact hR0.sentCoinRDom p
              trackDataMatch := fun _ h => by simp [hPh', SimRecvPhase.data?] at h
              noEscapeSend := hR0.noEscapeSend
              afterRotRecv := fun j hj k hk side _ => by
                rw [hSB]; change _ ∧ _ ∧ ((s1.simFOT sender _).getD _).senderMsgs.isSome = true
                rw [hS1Fields.2.2.2.2.2.2.1]
                exact hR0.afterRotRecv j hj k hk side (Or.inl (by simp [hph, SimRecvPhase.stage]))
              recvScratchHasSender :=
                ⟨fun j hj k hk side _ => by
                  change ((s1.simFOT sender _).getD _).senderMsgs.isSome = true
                  rw [hS1Fields.2.2.2.2.2.2.1]
                  exact (hR0.afterRotRecv j hj k hk side (Or.inl (by simp [hph,
                    SimRecvPhase.stage]))).2.2,
                 fun _ j hj k hk side => by
                  change ((s1.simFOT sender _).getD _).senderMsgs.isSome = true
                  rw [hS1Fields.2.2.2.2.2.2.1]
                  exact (hR0.afterRotRecv j hj k hk side (Or.inl (by simp [hph,
                    SimRecvPhase.stage]))).2.2⟩
              afterWaitCoinS := fun hC j hj k hk _ => by
                rw [hSB]
                exact hR0.afterWaitCoinS hC j hj k hk (Or.inl (by simp [hph, SimRecvPhase.stage]))
              corruptSendCoinTrack := fun hC p hp => by
                dsimp only [sideConsistent]; simp only [hSide]
                exact hR0.corruptSendCoinTrack hC p hp
              sFailedAnyWitness := fun hC hF => by
                dsimp only; simp only [hSide]; exact hR0.sFailedAnyWitness hC hF
              corruptSendAudPassed := fun hC p hp _ => by
                dsimp only; simp only [hSide]
                exact hR0.corruptSendAudPassed hC p hp (by simp [hph, SimRecvPhase.stage])
              corruptSendNoFailAfterAudit := fun hC _ _ =>
                hR0.corruptSendNoFailAfterAudit hC (by simp [hph,
                  SimRecvPhase.stage]) (by simp [hph])
              corruptSenderNoEarlySub := fun _ hSt =>
                by rw [hPh'] at hSt; simp [SimRecvPhase.stage] at hSt
              honestPairSync := fun _ _ hd => by simp [hPh', SimRecvPhase.data?] at hd
              rDeltaOpened := fun p hp => by
                dsimp only [decodePair]
                rw [hRBOp, Function.update_of_ne (hNeDelta _ _ _)]
                exact hR0.rDeltaOpened p hp
              rDBitOpened := fun _ _ hd => by simp [hPh', SimRecvPhase.data?] at hd
              noEarlyFinalOpen := fun _ _ _ _ _ hDisj => by
                rcases hDisj with hNe | ⟨hNC, hE0⟩
                · exact absurd hPh' (hNe slot0 slot1 d.slotOut)
                · have hE1 := ((hInv.senderSlot sender hNC otId hot).honestEOpenDom hr _ _
                    d.dBit slot0 h0 e0 he0).1
                  rw [hE0] at hE1; cases hE1
              rDeltaOpenDom := fun j hj k hk side v hv => by
                rw [hRBOp, Function.update_of_ne (hNeDelta j k side)] at hv
                exact hR0.rDeltaOpenDom j hj k hk side v hv
              rDOpenDom := fun sc hsc v hv => by
                rw [hRBOp,
                  Function.update_of_ne (dOpenList_ne_finalCheck hSlotOut e0 e1).symm] at hv
                exact hR0.rDOpenDom sc hsc v hv }
        · have hne' : s' ≠ sender ∨ ot' ≠ otId := (not_and_or.mp hEq).imp Ne.symm Ne.symm
          exact (hInv.recvSlot s' hr' ot' hot').of_other_open
            (hPhNe s' ot' hne')
            (by change s1.simRecvAnn s' ot' = _; rw [hS1Fields.2.2.2.1])
            (by change s1.simSender s' ot' = _; rw [hS1Fields.2.1])
            (by change s1.simSentCoinR s' ot' = _; rw [hS1Fields.2.2.2.2.1])
            (fun _ _ _ _ =>
              by change ((s1.simFOT s' _).getD _).senderMsgs = _; rw [hS1Fields.2.2.2.2.2.2.1])
            (hIdOTNe s' ot' hne') rfl
            (fun id hid => hIdExt (1 - s') id hid)
            (fun id hid => by
              by_cases hqr : s' = 1 - sender
              · rw [hqr]; exact hSimExtR id (by rwa [← hqr])
              · have hqs : s' = sender := by fin_cases sender <;> fin_cases s' <;> simp_all
                rw [hqs, hSB])
            (fun ids hSnd => by
              by_cases hqr : s' = 1 - sender
              · rw [hqr, hRBOp]
                exact Function.update_of_ne (isSenderList_ne_of_recvRange hFinRng hSnd) _ _
              · have hqs : s' = sender := by fin_cases sender <;> fin_cases s' <;> simp_all
                rw [hqs, hSB])
            (fun ids hRec => by
              by_cases hqr : 1 - s' = 1 - sender
              · have hsEq : s' = sender := by rw [← fin2_sub_self s', hqr, fin2_sub_self]
                subst hsEq
                have hne : ot' ≠ otId := hne'.resolve_left (not_not.mpr rfl)
                rw [hRBOp]
                exact Function.update_of_ne (isRecvList_ne_of_range hFinRng hRec hne.symm) _ _
              · have hqs : 1 - s' = sender := by fin_cases sender <;> fin_cases s' <;> simp_all
                rw [hqs, hSB])
            (fun off hlo hhi hb => by
              by_cases hqr : 1 - s' = 1 - sender
              · rw [hqr, hSimB] at hb; dsimp only at hb; split_ifs at hb
                · have hneOut : otBase (cap κ) κ ot' + off ≠ d.slotOut := by unfold otBase; omega
                  rw [Function.update_of_ne hneOut] at hb; rw [hqr]; exact hb
                · rw [hqr]; exact hb
              · have hqs : 1 - s' = sender := by fin_cases sender <;> fin_cases s' <;> simp_all
                rw [hqs, hSB] at hb; rw [hqs]; exact hb)
      corruptSenderIdle := fun s' hC ot' => by
        change s1.simSender s' ot' = _ ∧ s1.simSenderAnn s' ot' = _
        rw [hS1Fields.2.1, hS1Fields.2.2.1]; exact hInv.corruptSenderIdle s' hC ot'
      corruptRecvIdle := fun s' hC ot' => by
        have hne : s' ≠ sender := fun h => hr (h ▸ hC)
        rw [hPhNe s' ot' (Or.inl hne)]
        change _ ∧ s1.simRecvAnn s' ot' = _ ∧ ∀ p, s1.simSentCoinR s' ot' p = _
        rw [hS1Fields.2.2.2.1, hS1Fields.2.2.2.2.1]; exact hInv.corruptRecvIdle s' hC ot'
      outOfRangeIdle := fun s' ot' hge => by
        have hne : ot' ≠ otId := by omega
        rw [hPhNe s' ot' (Or.inr hne), hIdOTNe s' ot' (Or.inr hne)]
        change s1.simSender s' ot' = _ ∧ _ ∧ s1.simSenderAnn s' ot' = _ ∧
          s1.simRecvAnn s' ot' = _ ∧ _ ∧ ∀ p, s1.simSentCoinR s' ot' p = _
        rw [hS1Fields.2.1, hS1Fields.2.2.1, hS1Fields.2.2.2.1, hS1Fields.2.2.2.2.1]
        exact hInv.outOfRangeIdle s' ot' hge }

/-! ### Top-level `midMachine` step preservation for `recvStep` and `recvFinish` -/

/-- Support helper unpacking the `auditStep` sampling branch in `simHandleRecvStep`. -/
private theorem runWith_recvStep_auditStep {C : Finset (Fin 2)} {c κ : ℕ} {sender : Fin 2}
    {otId idx : ℕ} {d : SimRecvData} {cSVal a0Val a1Val : Bool} {s1 : ComOTSimState}
    {ideal : ComOTState} {rOut : ComOTNetR} {sim' : ComOTSimState} {ideal' : ComOTState}
    (hx : ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C) (do
      let cBit := cSVal ^^ d.cRBits idx
      let (j, k) := decodePair κ idx
      let (bAud, yAud) ← if sender ∈ C then
          let b := d.audBBits idx
          let st := (s1.simFOT sender ⟨otId, j, k, cBit⟩).getD {}
          let y := match st.senderMsgs with | some msgs => msgs.select b | none => false
          pure (b, y)
        else
          (do let b ← ProbOracleComp.sample unifBool; pure (b, if b then a1Val else a0Val))
      let s2 := (s1.openSlot (1 - sender) [bSlot c κ otId j k cBit] bAud).openSlot
        (1 - sender) [ySlot c κ otId j k cBit] yAud
      if yAud == (if bAud then a1Val else a0Val) then
        let d' : SimRecvData := { d with cSBits := Function.update d.cSBits idx cSVal }
        let next := if idx + 1 < numPairs κ then .auditStep d' (idx + 1) else .stage1Init d'
        return (.ack, s2.setRecv sender otId next)
      else do
        let _ ← queryNet (.inr (.abortOT sender otId (1 - sender)))
        return (.ack, s2.setRecv sender otId .aborted)) ideal).support) :
    let (j, k) := decodePair κ idx
    let cBit := cSVal ^^ d.cRBits idx
    ∃ bAud yAud : Bool,
      (sender ∈ C → bAud = d.audBBits idx ∧
        yAud = match ((s1.simFOT sender ⟨otId, j, k, cBit⟩).getD {}).senderMsgs with
          | some msgs => msgs.select bAud | none => false) ∧
      let s2 := (s1.openSlot (1 - sender) [bSlot c κ otId j k cBit] bAud).openSlot
        (1 - sender) [ySlot c κ otId j k cBit] yAud
      (yAud = (if bAud then a1Val else a0Val) ∧ ideal' = ideal ∧
        sim' = s2.setRecv sender otId
          (if idx + 1 < numPairs κ then
            .auditStep { d with cSBits := Function.update d.cSBits idx cSVal } (idx + 1)
           else .stage1Init { d with cSBits := Function.update d.cSBits idx cSVal })) ∨
      (ideal' = (ideal.stepBackdoor (.abortOT sender otId (1 - sender))).2 ∧
        sim' = s2.setRecv sender otId .aborted) := by
  dsimp only at hx ⊢
  have hContStep : ∀ bAud yAud, ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C)
      (let cBit := cSVal ^^ d.cRBits idx
       let j := (decodePair κ idx).1
       let k := (decodePair κ idx).2
       let s2 := (s1.openSlot (1 - sender) [bSlot c κ otId j k cBit] bAud).openSlot
         (1 - sender) [ySlot c κ otId j k cBit] yAud
       if yAud == (if bAud then a1Val else a0Val) then
         let d' : SimRecvData := { d with cSBits := Function.update d.cSBits idx cSVal }
         let next := if idx + 1 < numPairs κ then .auditStep d' (idx + 1) else .stage1Init d'
         return (.ack, s2.setRecv sender otId next)
       else do
         let _ ← queryNet (.inr (.abortOT sender otId (1 - sender)))
         return (.ack, s2.setRecv sender otId .aborted)) ideal).support →
      let s2 := (s1.openSlot (1 - sender)
        [bSlot c κ otId (decodePair κ idx).1 (decodePair κ idx).2 (cSVal ^^ d.cRBits idx)]
        bAud).openSlot (1 - sender)
        [ySlot c κ otId (decodePair κ idx).1 (decodePair κ idx).2 (cSVal ^^ d.cRBits idx)] yAud
      (yAud = (if bAud then a1Val else a0Val) ∧ ideal' = ideal ∧
        sim' = s2.setRecv sender otId
          (if idx + 1 < numPairs κ then
            .auditStep { d with cSBits := Function.update d.cSBits idx cSVal } (idx + 1)
           else .stage1Init { d with cSBits := Function.update d.cSBits idx cSVal })) ∨
      (ideal' = (ideal.stepBackdoor (.abortOT sender otId (1 - sender))).2 ∧
        sim' = s2.setRecv sender otId .aborted) := by
    intro bAud yAud hCont
    by_cases hM : (yAud == (if bAud then a1Val else a0Val)) = true
    · simp only [hM, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hCont
      rcases hCont with ⟨⟨_, rfl⟩, rfl⟩; exact Or.inl ⟨beq_iff_eq.mp hM, rfl, rfl⟩
    · simp only [hM, Bool.false_eq_true, ↓reduceIte] at hCont
      rw [ProbOracleComp.runWith_bind] at hCont; erw [ProbOracleComp.runWith_query] at hCont
      simp only [idealPureOracle, PMF.pure_bind, routedPure_inr, ProbOracleComp.runWith_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hCont
      rcases hCont with ⟨⟨_, rfl⟩, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
  by_cases hC : sender ∈ C
  · simp only [hC, ↓reduceIte] at hx
    erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind] at hx
    exact ⟨d.audBBits idx,
      match ((s1.simFOT sender ⟨otId, (decodePair κ idx).1, (decodePair κ idx).2,
          cSVal ^^ d.cRBits idx⟩).getD {}).senderMsgs with
        | some msgs => msgs.select (d.audBBits idx) | none => false,
      fun _ => ⟨rfl, rfl⟩, hContStep _ _ hx⟩
  · simp only [hC, ↓reduceIte] at hx
    erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample_bind] at hx
    rw [PMF.bind_bind, PMF.mem_support_bind_iff] at hx
    obtain ⟨bAud, _, hx2⟩ := hx
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind] at hx2
    exact ⟨bAud, if bAud then a1Val else a0Val, fun h => absurd h hC, hContStep _ _ hx2⟩

/-- Shared pure-abort branch helper for `simHandleRecvStep` and `simHandleRecvFinish`. -/
private theorem goodInv_recv_pureAbort {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {s1 sim' : ComOTSimState} {ideal ideal' : ComOTState} {track : MidTrack}
    {sender : Fin 2} {otId : ℕ} {rOut : ComOTNetR}
    (hInv1 : GoodInv C cap otCap κ s1 ideal track) (hr : (1 - sender) ∉ C) (hot : otId < otCap κ)
    (hNeI : s1.simRecv sender otId ≠ .idle)
    (hNeD : ∀ s0 s1' sl, s1.simRecv sender otId ≠ .done s0 s1' sl)
    (hNeA : s1.simRecv sender otId ≠ .aborted)
    (hx : ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C) (do
      let _ ← queryNet (.inr (.abortOT sender otId (1 - sender)))
      return (.ack, s1.setRecv sender otId .aborted)) ideal).support) :
    GoodInv C cap otCap κ sim' ideal' track := by
  rw [ProbOracleComp.runWith_bind] at hx; erw [ProbOracleComp.runWith_query] at hx
  simp only [idealPureOracle, PMF.pure_bind, routedPure_inr, ProbOracleComp.runWith_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
  rcases hx with ⟨⟨_, rfl⟩, rfl⟩
  exact goodInv_recv_abort hInv1 hr hot hNeI hNeD hNeA (by simp [ComOTSimState.setRecv])
    (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' .aborted hne)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ h => h) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)

/-- `midInv` is preserved under outer `recvStep` queries. -/
theorem midInv_step_recvStep (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (otId : ℕ) (s : (midMachine cap otCap κ C).State)
    (hs : midInv cap otCap κ C s)
    (y : RoutedNetR ComOTOutput ComOTFullNetR × (midMachine cap otCap κ C).State)
    (hy : y ∈ (Machine.closeEval (((midMachine cap otCap κ C).handle
      (.inr (.inr (.outer (.recvStep sender otId))))).run s)).support) :
    midInv cap otCap κ C y.2 := by
  refine midInv_outer_party_step (.recvStep sender otId) (1 - sender) s hs y hy
    (simHandleRecvStep C (cap κ) (otCap κ) κ sender otId) (fun _ => rfl)
    (fun _ _ hRC => ⟨by simp [shouldEscape, hRC], by simp [updateTrack, hRC]⟩)
    fun sim ideal track hs hRC _ sim' ideal' hx hEsc => ?_
  obtain ⟨s1, hs1Run, hInv1, hH1, hF1, _, _, _, hR1⟩ := runWith_simSyncOT_ext hs sender otId
  simp only [simHandleRecvStep, ProbOracleComp.runWith_bind, hs1Run, PMF.pure_bind] at hx
  have hNotIdleHot : s1.simRecv sender otId ≠ .idle → otId < otCap κ := fun hne => by
    by_contra hge
    rw [(hInv1.outOfRangeIdle sender otId (by omega)).2.1] at hne; exact hne rfl
  have hSamePh : ∀ ph, s1.simRecv sender otId = ph →
      (∀ d, ph ≠ .rotChoose d 0) → sim.simRecv sender otId = ph := fun ph h1 hne => by
    rcases hR1 with hEq | ⟨_, d0, hRC0⟩
    · rw [← hEq, h1]
    · rw [h1] at hRC0; exact absurd hRC0 (hne d0)
  have hTrNoop : (∀ d idx, sim.simRecv sender otId ≠ .coinSend d idx) →
      (∀ d idx, sim.simRecv sender otId ≠ .auditStep d idx) →
      (∀ d idx, sim.simRecv sender otId ≠ .stage1Delta d idx) →
      (∀ d j, sim.simRecv sender otId ≠ .stage2Z d j) →
      (∀ d, sim.simRecv sender otId ≠ .stage6OpenD d) →
      updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.recvStep sender otId)))
        sim sim' track = track := fun h1 h2 h3 h4 h5 => by
    cases h0 : sim.simRecv sender otId with
    | coinSend d idx => exact absurd h0 (h1 d idx)
    | auditStep d idx => exact absurd h0 (h2 d idx)
    | stage1Delta d idx => exact absurd h0 (h3 d idx)
    | stage2Z d j => exact absurd h0 (h4 d j)
    | stage6OpenD d => exact absurd h0 (h5 d)
    | _ => simp [updateTrack, updateTrackRecvStep, h0, MidTrack.set_self_eq]
  cases hph1 : s1.simRecv sender otId with
  | idle | stage6Finish _ | done _ _ _ | aborted =>
    simp only [hph1, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hx
    rcases hx with ⟨⟨_, rfl⟩, rfl⟩
    rw [hTrNoop (fun _ _ h0 => by rcases hR1 with hE | ⟨hI, _⟩ <;> simp_all)
      (fun _ _ h0 => by rcases hR1 with hE | ⟨hI, _⟩ <;> simp_all)
      (fun _ _ h0 => by rcases hR1 with hE | ⟨hI, _⟩ <;> simp_all)
      (fun _ _ h0 => by rcases hR1 with hE | ⟨hI, _⟩ <;> simp_all)
      (fun _ h0 => by rcases hR1 with hE | ⟨hI, _⟩ <;> simp_all)]
    exact hInv1
  | rotChoose d idx =>
    have hot := hNotIdleHot (by simp [hph1])
    simp only [hph1, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hx
    rcases hx with ⟨⟨_, rfl⟩, rfl⟩
    rw [hTrNoop (fun _ _ h0 => by rcases hR1 with hE | ⟨hI, _⟩ <;> simp_all)
      (fun _ _ h0 => by rcases hR1 with hE | ⟨hI, _⟩ <;> simp_all)
      (fun _ _ h0 => by rcases hR1 with hE | ⟨hI, _⟩ <;> simp_all)
      (fun _ _ h0 => by rcases hR1 with hE | ⟨hI, _⟩ <;> simp_all)
      (fun _ h0 => by rcases hR1 with hE | ⟨hI, _⟩ <;> simp_all)]
    exact goodInv_recvStep_rotChoose hInv1 hRC hot hph1
  | rotRecv d idx =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    rw [hTrNoop (by simp [hph0]) (by simp [hph0]) (by simp [hph0]) (by simp [hph0])
      (by simp [hph0])]
    simp only [hph1] at hx
    let rc := decodeRot κ idx
    let sBank := s1.simHCom.hcom.bank sender
    let st := (s1.simFOT sender ⟨otId, rc.block, rc.idx, rc.side⟩).getD {}
    by_cases hAb : ((!sBank.comDelivered (a0Slot (cap κ) κ otId rc.block rc.idx rc.side) &&
        sBank.aborted) ||
        (!sBank.comDelivered (a1Slot (cap κ) κ otId rc.block rc.idx rc.side) &&
        sBank.aborted) || st.aborted) = true
    · dsimp only [rc, sBank, st] at hAb; simp only [hAb, ↓reduceIte] at hx
      exact goodInv_recv_pureAbort hInv1 hRC hot (by simp [hph1]) (fun _ _ _ =>
        by simp [hph1])
        (by simp [hph1]) hx
    · dsimp only [rc, sBank, st] at hAb; simp only [hAb, Bool.false_eq_true, ↓reduceIte] at hx
      by_cases hOk : (sBank.comDelivered (a0Slot (cap κ) κ otId rc.block rc.idx rc.side) &&
          sBank.comDelivered (a1Slot (cap κ) κ otId rc.block rc.idx rc.side) &&
          st.delivered && st.senderMsgs.isSome && st.receiverChoice.isSome) = true
      · dsimp only [rc, sBank, st] at hOk
        simp only [hOk, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        simp only [Bool.and_eq_true] at hOk
        exact goodInv_recvStep_rotRecv hInv1 hRC hot hph1 hOk.1.1.1.1 hOk.1.1.1.2 hOk.1.2
      · dsimp only [rc, sBank, st] at hOk
        simp only [hOk, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact hInv1
  | waitCoinS d idx =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    rw [hTrNoop (by simp [hph0]) (by simp [hph0]) (by simp [hph0]) (by simp [hph0])
      (by simp [hph0])]
    simp only [hph1] at hx
    let scs := cSSlot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2
    let sBank := s1.simHCom.hcom.bank sender
    by_cases hAb : (!sBank.comDelivered scs && sBank.aborted) = true
    · dsimp only [scs, sBank] at hAb; simp only [hAb, ↓reduceIte] at hx
      exact goodInv_recv_pureAbort hInv1 hRC hot (by simp [hph1]) (fun _ _ _ =>
        by simp [hph1])
        (by simp [hph1]) hx
    · dsimp only [scs, sBank] at hAb; simp only [hAb, Bool.false_eq_true, ↓reduceIte] at hx
      by_cases hOk : sBank.comDelivered scs = true
      · dsimp only [scs, sBank] at hOk
        simp only [hOk, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        exact goodInv_recvStep_waitCoinS hInv1 hRC hot hph1 hOk
      · dsimp only [scs, sBank] at hOk
        simp only [hOk, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact hInv1
  | coinSend d idx =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    simp only [hph1] at hx
    rw [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hx
    obtain ⟨cR, _, hx2⟩ := hx
    have hbAud : ∃ bAud : Bool, ideal' = ideal ∧
        sim' = (s1.setCoinR sender otId idx cR).setRecv sender otId
          (if idx + 1 < numPairs κ then
            .coinSend { d with cRBits := Function.update d.cRBits idx cR
                               audBBits := Function.update d.audBBits idx bAud } (idx + 1)
           else
            .auditStep { d with cRBits := Function.update d.cRBits idx cR
                                audBBits := Function.update d.audBBits idx bAud } 0) := by
      by_cases hS : sender ∈ C
      · simp only [hS, ↓reduceIte] at hx2
        rw [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hx2
        obtain ⟨bAud, _, hx3⟩ := hx2
        simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hx3
        rcases hx3 with ⟨⟨_, rfl⟩, rfl⟩; exact ⟨bAud, rfl, rfl⟩
      · simp only [hS, ↓reduceIte] at hx2
        erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind] at hx2
        simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hx2
        rcases hx2 with ⟨⟨_, rfl⟩, rfl⟩; exact ⟨false, rfl, rfl⟩
    obtain ⟨bAud, rfl, rfl⟩ := hbAud
    let d' : SimRecvData :=
      { d with cRBits := Function.update d.cRBits idx cR
               audBBits := Function.update d.audBBits idx bAud }
    have hTrEq : updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.recvStep sender otId)))
        sim ((s1.setCoinR sender otId idx cR).setRecv sender otId
          (if idx + 1 < numPairs κ then .coinSend d' (idx + 1) else .auditStep d' 0))
        track = track.set sender otId
          (updateTrackRecvStep C (cap κ) κ sender otId s1
            ((s1.setCoinR sender otId idx cR).setRecv sender otId
              (if idx + 1 < numPairs κ then .coinSend d' (idx + 1) else .auditStep d' 0))
            (track sender otId)) := by
      simp only [updateTrack, hRC, not_false_eq_true, hot, and_self, ↓reduceIte,
        updateTrackRecvStep, hph0, hph1, sideConsistent, sideDisagree, hH1, hF1]; rfl
    rw [hTrEq]; rw [hTrEq] at hEsc
    refine goodInv_recvStep_coinSend hInv1 hRC hot cR bAud hph1 fun hS => ?_
    simpa [shouldEscape, hS, hRC, hot, hph0, MidTrack.set] using hEsc
  | auditStep d idx =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    simp only [hph1] at hx
    let j := (decodePair κ idx).1; let k := (decodePair κ idx).2
    let lcs := [cSSlot (cap κ) κ otId j k]
    let sBank := s1.simHCom.hcom.bank sender
    by_cases hAb1 : (!sBank.openDelivered lcs && sBank.aborted) = true
    · dsimp only [lcs, j, k, sBank] at hAb1; simp only [hAb1, ↓reduceIte] at hx
      have hG := goodInv_recv_pureAbort hInv1 hRC hot (by simp [hph1])
        (fun _ _ _ => by simp [hph1]) (by simp [hph1]) hx
      have hPhA : sim'.simRecv sender otId = .aborted := by
        rw [ProbOracleComp.runWith_bind] at hx; erw [ProbOracleComp.runWith_query] at hx
        simp only [idealPureOracle, PMF.pure_bind, routedPure_inr,
          ProbOracleComp.runWith_pure,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩; simp [ComOTSimState.setRecv]
      simpa [updateTrack, hRC, hot, updateTrackRecvStep, hph0, hPhA, MidTrack.set_self_eq]
        using hG
    · dsimp only [lcs, j, k, sBank] at hAb1
      simp only [hAb1, Bool.false_eq_true, ↓reduceIte] at hx
      by_cases hDel1 : sBank.openDelivered lcs = true
      · dsimp only [lcs, j, k, sBank] at hDel1; simp only [hDel1, ↓reduceIte] at hx
        cases hcs : sBank.opened lcs with
        | none =>
          dsimp only [lcs, j, k, sBank] at hcs
          simp only [hcs, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hx
          rcases hx with ⟨⟨_, rfl⟩, rfl⟩
          simpa [updateTrack, hRC, hot, updateTrackRecvStep, hph0, hph1,
            MidTrack.set_self_eq] using hInv1
        | some cSVal =>
          dsimp only [lcs, j, k, sBank] at hcs; simp only [hcs] at hx
          let cBit := cSVal ^^ d.cRBits idx
          let la0 := [a0Slot (cap κ) κ otId j k cBit]
          let la1 := [a1Slot (cap κ) κ otId j k cBit]
          by_cases hAb2 : ((!sBank.openDelivered la0 && sBank.aborted) ||
              (!sBank.openDelivered la1 && sBank.aborted)) = true
          · dsimp only [la0, la1, cBit, j, k, sBank] at hAb2
            simp only [hAb2, ↓reduceIte] at hx
            have hG := goodInv_recv_pureAbort hInv1 hRC hot (by simp [hph1])
              (fun _ _ _ => by simp [hph1]) (by simp [hph1]) hx
            have hPhA : sim'.simRecv sender otId = .aborted := by
              rw [ProbOracleComp.runWith_bind] at hx; erw [ProbOracleComp.runWith_query] at hx
              simp only [idealPureOracle, PMF.pure_bind, routedPure_inr,
                ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
              rcases hx with ⟨⟨_, rfl⟩, rfl⟩; simp [ComOTSimState.setRecv]
            simpa [updateTrack, hRC, hot, updateTrackRecvStep, hph0, hPhA,
              MidTrack.set_self_eq] using hG
          · dsimp only [la0, la1, cBit, j, k, sBank] at hAb2
            simp only [hAb2, Bool.false_eq_true, ↓reduceIte] at hx
            by_cases hDel2 : (sBank.openDelivered la0 && sBank.openDelivered la1) = true
            · dsimp only [la0, la1, cBit, j, k, sBank] at hDel2
              simp only [hDel2, ↓reduceIte] at hx
              cases ha0 : sBank.opened la0 with
              | none =>
                dsimp only [la0, cBit, j, k, sBank] at ha0
                simp only [ha0, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
                  Prod.mk.injEq] at hx
                rcases hx with ⟨⟨_, rfl⟩, rfl⟩
                simpa [updateTrack, hRC, hot, updateTrackRecvStep, hph0, hph1,
                  MidTrack.set_self_eq] using hInv1
              | some a0Val =>
                dsimp only [la0, cBit, j, k, sBank] at ha0; simp only [ha0] at hx
                cases ha1 : sBank.opened la1 with
                | none =>
                  dsimp only [la1, cBit, j, k, sBank] at ha1
                  simp only [ha1, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
                    Prod.mk.injEq] at hx
                  rcases hx with ⟨⟨_, rfl⟩, rfl⟩
                  simpa [updateTrack, hRC, hot, updateTrackRecvStep, hph0, hph1,
                    MidTrack.set_self_eq] using hInv1
                | some a1Val =>
                  dsimp only [la1, cBit, j, k, sBank] at ha1; simp only [ha1] at hx
                  obtain ⟨bAud, yAud, hInfo, hCase⟩ := runWith_recvStep_auditStep hx
                  rcases hCase with ⟨hMatch, rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · let s2 := (s1.openSlot (1 - sender) [bSlot (cap κ) κ otId j k cBit]
                        bAud).openSlot (1 - sender) [ySlot (cap κ) κ otId j k cBit] yAud
                    let d' : SimRecvData :=
                      { d with cSBits := Function.update d.cSBits idx cSVal }
                    let simNext := s2.setRecv sender otId
                      (if idx + 1 < numPairs κ then .auditStep d' (idx + 1)
                       else .stage1Init d')
                    have hTrEq : updateTrack C (cap κ) (otCap κ) κ
                        (.inr (.outer (.recvStep sender otId))) sim simNext track =
                        track.set sender otId
                          (updateTrackRecvStep C (cap κ) κ sender otId s1 simNext
                            (track sender otId)) := by
                      simp only [updateTrack, hRC, not_false_eq_true, hot, and_self,
                        ↓reduceIte, updateTrackRecvStep, hph0, hph1, hH1]
                    change GoodInv C cap otCap κ simNext ideal' _
                    rw [hTrEq]
                    exact goodInv_recvStep_auditStep hInv1 hRC hot hph1 hcs ha0 ha1 hInfo
                      hMatch
                  · have hidx : idx < numPairs κ := by
                      simpa [hph1] using (hInv1.recvSlot sender hRC otId hot).idxBounds
                    have hdec := decodePair_lt hidx
                    let s2 := (s1.openSlot (1 - sender) [bSlot (cap κ) κ otId j k cBit]
                      bAud).openSlot (1 - sender) [ySlot (cap κ) κ otId j k cBit] yAud
                    have hRng : ∀ l, (l = [bSlot (cap κ) κ otId j k cBit] ∨
                        l = [ySlot (cap κ) κ otId j k cBit]) → ∀ x ∈ l,
                        x < cap κ ∨ (otBase (cap κ) κ otId + 5 * numPairs κ ≤ x ∧
                          x < otBase (cap κ) κ otId + comOTStride κ) := fun l hl x hx => by
                      have hrLt : rotIdx κ j k cBit < 2 * numPairs κ := by
                        simpa [numRots] using rotIdx_lt hdec.1 hdec.2 cBit
                      rcases hl with rfl | rfl <;>
                        (simp only [List.mem_singleton] at hx; subst hx)
                      · exact Or.inr ⟨by unfold bSlot; omega,
                          by unfold bSlot comOTStride; omega⟩
                      · exact Or.inr ⟨by unfold ySlot; omega,
                          by unfold ySlot comOTStride; omega⟩
                    let op' := Function.update (Function.update
                      (s1.simHCom.hcom.bank (1 - sender)).opened
                      [bSlot (cap κ) κ otId j k cBit] (some bAud))
                      [ySlot (cap κ) κ otId j k cBit] (some yAud)
                    have hG := goodInv_recv_abort hInv1 hRC hot (by simp [hph1])
                      (fun _ _ _ => by simp [hph1]) (by simp [hph1])
                      (op' := op') (sim' := s2.setRecv sender otId .aborted)
                      (by simp [ComOTSimState.setRecv])
                      (fun s' ot' hne => setRecv_ne s2 sender s' otId ot' .aborted hne)
                      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                      (by simp [s2, op', ComOTSimState.setRecv, ComOTSimState.openSlot,
                        ComOTSimState.setBank])
                      (fun q hq => by
                        simp [s2, ComOTSimState.setRecv, ComOTSimState.openSlot,
                          ComOTSimState.setBank, Function.update_of_ne hq])
                      (fun l hl => by
                        dsimp only [op']
                        rw [Function.update_of_ne (allUser_ne_of_exists_ge hl
                              ⟨_, List.mem_singleton_self _, by unfold ySlot otBase; omega⟩),
                          Function.update_of_ne (allUser_ne_of_exists_ge hl
                              ⟨_, List.mem_singleton_self _, by unfold bSlot otBase; omega⟩)])
                      (fun l hl => by
                        dsimp only [op']
                        by_cases h1 : l = [ySlot (cap κ) κ otId j k cBit]
                        · simp [h1]
                        · rw [Function.update_of_ne h1]
                          by_cases h0 : l = [bSlot (cap κ) κ otId j k cBit]
                          · simp [h0]
                          · rw [Function.update_of_ne h0]; exact hl)
                      (fun l hl => by
                        dsimp only [op']
                        rw [Function.update_of_ne (fun h => hl (by simp [h])),
                          Function.update_of_ne (fun h => hl (by simp [h]))])
                      (fun ot' hne l hRec => by
                        dsimp only [op']
                        rw [Function.update_of_ne (isRecvList_ne_of_range
                              (hRng _ (Or.inr rfl)) hRec hne.symm),
                          Function.update_of_ne (isRecvList_ne_of_range
                              (hRng _ (Or.inl rfl)) hRec hne.symm)])
                      (fun ot' l hSnd => by
                        dsimp only [op']
                        rw [Function.update_of_ne (isSenderList_ne_of_recvRange
                              (hRng _ (Or.inr rfl)) hSnd),
                          Function.update_of_ne (isSenderList_ne_of_recvRange
                              (hRng _ (Or.inl rfl)) hSnd)])
                    simpa [updateTrack, hRC, hot, updateTrackRecvStep, hph0,
                      ComOTSimState.setRecv, MidTrack.set_self_eq, s2] using hG
            · dsimp only [la0, la1, cBit, j, k, sBank] at hDel2
              simp only [hDel2, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
              rcases hx with ⟨⟨_, rfl⟩, rfl⟩
              simpa [updateTrack, hRC, hot, updateTrackRecvStep, hph0, hph1,
                MidTrack.set_self_eq] using hInv1
      · dsimp only [lcs, j, k, sBank] at hDel1
        simp only [hDel1, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        simpa [updateTrack, hRC, hot, updateTrackRecvStep, hph0, hph1,
          MidTrack.set_self_eq] using hInv1
  | stage1Init d =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    rw [hTrNoop (by simp [hph0]) (by simp [hph0]) (by simp [hph0]) (by simp [hph0])
      (by simp [hph0])]
    simp only [hph1, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hx
    rcases hx with ⟨⟨_, rfl⟩, rfl⟩
    exact goodInv_recvStep_stage1Init hInv1 hRC hot hph1
  | stage1Delta d idx =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    simp only [hph1] at hx
    rw [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hx
    obtain ⟨deltaVal, _, hx2⟩ := hx
    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx2
    rcases hx2 with ⟨⟨_, rfl⟩, rfl⟩
    simp only [updateTrack, hRC, not_false_eq_true, hot, and_self, ↓reduceIte,
      updateTrackRecvStep, hph0, ComOTSimState.setRecv, ComOTSimState.openSlot,
      ComOTSimState.setBank, Function.update_self, Option.getD_some]
    exact goodInv_recvStep_stage1Delta hInv1 hRC hot deltaVal hph1
  | stage2Z d j =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    simp only [hph1] at hx
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hx
      rcases hx with ⟨⟨_, rfl⟩, rfl⟩
      have hTrEq : ∀ sim', updateTrack C (cap κ) (otCap κ) κ
          (.inr (.outer (.recvStep sender otId))) sim sim' track =
          track.set sender otId (track sender otId) := fun _ => by
        simp [updateTrack, hRC, hot, updateTrackRecvStep, hph0, hj0]
      rw [hTrEq]
      simpa [hj0] using goodInv_recvStep_stage2Z hInv1 hRC hot false false hph1
        (fun _ => ⟨rfl, rfl⟩) (fun h => by omega)
    · simp only [hj0, ↓reduceIte] at hx
      let surv := survSide κ d.cSBits d.cRBits
      let delta := fun j' k' => d.deltaBits (pairIdx κ j' k')
      let l0 := alignList (cap κ) κ otId surv delta false j
      let l1 := alignList (cap κ) κ otId surv delta true j
      let sBank := s1.simHCom.hcom.bank sender
      by_cases hAb : ((!sBank.openDelivered l0 && sBank.aborted) ||
          (!sBank.openDelivered l1 && sBank.aborted)) = true
      · dsimp only [l0, l1, surv, delta, sBank] at hAb; simp only [hAb, ↓reduceIte] at hx
        have hG := goodInv_recv_pureAbort hInv1 hRC hot (by simp [hph1])
          (fun _ _ _ => by simp [hph1]) (by simp [hph1]) hx
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hAb
        rcases hAb with ⟨h1, _⟩ | ⟨h2, _⟩
        · simpa [updateTrack, hRC, hot, updateTrackRecvStep, hph0, hj0, ← hH1, h1,
            MidTrack.set_self_eq] using hG
        · simpa [updateTrack, hRC, hot, updateTrackRecvStep, hph0, hj0, ← hH1, h2,
            MidTrack.set_self_eq] using hG
      · dsimp only [l0, l1, surv, delta, sBank] at hAb
        simp only [hAb, Bool.false_eq_true, ↓reduceIte] at hx
        by_cases hDel : (sBank.openDelivered l0 && sBank.openDelivered l1) = true
        · dsimp only [l0, l1, surv, delta, sBank] at hDel; simp only [hDel, ↓reduceIte] at hx
          cases hd0 : sBank.opened l0 with
          | none =>
            dsimp only [l0, surv, delta, sBank] at hd0
            simp only [hd0, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
              Prod.mk.injEq] at hx
            rcases hx with ⟨⟨_, rfl⟩, rfl⟩
            simpa [updateTrack, hRC, hot, updateTrackRecvStep, hph0, hj0, ← hH1, hDel, hd0,
              MidTrack.set_self_eq] using hInv1
          | some d0 =>
            dsimp only [l0, surv, delta, sBank] at hd0; simp only [hd0] at hx
            cases hd1 : sBank.opened l1 with
            | none =>
              dsimp only [l1, surv, delta, sBank] at hd1
              simp only [hd1, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
                Prod.mk.injEq] at hx
              rcases hx with ⟨⟨_, rfl⟩, rfl⟩
              simpa [updateTrack, hRC, hot, updateTrackRecvStep, hph0, hj0, ← hH1, hDel, hd0,
                hd1, MidTrack.set_self_eq] using hInv1
            | some d1 =>
              dsimp only [l1, surv, delta, sBank] at hd1
              simp only [hd1, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
                Prod.mk.injEq] at hx
              rcases hx with ⟨⟨_, rfl⟩, rfl⟩
              simp only [updateTrack, hRC, not_false_eq_true, hot, and_self, ↓reduceIte,
                updateTrackRecvStep, hph0, hj0, ← hH1, hDel, hd0, hd1]
              simpa [hj0] using goodInv_recvStep_stage2Z hInv1 hRC hot d0 d1 hph1
                (fun h => absurd h hj0) (fun _ => ⟨hd0, hd1⟩)
        · dsimp only [l0, l1, surv, delta, sBank] at hDel
          simp only [hDel, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
          rcases hx with ⟨⟨_, rfl⟩, rfl⟩
          simpa [updateTrack, hRC, hot, updateTrackRecvStep, hph0, hj0, ← hH1, hDel,
            MidTrack.set_self_eq] using hInv1
  | stage2Circ d g =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    have hg : g < (majCircuit κ).gates.length := by
      simpa [hph1] using (hInv1.recvSlot sender hRC otId hot).idxBounds
    rw [hTrNoop (by simp [hph0]) (by simp [hph0]) (by simp [hph0]) (by simp [hph0])
      (by simp [hph0])]
    simp only [hph1, List.getElem?_eq_getElem hg, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
    rcases hx with ⟨⟨_, rfl⟩, rfl⟩
    exact goodInv_recvStep_stage2Circ hInv1 hRC hot hph1 hg
  | stage6OpenD d =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    simp only [hph1] at hx
    rw [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hx
    obtain ⟨dBit, _, hx2⟩ := hx
    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx2
    rcases hx2 with ⟨⟨_, rfl⟩, rfl⟩
    simp only [updateTrack, hRC, not_false_eq_true, hot, and_self, ↓reduceIte,
      updateTrackRecvStep, hph0, ComOTSimState.setRecv, ComOTSimState.openSlot,
      ComOTSimState.setBank, Function.update_self, Option.getD_some]
    exact goodInv_recvStep_stage6OpenD hInv1 hRC hot dBit hph1

/-- `midInv` is preserved under outer `recvFinish` queries. -/
theorem midInv_step_recvFinish (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (otId slot0 slot1 : ℕ) (s : (midMachine cap otCap κ C).State)
    (hs : midInv cap otCap κ C s)
    (y : RoutedNetR ComOTOutput ComOTFullNetR × (midMachine cap otCap κ C).State)
    (hy : y ∈ (Machine.closeEval (((midMachine cap otCap κ C).handle
      (.inr (.inr (.outer (.recvFinish sender otId slot0 slot1))))).run s)).support) :
    midInv cap otCap κ C y.2 := by
  refine midInv_outer_party_step (.recvFinish sender otId slot0 slot1) (1 - sender) s hs y hy
    (simHandleRecvFinish C (cap κ) (otCap κ) κ sender otId slot0 slot1) (fun _ => rfl)
    (fun _ _ _ => ⟨rfl, rfl⟩) fun sim ideal track hs hRC _ sim' ideal' hx _ => ?_
  obtain ⟨s1, hs1Run, hInv1, _, _, _, _, _, _⟩ := runWith_simSyncOT_ext hs sender otId
  simp only [simHandleRecvFinish, ProbOracleComp.runWith_bind, hs1Run, PMF.pure_bind] at hx
  dsimp only [updateTrack]
  cases hph1 : s1.simRecv sender otId with
  | stage6Finish d =>
    have hot : otId < otCap κ := by
      by_contra hge
      rw [(hInv1.outOfRangeIdle sender otId (by omega)).2.1] at hph1; cases hph1
    simp only [hph1] at hx
    let sBank := s1.simHCom.hcom.bank sender
    let surv0 := survSide κ d.cSBits d.cRBits 0
    let delta0 := fun k => d.deltaBits (pairIdx κ 0 k)
    let le0 := eOpenList (cap κ) κ otId surv0 delta0 d.dBit slot0
    let le1 := eOpenList (cap κ) κ otId surv0 delta0 (!d.dBit) slot1
    by_cases hCond : (decide (slot0 < cap κ) && decide (slot1 < cap κ) &&
        (if sender ∈ C then true else
          s1.simSenderAnn sender otId == some ⟨slot0, slot1, d.slotOut⟩)) = true
    · simp only [hCond, ↓reduceIte] at hx
      by_cases hAb : ((!sBank.comDelivered slot0 && sBank.aborted) ||
          (!sBank.comDelivered slot1 && sBank.aborted) ||
          (!sBank.openDelivered le0 && sBank.aborted) ||
          (!sBank.openDelivered le1 && sBank.aborted)) = true
      · dsimp only [le0, le1, surv0, delta0, sBank] at hAb; simp only [hAb, ↓reduceIte] at hx
        exact goodInv_recv_pureAbort hInv1 hRC hot (by simp [hph1])
          (fun _ _ _ => by simp [hph1]) (by simp [hph1]) hx
      · dsimp only [le0, le1, surv0, delta0, sBank] at hAb
        simp only [hAb, Bool.false_eq_true, ↓reduceIte] at hx
        by_cases hDel : (sBank.comDelivered slot0 && sBank.comDelivered slot1 &&
            sBank.openDelivered le0 && sBank.openDelivered le1) = true
        · dsimp only [le0, le1, surv0, delta0, sBank] at hDel
          simp only [hDel, ↓reduceIte] at hx
          cases he0 : sBank.opened le0 with
          | none =>
            dsimp only [le0, surv0, delta0, sBank] at he0
            simp only [he0, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
              Prod.mk.injEq] at hx
            rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact hInv1
          | some e0 =>
            dsimp only [le0, surv0, delta0, sBank] at he0; simp only [he0] at hx
            cases he1 : sBank.opened le1 with
            | none =>
              dsimp only [le1, surv0, delta0, sBank] at he1
              simp only [he1, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
                Prod.mk.injEq] at hx
              rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact hInv1
            | some e1 =>
              dsimp only [le1, surv0, delta0, sBank] at he1; simp only [he1] at hx
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond hDel
              have hAuth : sender ∉ C → s1.simSenderAnn sender otId = some ⟨slot0, slot1,
                  d.slotOut⟩ :=
                fun hNC => by simpa [hNC] using hCond.2
              have hCommit := runWith_recvFinish_commit hInv1 hRC hot hCond.1.1 hCond.1.2
                hph1 hAuth hDel.1.1.1 hDel.1.1.2
              have hAssoc : ProbOracleComp.runWith (idealPureOracle C) (do
                  let _ ← if sender ∈ C then
                      queryNet (.inl (sender, .comOTSend otId slot0 slot1 d.slotOut))
                    else pure (.inl none)
                  let _ ← queryNet (.inr (.deliverRecvOT sender otId))
                  let rMatch ← queryNet (.inr (.commitOutOT sender otId))
                  let ok := match rMatch with | .inr (.outMatch (some b)) => b | _ => true
                  let s2 := if ((s1.simHCom.hcom.bank (1 - sender)).bits d.slotOut).isNone then
                      s1.commitSlot (1 - sender) d.slotOut false else s1
                  let s3 := s2.openSlot (1 - sender)
                    (finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1)
                    (if ok then e0 else !e0)
                  return (ComOTNetR.ack,
                    s3.setRecv sender otId (.done slot0 slot1 d.slotOut))) ideal =
                (ProbOracleComp.runWith (idealPureOracle C) (do
                  let _ ← if sender ∈ C then
                      queryNet (.inl (sender, .comOTSend otId slot0 slot1 d.slotOut))
                    else pure (.inl none)
                  let _ ← queryNet (.inr (.deliverRecvOT sender otId))
                  let rMatch ← queryNet (.inr (.commitOutOT sender otId))
                  pure (match rMatch with | .inr (.outMatch (some b)) => b | _ => true))
                  ideal).map fun (ok, id') =>
                    let s2 :=
                        if ((s1.simHCom.hcom.bank (1 - sender)).bits d.slotOut).isNone then
                        s1.commitSlot (1 - sender) d.slotOut false else s1
                    let s3 := s2.openSlot (1 - sender)
                      (finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1)
                      (if ok then e0 else !e0)
                    ((ComOTNetR.ack, s3.setRecv sender otId (.done slot0 slot1 d.slotOut)),
                      id') := by
                by_cases hSC : sender ∈ C <;>
                  simp only [hSC, ↓reduceIte, ProbOracleComp.runWith_bind,
                    ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_bind, PMF.pure_map]
              erw [hAssoc, hCommit, PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
              rcases hx with ⟨⟨_, rfl⟩, rfl⟩
              refine goodInv_recvFinish_step
                (z := if ((ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotC).getD false then
                    ((ideal.hcomAnd.hcom.bank sender).bits slot1).getD false
                  else ((ideal.hcomAnd.hcom.bank sender).bits slot0).getD false)
                hInv1 hRC hot hCond.1.1 hCond.1.2 hph1 hAuth
                hDel.1.1.1 hDel.1.1.2 he0 ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · cases (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut <;>
                  simp [ComOTState.setOT, hInv1.otCapEq]
              · cases (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut <;> rfl
              · cases (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut <;>
                  simp [ComOTState.setOT, Function.update_of_ne (show sender ≠ 1 - sender by omega)]
              · cases (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut <;>
                  simp [ComOTState.setOT]
              · cases (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut <;>
                  simp [ComOTState.setOT]
              · intro s2 ot2 hne
                cases (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut <;>
                  exact setOT_ne ideal sender s2 otId ot2 _ hne
              · intro hOk
                cases hB : (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut with
                | none => simp [ComOTState.setOT]
                | some b' =>
                  simp only [hB, decide_eq_true_eq] at hOk
                  simp [ComOTState.setOT, hB, hOk]
        · dsimp only [le0, le1, surv0, delta0, sBank] at hDel
          simp only [hDel, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
          rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact hInv1
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
      rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact hInv1
  | _ =>
    simp only [hph1, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hx
    rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact hInv1

/-! ### Master inductive invariant theorem `midInv_step` -/

/-- **Master inductive invariant of `midMachine`:** `midInv` is preserved across every transition
of `midMachine cap otCap κ C`. -/
theorem midInv_step (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × ComOTInput) ⊕ RoutedNetQ 2 ComOTInput ComOTFullNetQ)
    (s : (midMachine cap otCap κ C).State) (hs : midInv cap otCap κ C s)
    (y : execSpec 2 ComOTInput ComOTOutput
        (RoutedNetQ 2 ComOTInput ComOTFullNetQ) (RoutedNetR ComOTOutput ComOTFullNetR) q ×
      (midMachine cap otCap κ C).State)
    (hy : y ∈ (Machine.closeEval (((midMachine cap otCap κ C).handle q).run s)).support) :
    midInv cap otCap κ C y.2 := by
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨j, sq⟩))
  · exact midInv_step_nonOuter cap otCap κ C (.inl (i, x)) (fun _ h => by cases h) s hs y hy
  · exact midInv_step_nonOuter cap otCap κ C (.inr (.inl (i, x))) (fun _ h => by cases h) s hs y hy
  · rcases nq with ⟨sender, otId⟩ | ⟨sender, otId, bit⟩ | ⟨sender, otId, slotC⟩ |
        ⟨sender, otId⟩ | ⟨sender, otId, slot0, slot1⟩
    · exact midInv_step_senderStep cap otCap κ C sender otId s hs y hy
    · exact midInv_step_deliverCoinR cap otCap κ C sender otId bit s hs y hy
    · exact midInv_step_deliverD cap otCap κ C sender otId slotC s hs y hy
    · exact midInv_step_recvStep cap otCap κ C sender otId s hs y hy
    · exact midInv_step_recvFinish cap otCap κ C sender otId slot0 slot1 s hs y hy
  · exact midInv_step_nonOuter cap otCap κ C (.inr (.inr (.sub j sq)))
      (fun _ h => by cases h) s hs y hy

end Cslib.Crypto.Protocols.UC
