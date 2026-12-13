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
`comOTMidMachine cap otCap κ C`:

* `runWith_recvFinish_commit`: exact deterministic evaluation of `simHandleRecvFinish`'s
  ideal-functionality sequence (`comOTSend` if `sender ∈ C`, `deliverRecvOT`, `commitOutOT`),
  reused directly by Hop 1.
* `goodInv_recvFinish_step`: preserves `GoodInv` across honest-receiver completion, including the
  honest-honest `waitFinalMatch` deduction (`honestEOpenDom` + `rDeltaOpenDom` + `rDOpenDom`).
* `midInv_step_recvStep` and `midInv_step_recvFinish`: top-level `comOTMidMachine` step preservation
  for `recvStep` and `recvFinish`.
* `midInv_step`: master inductive invariant theorem covering every query of `comOTMidMachine`.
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
      simp only [hs, ↓reduceIte]
      erw [ProbOracleComp.runWith_query]
      simp [idealPureOracle, routedPure, hs, ComOTState.stepInput, hInv.otCapEq, hot, hCapS, h0, h1,
        hRVal.2.1, hSNone, hb0, hb1, idA]
    · obtain ⟨hSSub, _, _, _, hb0,
        hb1⟩ := (hInv.senderSlot sender hs otId hot).annMatch _ (hAuth hs)
      refine ⟨ideal, ?_, rfl, hInv.otCapEq, by
          cases h : ideal.otSlots sender otId
          simp_all,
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
      cases ideal
      cases idA
      simp only [ideal1, ComOTState.setOT, ComOTState.mk.injEq] at hAHCom hACap hASelf hANe ⊢
      refine ⟨hAHCom, hACap.trans hInv.otCapEq.symm, ?_⟩
      funext s2 ot2
      by_cases hEq : s2 = sender ∧ ot2 = otId
      · rcases hEq with ⟨rfl, rfl⟩
        simp [hASelf, st1]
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
      rw [hCapR]
      exact hRVal.2.1
    simp only [idealPureOracle, PMF.pure_bind, routedPure_inr, ComOTState.stepBackdoor,
      ideal1, ComOTState.setOT, Function.update_self, hInv.otCapEq, hot, st1, hRSub,
      hLtCapR, decide_true, Bool.and_true, ↓reduceIte]
    cases hOut : rBank.bits d.slotOut <;>
      simp [ok, ideal', ideal1, st1, rBank, hOut, hInv.otCapEq, ComOTState.setOT, hRSub,
        ProbOracleComp.runWith_pure]
  by_cases hs : sender ∈ C <;> simp only [hs, ↓reduceIte] at hRun1 ⊢ <;>
    (erw [ProbOracleComp.runWith_bind]
     rw [hRun1, PMF.pure_bind]
     exact hRunBody)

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
    rw [hIdB]
    cases h : (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut with
    | none =>
      exact Function.update_of_ne (fun hEq => by
        subst hEq
        simp [h] at hid) _ _
    | some _ => rfl
  have hIdOutSome : ((ideal'.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut).isSome = true := by
    rw [hIdB]
    cases h : (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut <;> simp [h]
  have hFinNotUser : ∀ l : List ℕ, l.all (· < c) = true →
      l ≠ finalCheckList c κ otId d.slotOut d.slotC e0 e1 := fun l hl =>
    allUser_ne_of_exists_ge hl ⟨majWireSlot c κ otId (majCircuit κ).outWire,
      by simp [finalCheckList], by
        unfold majWireSlot zSlot circWireSlot otBase
        split_ifs <;> omega⟩
  have hSimExt : ∀ id, ((sim.simHCom.hcom.bank (1 - sender)).bits id).isSome = true →
      (sim'.simHCom.hcom.bank (1 - sender)).bits id =
        (sim.simHCom.hcom.bank (1 - sender)).bits id := fun id hid => by
    rw [hSimB]
    dsimp only
    split_ifs with hn
    · exact Function.update_of_ne (fun hEq => by
        subst hEq
        simp_all) _ _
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
    rw [hIdB]
    cases (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut <;>
      exact ⟨hb.idealCap, rfl, rfl, rfl, rfl⟩
  exact
    { simCap := by simpa only [hSimB] using hb.simCap
      idealCap := hIdFields.1
      abortedEq := by simpa only [hSimB, hIdFields.2.1] using hb.abortedEq
      comDelUser := fun id hid => by simpa only [hSimB, hIdFields.2.2.1] using hb.comDelUser id hid
      openDelUser := fun ids h => by
        simpa only [hSimB, hIdFields.2.2.2.2] using hb.openDelUser ids h
      simBitsLt := fun id h => by
        rw [hSimB] at h
        dsimp only at h
        split_ifs at h
        · by_cases hEq : id = d.slotOut
          · exact hEq ▸ hSlotOut.trans_le (Nat.le_add_right _ _)
          · exact hb.simBitsLt id (by rwa [Function.update_of_ne hEq] at h)
        · exact hb.simBitsLt id h
      idealBitsLt := fun id h => by
        rw [hIdB] at h
        cases hOld : (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut with
        | none =>
          simp only [hOld] at h
          by_cases hEq : id = d.slotOut
          · exact hEq ▸ hSlotOut
          · exact hb.idealBitsLt id (by rwa [Function.update_of_ne hEq] at h)
        | some _ => exact hb.idealBitsLt id (by simpa only [hOld] using h)
      comDelBits := fun id h => by
        rw [hSimB] at h
        simpa only [hSimExt id (hb.comDelBits id h)] using hb.comDelBits id h
      openDelOpened := fun ids h => by
        rw [hSimB] at h ⊢
        dsimp only at h ⊢
        by_cases hEq : ids = finalCheckList c κ otId d.slotOut d.slotC e0 e1
        · simp [hEq]
        · simpa only [Function.update_of_ne hEq] using hb.openDelOpened ids h
      idealComDelBits := fun id h => by
        rw [hIdFields.2.2.1] at h
        simpa only [hIdExt id (hb.idealComDelBits id h)] using hb.idealComDelBits id h
      idealOpenDelOpened := fun ids h => by
        rw [hIdFields.2.2.2.2] at h
        simpa only [hIdFields.2.2.2.1] using hb.idealOpenDelOpened ids h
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
        · exact hEq ▸ hIdOutSome
        · rw [hSimB] at h
          dsimp only at h
          split_ifs at h
          · rw [Function.update_of_ne hEq] at h
            simpa only [hIdExt id (hb.honestBitsSub hr id hid h)] using hb.honestBitsSub hr id hid h
          · simpa only [hIdExt id (hb.honestBitsSub hr id hid h)] using hb.honestBitsSub hr id hid h
      honestOpenedSub := fun _ ids v hall h => by
        rw [hSimB] at h
        dsimp only at h
        rw [Function.update_of_ne (hFinNotUser ids hall)] at h
        simpa only [hIdFields.2.2.2.1] using hb.honestOpenedSub hr ids v hall h
      honestAndUser := fun _ idD hidD => by
        simpa only [hAndS, hAndI] using hb.honestAndUser hr idD hidD
      honestScratchBits := fun _ id hge hlt exp hexp => by
        have hBitEq : (sim'.simHCom.hcom.bank (1 - sender)).bits id =
            (sim.simHCom.hcom.bank (1 - sender)).bits id := by
          rw [hSimB]
          dsimp only
          split_ifs
          · exact Function.update_of_ne (by omega) _ _
          · rfl
        rw [hBitEq]
        rw [hSameS, fin2_sub_self] at hexp
        have hOccEq : scratchOcc κ (sim.simSender (1 - sender) (slotOTId c κ id))
            (sim.simRecv sender (slotOTId c κ id)) (slotOff c κ id) = some exp := by
          by_cases hotEq : slotOTId c κ id = otId
          · rw [hotEq, hPhSelf] at hexp
            rw [hotEq, hph]
            unfold scratchOcc at hexp ⊢
            simp only [recvBLim, recvYLim, recvULim, recvWireLim] at hexp ⊢
            exact hexp
          · rwa [hPhNe _ hotEq] at hexp
        simpa only [fin2_sub_self] using hb.honestScratchBits hr id hge hlt exp (by
          simpa only [fin2_sub_self] using hOccEq) }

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
      · unfold bSlot otBase
        omega
      · unfold uSlot otBase
        omega).symm
  exact
    { annMatch := fun sub h => by
        simpa only [hSameSSub, hIdS] using hS.annMatch sub (by simpa only [hKeep.2.1] using h)
      idealSubValid := fun sub h => by
        simpa only [hIdS] using hS.idealSubValid sub (by simpa only [hSameSSub] using h)
      idleIff := by simpa only [hKeep.1, hKeep.2.1] using hS.idleIff
      dataSub := fun dS h => by
        simpa only [hSameSSub] using hS.dataSub dS (by simpa only [hKeep.1] using h)
      doneIff := fun sc sl => by simpa only [hKeep.1, hIdOT, ← hSSubOld] using hS.doneIff sc sl
      delHasSub := by simpa only [hIdOT, ← hSSubOld] using hS.delHasSub
      abortedIff := by simpa only [hKeep.1, hIdOT] using hS.abortedIff
      notBothDoneAborted := by simpa only [hIdOT] using hS.notBothDoneAborted
      idxBounds := by simpa only [hKeep.1] using hS.idxBounds
      sOpenedCoinEq := by simpa only [hKeep.1] using hS.sOpenedCoinEq
      sOpenedAlignEq := by simpa only [hKeep.1] using hS.sOpenedAlignEq
      sOpenedEEq := by simpa only [hKeep.1] using hS.sOpenedEEq
      sAlignZero := hS.sAlignZero
      trackDataMatch := fun dS hdS => by
        rw [hKeep.1] at hdS ⊢
        obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := hS.trackDataMatch dS hdS
        refine ⟨t1, t2, fun p hp => ?_, t4, t5, t6, t7, t8⟩
        obtain ⟨hd1, hd2⟩ := t3 p hp
        refine ⟨hd1, ?_⟩
        dsimp only [decodePair] at hd2 ⊢
        simpa only [hRBOp, Function.update_of_ne (hNeDelta _ _ _)] using hd2
      waitFinalMatch := fun dS sc e0' e1' hphS => by
        rw [hKeep.1] at hphS
        obtain ⟨w1, w2, w3, _, w5⟩ := hS.waitFinalMatch dS sc e0' e1' hphS
        have hscLt : sc < c := by simpa [hphS] using hS.idxBounds
        have hdSO : dS.slotOut = d.slotOut := by
          have h1 := hS.dataSub dS (by simp [hphS, SimSenderPhase.data?])
          rw [hSSubOld, Option.some.injEq] at h1
          exact (congrArg ComOTSenderSub.slotOut h1).symm
        refine ⟨w1, w2, by simpa only [hRBOp,
          Function.update_of_ne (dOpenList_ne_finalCheck hSlotOut e0 e1).symm] using w3,
          fun hC => absurd hC hr, fun _ => ⟨by simpa only [hIdOT] using (w5 hr).1, fun hFin => ?_⟩⟩
        rw [hRBOp] at hFin
        have hOldNone : (sim.simHCom.hcom.bank (1 - sender)).opened
            (finalCheckList c κ otId dS.slotOut sc e0' e1') = none :=
          hR.noEarlyFinalOpen dS.slotOut sc e0' e1' (hdSO ▸ hSlotOut) (Or.inl fun _ _ _ =>
            by simp [hph])
        have hListEq : finalCheckList c κ otId dS.slotOut sc e0' e1' =
            finalCheckList c κ otId d.slotOut d.slotC e0 e1 := by_contra fun hne => by
          rw [Function.update_of_ne hne, hOldNone] at hFin
          cases hFin
        rw [hListEq, Function.update_self, Option.some.injEq] at hFin
        have hsDBitEq : (track sender otId).sDBit = d.dBit :=
          (hR.rDOpenDom sc hscLt _ w3).2.trans hDBitR
        have hsDel0 : (track sender otId).sDelta (pairIdx κ 0 0) = d.deltaBits (pairIdx κ 0 0) := by
          have hp0 : pairIdx κ 0 0 < numPairs κ :=
            pairIdx_lt (by unfold majWidth; omega) (privRep_pos κ)
          have hST := (hS.trackDataMatch dS (by simp [hphS, SimSenderPhase.data?])).2.2.1
            (pairIdx κ 0 0) (by simp [hphS, SimSenderPhase.stage])
          dsimp only at hST
          rw [show pairIdx κ 0 0 / privRep κ = 0 from
              congrArg Prod.fst (decodePair_pairIdx (privRep_pos κ)),
            show pairIdx κ 0 0 % privRep κ = 0 from
              congrArg Prod.snd (decodePair_pairIdx (privRep_pos κ))] at hST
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
          · rw [hbr0] at hContra
            cases (track sender otId).sDBit <;> simp at hContra
        have hOkTrue : ok = true := by
          rw [he0Eq] at hFin
          cases ok
          · cases e0' <;> simp at hFin
          · rfl
        exact ⟨by simp [hIdOT], z, by simp [hIdOT], hdSO ▸ hOkBit hOkTrue⟩
      noEscapeRecv := fun hC => absurd hC hr, afterWaitRecvRot := fun hC => absurd hC hr
      rFailedAnyWitness := fun hC => absurd hC hr, corruptRecvDeltaOpened := fun hC => absurd hC hr
      pivotValid := fun hC => absurd hC hr, corruptRecvCoinOpenTrack := fun hC => absurd hC hr
      corruptRecvAudPassed := fun hC => absurd hC hr
      corruptRecvNoFailAfterAudit := fun hC => absurd hC hr
      corruptRecvVerZ := fun hC => absurd hC hr, corruptRecvAlignMatch := fun hC => absurd hC hr
      corruptRecvVerCirc := fun hC => absurd hC hr, corruptRecvNoEarlySub := fun hC => absurd hC hr
      honestAudOpened := fun _ p hp => by
        simpa only [hKeep.2.2.2.1, hKeep.2.2.2.2] using hS.honestAudOpened hr p hp
      honestCSOpenDom := fun p hp v hv =>
        hS.honestCSOpenDom p hp v (by simpa only [hKeep.2.2.2.2] using hv)
      honestCRSync := fun _ p hp hSt => by
        simpa only [hKeep.2.2.1] using hS.honestCRSync hr p hp (by simpa only [hKeep.1] using hSt)
      noEarlyEOpen := fun s0 d0 br sl hsl hSt => by
        simpa only [hKeep.2.2.2.2] using
          hS.noEarlyEOpen s0 d0 br sl hsl (by simpa only [hKeep.1] using hSt)
      honestEOpened := fun dS sc e0' e1' hphS => by
        simpa only [hKeep.2.2.2.2] using
          hS.honestEOpened dS sc e0' e1' (by simpa only [hKeep.1] using hphS)
      honestAlignOpenDom := fun _ sA dA br j hj1 hj2 v hv =>
        hS.honestAlignOpenDom hr sA dA br j hj1 hj2 v (by simpa only [hKeep.2.2.2.2] using hv)
      honestEOpenDom := fun _ s0 d0 br sl hsl v hv => by
        simpa only [hSameSSub] using
          hS.honestEOpenDom hr s0 d0 br sl hsl v (by simpa only [hKeep.2.2.2.2] using hv) }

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
  have hSlotOut : d.slotOut < cap κ := hRVal.2.1
  have hNeR : ∀ q : Fin 2, q ≠ 1 - sender → q = sender := fun q h => by
    fin_cases sender <;> fin_cases q <;> simp_all
  obtain ⟨hSR, hSS, hSSA, hSRA, hSCR, hSAB, hSFOT, hSAnd, hSB0⟩ :
      s1.simRecv = sim.simRecv ∧ sim'.simSender = sim.simSender ∧
      sim'.simSenderAnn = sim.simSenderAnn ∧ sim'.simRecvAnn = sim.simRecvAnn ∧
      sim'.simSentCoinR = sim.simSentCoinR ∧ sim'.simABits = sim.simABits ∧
      sim'.simFOT = sim.simFOT ∧ sim'.simHCom.andSlots = sim.simHCom.andSlots ∧
      sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender := by
    dsimp only [sim', s2, s1]
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
      simp [ComOTSimState.setRecv, openSlot_bank_ne _ (show sender ≠ 1 - sender by omega),
        ComOTSimState.commitSlot, ComOTSimState.setBank,
        Function.update_of_ne (show sender ≠ 1 - sender by omega)]⟩
  have hSimB : sim'.simHCom.hcom.bank (1 - sender) =
      { sim.simHCom.hcom.bank (1 - sender) with
        bits := if ((sim.simHCom.hcom.bank (1 - sender)).bits d.slotOut).isNone then
            Function.update (sim.simHCom.hcom.bank (1 - sender)).bits d.slotOut (some false)
          else (sim.simHCom.hcom.bank (1 - sender)).bits
        opened := Function.update (sim.simHCom.hcom.bank (1 - sender)).opened
          (finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1)
          (some (if ok then e0 else !e0)) } := by
    dsimp only [sim', s2, s1]
    split_ifs <;> simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
      ComOTSimState.setBank]
  have hRBOp := congrArg HComState.opened hSimB
  have hPh' : sim'.simRecv sender otId = .done slot0 slot1 d.slotOut :=
    by simp [sim', ComOTSimState.setRecv]
  have hPhNe : ∀ s' ot', s' ≠ sender ∨ ot' ≠ otId → sim'.simRecv s' ot' = sim.simRecv s' ot' :=
    fun s' ot' hne =>
      (setRecv_ne s2 sender s' otId ot' _ hne).trans (congrFun (congrFun hSR s') ot')
  have hIdExt : ∀ q id, ((ideal.hcomAnd.hcom.bank q).bits id).isSome = true →
      (ideal'.hcomAnd.hcom.bank q).bits id = (ideal.hcomAnd.hcom.bank q).bits id := fun q id hid =>
    (eq_or_ne q (1 - sender)).elim (fun hqr => by
      subst hqr; rw [hIdBR]
      cases h : (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut with
      | none => exact Function.update_of_ne (fun hEq => by simp [hEq, h] at hid) _ _
      | some _ => rfl) fun hqr => by rw [hNeR q hqr, hIdBS]
  have hSimExtAll : ∀ q id, ((sim.simHCom.hcom.bank q).bits id).isSome = true →
      (sim'.simHCom.hcom.bank q).bits id = (sim.simHCom.hcom.bank q).bits id := fun q id hid =>
    (eq_or_ne q (1 - sender)).elim (fun hqr => by
      subst hqr
      simp only [hSimB]
      split_ifs with hn
      · exact Function.update_of_ne
          (fun hEq => by simp [hEq, Option.isNone_iff_eq_none.mp hn] at hid) _ _
      · rfl) fun hqr => by rw [hNeR q hqr, hSB0]
  have hFinRng : ∀ x ∈ finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1,
      x < cap κ ∨ (otBase (cap κ) κ otId + 5 * numPairs κ ≤ x ∧
        x < otBase (cap κ) κ otId + comOTStride κ) := fun x hx => by
    simp only [finalCheckList, List.mem_cons] at hx
    rcases hx with rfl | rfl | hrest
    · exact Or.inl hSlotOut
    · exact Or.inr (majWireSlot_in_recvWindow (lt_of_lt_of_le (majCircuit_wf κ).2.2
        (Nat.add_le_add_left (majCircuit_gates_le κ) _)))
    · split_ifs at hrest <;> simp_all [hRVal.1]
  have hOpRecv : ∀ s' ot' (hne : s' ≠ sender ∨ ot' ≠ otId) ids, isRecvList (cap κ) κ ot' ids →
      (sim'.simHCom.hcom.bank (1 - s')).opened ids =
        (sim.simHCom.hcom.bank (1 - s')).opened ids := fun s' ot' hne ids hRec =>
    (eq_or_ne (1 - s') (1 - sender)).elim (fun hqr => by
      have hsEq : s' = sender := by rw [← fin2_sub_self s', hqr, fin2_sub_self]
      subst hsEq
      exact hRBOp ▸ Function.update_of_ne
        (isRecvList_ne_of_range hFinRng hRec (hne.resolve_left (not_not.mpr rfl)).symm) _ _)
      fun hqr => by rw [hNeR (1 - s') hqr, hSB0]
  have hOpSend : ∀ s' ot' ids, isSenderList (cap κ) κ ot' ids →
      (sim'.simHCom.hcom.bank s').opened ids = (sim.simHCom.hcom.bank s').opened ids :=
    fun s' ot' ids hSnd => (eq_or_ne s' (1 - sender)).elim (fun hqr => hqr ▸ hRBOp ▸
      Function.update_of_ne (isSenderList_ne_of_recvRange hFinRng hSnd) _ _)
      fun hqr => by rw [hNeR s' hqr, hSB0]
  have hNeDelta : ∀ j k side, [bSlot (cap κ) κ otId j k side, uSlot (cap κ) κ otId] ≠
      finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1 := fun j k side =>
    (list_ne_of_head_lt hSlotOut fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp only [bSlot, uSlot, otBase] <;> omega).symm
  refine
    { otCapEq := hIdCap
      bankRel := fun q => (eq_or_ne q (1 - sender)).elim (fun hqr => hqr ▸
          (hInv.bankRel (1 - sender)).of_recvFinish_r hr hSlotOut hph
            (slot0 := slot0) (slot1 := slot1) hPh'
            (fun ot' hne => hPhNe sender ot' (Or.inr hne)) hSS hSAnd hIdAnd hSimB hIdBR)
        fun hqr => hNeR q hqr ▸ (hInv.bankRel sender).congr hSB0 hIdBS (congrFun hSAnd sender)
          (congrFun hIdAnd sender) (congrFun hSS sender)
          (funext fun ot => hPhNe (1 - sender) ot (Or.inl (by omega)))
      fotRel := by
        simpa only [MidTrack.set_self_eq] using hInv.fotRel.of_recv_sameBLim hr (by simp [hph])
          (by simp [hPh']) (by simp [hPh', hph, recvBLim]) hPhNe
          ⟨hSFOT, hSS, hSAB, hSB0⟩ ⟨rfl, rfl, rfl⟩
      senderSlot := fun s' hs' ot' hot' => by
        by_cases hEq : sender = s' ∧ otId = ot'
        · rcases hEq with ⟨rfl, rfl⟩
          exact (hInv.senderSlot sender hs' otId hot').of_recvFinish hR0 hr h0 hph (hAuth hs') he0
            ⟨congrFun (congrFun hSS _) _, congrFun (congrFun hSSA _) _,
             congrFun (congrFun hSCR _) _, congrFun (congrFun hSAB _) _, hSB0⟩
            hRBOp hIdBS hIdOTSelf hOkBit
        · have hne' : s' ≠ sender ∨ ot' ≠ otId := (not_and_or.mp hEq).imp Ne.symm Ne.symm
          exact (hInv.senderSlot s' hs' ot' hot').of_other_open (congrFun (congrFun hSS _) _)
            (congrFun (congrFun hSSA _) _) (congrFun (congrFun hSCR _) _)
            (congrFun (congrFun hSAB _) _) (fun _ _ _ => congrFun (congrFun hSFOT _) _)
            (hIdOTNe s' ot' hne') rfl (hIdExt s') (hIdExt (1 - s')) (hSimExtAll (1 - s'))
            (hOpRecv s' ot' hne') (hOpSend s' ot')
            (fun _ _ _ _ h => by simpa only [hSAnd] using h)
            (fun hC1 hPast => corruptRecv_uSlot_isSome hInv hs' hC1 hot' hPast)
      recvSlot := fun s' hr' ot' hot' => by
        by_cases hEq : sender = s' ∧ otId = ot'
        · rcases hEq with ⟨rfl, rfl⟩
          have hSide : ∀ j k side β, sideDisagree sim' (cap κ) κ sender otId j k side β =
              sideDisagree sim (cap κ) κ sender otId j k side β := fun _ _ _ _ =>
            by simp only [sideDisagree, hSB0, hSFOT]
          have hAR := fun {j k side} hj hk =>
            hR0.afterRotRecv j hj k hk side (Or.inl (by simp [hph, SimRecvPhase.stage]))
          exact
            { annMatch := fun sub h =>
                let ⟨h1, h2, h3, h4⟩ := hR0.annMatch sub (by simpa only [hSRA] using h)
                ⟨hIdOTSelf.symm ▸ h1, h2, h3, (hIdExt _ _ h4).symm ▸ h4⟩
              idealSubValid := fun sub h =>
                let ⟨a, b, hc⟩ := hR0.idealSubValid sub (by simpa only [hIdOTSelf] using h)
                ⟨a, b, (hIdExt _ _ hc).symm ▸ hc⟩
              idleIff := by simp [hPh', hSRA, hR0.annSome_of_ne_idle (by simp [hph])]
              dataSub := fun _ h => by simp [hPh', SimRecvPhase.data?] at h
              doneIff := fun s0' s1' sl' => by
                rw [hPh', hIdOTSelf]
                exact ⟨fun h => by
                    rcases SimRecvPhase.done.inj h with ⟨rfl, rfl, rfl⟩
                    exact ⟨rfl, ⟨_, rfl, rfl, rfl⟩, ⟨_, hRSub, rfl⟩⟩,
                  fun ⟨_, ⟨_, hs, h0', h1'⟩, ⟨_, hr', hEq⟩⟩ => by
                    simp [← Option.some.inj hs, ← Option.some.inj (hRSub.symm.trans hr'),
                      ← h0', ← h1', ← hEq]⟩
              doneHasOut := fun _ _ _ _ => ⟨z, by simp [hIdOTSelf]⟩
              delHasSub := fun _ => by simp [hIdOTSelf, hRSub]
              abortedIff := by simp [hPh', hIdOTSelf, hR0.notAborted_of_ne_aborted (by simp [hph])]
              notBothDoneAborted := fun _ => by
                simp [hIdOTSelf, hR0.notAborted_of_ne_aborted (by simp [hph])]
              idxBounds := by simp [hPh']
              rCoinSentEq := by simpa [hPh', hph] using hR0.rCoinSentEq
              rAuditedEq := fun hNC => by simpa [hPh', hph] using hR0.rAuditedEq hNC
              rOpenedDeltaEq := by simpa [hPh', hph] using hR0.rOpenedDeltaEq
              rOpenedDEq := by simpa [hPh', hph] using hR0.rOpenedDEq
              rAlignZero := hR0.rAlignZero
              sentCoinRDom := fun p => by simpa only [hSCR] using hR0.sentCoinRDom p
              trackDataMatch := fun _ h => by simp [hPh', SimRecvPhase.data?] at h
              noEscapeSend := hR0.noEscapeSend
              afterRotRecv := fun _ hj _ hk _ _ => by simpa only [hSB0, hSFOT] using hAR hj hk
              recvScratchHasSender :=
                ⟨fun _ hj _ hk _ _ => by simpa only [hSFOT] using (hAR hj hk).2.2,
                 fun _ _ hj _ hk _ => by simpa only [hSFOT] using (hAR hj hk).2.2⟩
              afterWaitCoinS := fun hC j hj k hk _ => by
                simpa only [hSB0] using
                  hR0.afterWaitCoinS hC j hj k hk (Or.inl (by simp [hph, SimRecvPhase.stage]))
              corruptSendCoinTrack := fun hC p hp => by
                simpa only [sideConsistent, hSide] using hR0.corruptSendCoinTrack hC p hp
              sFailedAnyWitness := fun hC hF => by
                simpa only [hSide] using hR0.sFailedAnyWitness hC hF
              corruptSendAudPassed := fun hC p hp _ => by
                simpa only [hSide] using
                  hR0.corruptSendAudPassed hC p hp (by simp [hph, SimRecvPhase.stage])
              corruptSendNoFailAfterAudit := fun hC _ _ => hR0.corruptSendNoFailAfterAudit hC
                (by simp [hph, SimRecvPhase.stage]) (by simp [hph])
              corruptSenderNoEarlySub := fun _ hSt => by simp [hPh', SimRecvPhase.stage] at hSt
              honestPairSync := fun _ _ hd => by simp [hPh', SimRecvPhase.data?] at hd
              rDeltaOpened := fun p hp => by
                simpa only [decodePair, hRBOp, Function.update_of_ne (hNeDelta _ _ _)] using
                  hR0.rDeltaOpened p hp
              rDBitOpened := fun _ _ hd => by simp [hPh', SimRecvPhase.data?] at hd
              noEarlyFinalOpen := fun _ _ _ _ _ hDisj =>
                hDisj.elim (fun hNe => absurd hPh' (hNe slot0 slot1 d.slotOut)) fun ⟨hNC, hE0⟩ =>
                  nomatch hE0 ▸ ((hInv.senderSlot sender hNC otId hot).honestEOpenDom hr
                    _ _ d.dBit slot0 h0 e0 he0).1
              rDeltaOpenDom := fun j hj k hk side v hv => hR0.rDeltaOpenDom j hj k hk side v
                (by simpa only [hRBOp, Function.update_of_ne (hNeDelta j k side)] using hv)
              rDOpenDom := fun sc hsc v hv => hR0.rDOpenDom sc hsc v (by
                simpa only [hRBOp,
                  Function.update_of_ne (dOpenList_ne_finalCheck hSlotOut e0 e1).symm] using hv) }
        · have hne' : s' ≠ sender ∨ ot' ≠ otId := (not_and_or.mp hEq).imp Ne.symm Ne.symm
          exact (hInv.recvSlot s' hr' ot' hot').of_other_open (hPhNe s' ot' hne')
            (congrFun (congrFun hSRA _) _) (congrFun (congrFun hSS _) _)
            (congrFun (congrFun hSCR _) _) (fun _ _ _ _ => by simp only [hSFOT])
            (hIdOTNe s' ot' hne') rfl (hIdExt (1 - s')) (hSimExtAll s') (hOpSend s' ot')
            (hOpRecv s' ot' hne') (fun off _ _ hb =>
              (eq_or_ne (1 - s') (1 - sender)).elim (fun hqr => by
                simp only [hqr, hSimB] at hb
                split_ifs at hb
                · rwa [Function.update_of_ne (show cap κ + ot' * comOTStride κ + off ≠ d.slotOut
                    by omega), ← hqr] at hb
                · rwa [hqr]) fun hqr => by
                rwa [hNeR (1 - s') hqr, hSB0, ← hNeR (1 - s') hqr] at hb)
      corruptSenderIdle := fun s' hC ot' => hSS ▸ hSSA ▸ hInv.corruptSenderIdle s' hC ot'
      corruptRecvIdle := fun s' hC ot' => by
        rw [hPhNe s' ot' (Or.inl fun h => hr (h ▸ hC))]
        simpa only [hSRA, hSCR] using hInv.corruptRecvIdle s' hC ot'
      outOfRangeIdle := fun s' ot' hge => by
        rw [hPhNe s' ot' (Or.inr (by omega)), hIdOTNe s' ot' (Or.inr (by omega))]
        simpa only [hSS, hSSA, hSRA, hSCR] using hInv.outOfRangeIdle s' ot' hge }

/-! ### Top-level `comOTMidMachine` step preservation for `recvStep` and `recvFinish` -/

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
      rcases hCont with ⟨⟨_, rfl⟩, rfl⟩
      exact Or.inl ⟨beq_iff_eq.mp hM, rfl, rfl⟩
    · simp only [hM, Bool.false_eq_true, ↓reduceIte] at hCont
      erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hCont
      simp only [idealPureOracle, PMF.pure_bind, routedPure_inr, ProbOracleComp.runWith_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hCont
      rcases hCont with ⟨⟨_, rfl⟩, rfl⟩
      exact Or.inr ⟨rfl, rfl⟩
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
    (hSt : 1 ≤ (s1.simRecv sender otId).stage ∧ (s1.simRecv sender otId).stage ≤ 11)
    (hx : ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C) (do
      let _ ← queryNet (.inr (.abortOT sender otId (1 - sender)))
      return (.ack, s1.setRecv sender otId .aborted)) ideal).support) :
    GoodInv C cap otCap κ sim' ideal' track := by
  have hNe : s1.simRecv sender otId ≠ .idle ∧
      (∀ s0 s1' sl, s1.simRecv sender otId ≠ .done s0 s1' sl) ∧
      s1.simRecv sender otId ≠ .aborted := by
    cases h : s1.simRecv sender otId <;> simp only [h, SimRecvPhase.stage] at hSt ⊢ <;>
      first | omega | exact ⟨by simp, fun _ _ _ => by simp, by simp⟩
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hx
  simp only [idealPureOracle, PMF.pure_bind, routedPure_inr, ProbOracleComp.runWith_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
  rcases hx with ⟨⟨_, rfl⟩, rfl⟩
  exact goodInv_recv_abort hInv1 hr hot hNe.1 hNe.2.1 hNe.2.2 (by simp [ComOTSimState.setRecv])
    (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' .aborted hne)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ h => h) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)

/-- Shared guard helper for receiver steps (`rotRecv`, `waitCoinS`, `auditStep`, `stage2Z`,
`recvFinish`): dispatches abort-on-peer-abort, wait-on-unready, and ready continuation. -/
private theorem runWith_recv_check {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {s1 sim' : ComOTSimState} {ideal ideal' : ComOTState} {track track' : MidTrack}
    {sender : Fin 2} {otId : ℕ} {rOut : ComOTNetR} (abCond okCond : Bool)
    (body : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState))
    (hInv1 : GoodInv C cap otCap κ s1 ideal track) (hr : (1 - sender) ∉ C) (hot : otId < otCap κ)
    (hSt : 1 ≤ (s1.simRecv sender otId).stage ∧ (s1.simRecv sender otId).stage ≤ 11)
    (hx : ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C)
      (if abCond then (do let _ ← queryNet (.inr (.abortOT sender otId (1 - sender)))
                          return (.ack, s1.setRecv sender otId .aborted))
       else if okCond then body else pure (.ack, s1)) ideal).support)
    (hTrAb : abCond = true → sim' = s1.setRecv sender otId .aborted → track' = track)
    (hTrNo : abCond = false → okCond = false → sim' = s1 → track' = track)
    (hBody : abCond = false → okCond = true →
      ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C) body ideal).support →
      GoodInv C cap otCap κ sim' ideal' track') :
    GoodInv C cap otCap κ sim' ideal' track' := by
  by_cases hAb : abCond = true
  · simp only [hAb, ↓reduceIte] at hx
    have hSimEq : sim' = s1.setRecv sender otId .aborted := by
      erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hx
      simp only [idealPureOracle, PMF.pure_bind, routedPure_inr, ProbOracleComp.runWith_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
      exact hx.1.2
    exact hTrAb hAb hSimEq ▸ goodInv_recv_pureAbort hInv1 hr hot hSt hx
  · have hAbF := Bool.eq_false_iff.mpr hAb
    simp only [hAbF, Bool.false_eq_true, ↓reduceIte] at hx
    by_cases hOk : okCond = true
    · exact hBody hAbF hOk (by simpa only [hOk, ↓reduceIte] using hx)
    · have hOkF := Bool.eq_false_iff.mpr hOk
      simp only [hOkF, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
      rcases hx with ⟨⟨_, rfl⟩, rfl⟩
      exact hTrNo hAbF hOkF rfl ▸ hInv1

/-- Shared pair-`Option` match helper for receiver steps (`auditStep`, `stage2Z`, `recvFinish`). -/
private theorem runWith_recv_opt2 {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {s1 sim' : ComOTSimState} {ideal ideal' : ComOTState} {track track' : MidTrack}
    {rOut : ComOTNetR} (ov1 ov2 : Option Bool)
    (body : Bool → Bool → ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState))
    (hInv1 : GoodInv C cap otCap κ s1 ideal track)
    (hx : ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C)
      (match ov1, ov2 with | some v1, some v2 => body v1 v2 | _, _ => pure (.ack, s1))
      ideal).support)
    (hTrNo : (ov1 = none ∨ ov2 = none) → sim' = s1 → track' = track)
    (hBody : ∀ v1 v2, ov1 = some v1 → ov2 = some v2 →
      ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C) (body v1 v2)
        ideal).support →
      GoodInv C cap otCap κ sim' ideal' track') :
    GoodInv C cap otCap κ sim' ideal' track' := by
  cases h1 : ov1 with
  | none =>
    simp only [h1, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
    rcases hx with ⟨⟨_, rfl⟩, rfl⟩
    exact hTrNo (Or.inl h1) rfl ▸ hInv1
  | some v1 =>
    cases h2 : ov2 with
    | none =>
      simp only [h1, h2, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hx
      rcases hx with ⟨⟨_, rfl⟩, rfl⟩
      exact hTrNo (Or.inr h2) rfl ▸ hInv1
    | some v2 => exact hBody v1 v2 h1 h2 (by simpa only [h1, h2] using hx)

/-- Support extraction for `do let v ← sample unifBool; pure (f v)` (used in `stage1Delta` and
`stage6OpenD`). -/
private theorem runWith_sample_pure_mem {C : Finset (Fin 2)} {ideal ideal' : ComOTState}
    {rOut : ComOTNetR} {sim' : ComOTSimState} {f : Bool → ComOTNetR × ComOTSimState}
    (hx : ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C)
      (do let v ← ProbOracleComp.sample unifBool; pure (f v)) ideal).support) :
    ∃ v, (rOut, sim') = f v ∧ ideal' = ideal := by
  rw [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hx
  obtain ⟨v, _, hx2⟩ := hx
  simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx2
  exact ⟨v, hx2.1, hx2.2⟩

/-- `midInv` is preserved under outer `recvStep` queries. -/
theorem midInv_step_recvStep (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (otId : ℕ) (s : (comOTMidMachine cap otCap κ C).State)
    (hs : midInv cap otCap κ C s)
    (y : RoutedNetR ComOTOutput ComOTFullNetR × (comOTMidMachine cap otCap κ C).State)
    (hy : y ∈ (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle
      (.inr (.inr (.outer (.recvStep sender otId))))).run s)).support) :
    midInv cap otCap κ C y.2 := by
  refine midInv_outer_party_sync_step (.recvStep sender otId) (1 - sender) sender otId s hs y hy
    (simHandleRecvStep C (cap κ) (otCap κ) κ sender otId) _ (fun _ => rfl) (fun _ => rfl)
    (fun _ _ hRC => ⟨by simp [shouldEscape, hRC], by simp [updateTrack, hRC]⟩)
    fun sim ideal track _ hRC s1 _ hInv1 hH1 hF1 _ _ _ hNotIdleHot _ hSamePh _ hTrR
      _ sim' ideal' hx hEsc => ?_
  have hTrNoop := fun ph => hTrR ph sim'
  cases hph1 : s1.simRecv sender otId with
  | idle | stage6Finish _ | done _ _ _ | aborted =>
    rw [hTrNoop _ hph1 trivial]
    exact runWith_pure_goodInv (by simpa only [hph1] using hx) hInv1
  | rotChoose d idx =>
    rw [hTrNoop _ hph1 trivial]
    exact runWith_pure_goodInv (by simpa only [hph1] using hx)
      (goodInv_recvStep_rotChoose hInv1 hRC (hNotIdleHot (by simp [hph1])) hph1)
  | rotRecv d idx =>
    have hot := hNotIdleHot (by simp [hph1])
    rw [hTrNoop _ hph1 trivial]
    simp only [hph1] at hx
    exact runWith_recv_check _ _ _ hInv1 hRC hot (by simp [hph1, SimRecvPhase.stage]) hx
      (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ hOk hx => by
        simp only [Bool.and_eq_true] at hOk
        exact runWith_pure_goodInv hx
          (goodInv_recvStep_rotRecv hInv1 hRC hot hph1 hOk.1.1.1.1 hOk.1.1.1.2 hOk.1.2)
  | waitCoinS d idx =>
    have hot := hNotIdleHot (by simp [hph1])
    rw [hTrNoop _ hph1 trivial]
    simp only [hph1] at hx
    exact runWith_recv_check _ _ _ hInv1 hRC hot (by simp [hph1, SimRecvPhase.stage]) hx
      (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ hOk hx =>
        runWith_pure_goodInv hx (goodInv_recvStep_waitCoinS hInv1 hRC hot hph1 hOk)
  | coinSend d idx =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    simp only [hph1] at hx
    rw [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hx
    obtain ⟨cR, _, hx2⟩ := hx
    have hbAud : ∃ bAud : Bool, ideal' = ideal ∧
        sim' = (s1.setCoinR sender otId idx cR).setRecv sender otId
          (let d' := { d with cRBits := Function.update d.cRBits idx cR
                              audBBits := Function.update d.audBBits idx bAud }
           if idx + 1 < numPairs κ then .coinSend d' (idx + 1) else .auditStep d' 0) := by
      by_cases hS : sender ∈ C <;> simp only [hS, ↓reduceIte] at hx2
      · rw [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hx2
        obtain ⟨bAud, _, hx3⟩ := hx2
        simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx3
        exact ⟨bAud, hx3.2, hx3.1.2⟩
      · erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind] at hx2
        simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx2
        exact ⟨false, hx2.2, hx2.1.2⟩
    obtain ⟨bAud, rfl, hSim'⟩ := hbAud
    have hTrEq : updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.recvStep sender otId))) sim sim'
        track = track.set sender otId (updateTrackRecvStep C (cap κ) κ sender otId s1 sim'
          (track sender otId)) := by
      simp only [updateTrack, hRC, not_false_eq_true, hot, and_self, ↓reduceIte,
        updateTrackRecvStep, hph0, hph1, sideConsistent, sideDisagree, hH1, hF1]
      rfl
    rw [hTrEq] at hEsc ⊢
    subst hSim'
    exact goodInv_recvStep_coinSend hInv1 hRC hot cR bAud hph1 fun hS => by
      simpa [shouldEscape, hS, hRC, hot, hph0, MidTrack.set] using hEsc
  | auditStep d idx =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    have hSt : 1 ≤ (s1.simRecv sender otId).stage ∧ (s1.simRecv sender otId).stage ≤ 11 := by
      simp [hph1, SimRecvPhase.stage]
    have hTr : sim' = s1.setRecv sender otId .aborted ∨ sim' = s1 →
        updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.recvStep sender otId))) sim sim' track =
          track := fun h => by
      rcases h with rfl | rfl <;>
        simp [updateTrack, hRC, hot, updateTrackRecvStep, hph0, hph1, ComOTSimState.setRecv,
          MidTrack.set_self_eq]
    simp only [hph1] at hx
    refine runWith_recv_check _ _ _ hInv1 hRC hot hSt hx (fun _ h => hTr (Or.inl h))
      (fun _ _ h => hTr (Or.inr h)) fun _ _ hx => ?_
    cases hcs : (s1.simHCom.hcom.bank sender).opened
        [cSSlot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2] with
    | none =>
      simp only [hcs, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
      rcases hx with ⟨⟨_, rfl⟩, rfl⟩
      exact (hTr (Or.inr rfl)).symm ▸ hInv1
    | some cSVal =>
      simp only [hcs] at hx
      refine runWith_recv_check _ _ _ hInv1 hRC hot hSt hx (fun _ h => hTr (Or.inl h))
        (fun _ _ h => hTr (Or.inr h)) fun _ _ hx => runWith_recv_opt2 _ _ _ hInv1 hx
          (fun _ h => hTr (Or.inr h)) fun a0Val a1Val ha0 ha1 hx => ?_
      obtain ⟨bAud, yAud, hInfo, ⟨hMatch, rfl, hSim'⟩ | ⟨rfl, rfl⟩⟩ := runWith_recvStep_auditStep hx
      · rw [show updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.recvStep sender otId))) sim sim'
            track = track.set sender otId (updateTrackRecvStep C (cap κ) κ sender otId s1 sim'
              (track sender otId)) by
          simp only [updateTrack, hRC, not_false_eq_true, hot, and_self, ↓reduceIte,
            updateTrackRecvStep, hph0, hph1, hH1]]
        subst hSim'
        exact goodInv_recvStep_auditStep hInv1 hRC hot hph1 hcs ha0 ha1 hInfo hMatch
      · have hdec := decodePair_lt (by
          simpa [hph1] using (hInv1.recvSlot sender hRC otId hot).idxBounds)
        let cBit := cSVal ^^ d.cRBits idx
        let lb := [bSlot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2 cBit]
        let ly := [ySlot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2 cBit]
        let s2 := (s1.openSlot (1 - sender) lb bAud).openSlot (1 - sender) ly yAud
        let op1 := Function.update (s1.simHCom.hcom.bank (1 - sender)).opened lb (some bAud)
        have hM1 := openUpdate_meta_recvWindow (c := cap κ) (κ := κ) (otId := otId)
          (op := (s1.simHCom.hcom.bank (1 - sender)).opened) (l0 := lb) (v := bAud)
          ⟨_, List.mem_singleton_self _⟩
          (fun _ hx => List.mem_singleton.mp hx ▸ bSlot_in_recvWindow hdec.1 hdec.2 cBit)
        have hM2 := openUpdate_meta_recvWindow (c := cap κ) (κ := κ) (otId := otId) (op := op1)
          (l0 := ly) (v := yAud) ⟨_, List.mem_singleton_self _⟩
          (fun _ hx => List.mem_singleton.mp hx ▸ ySlot_in_recvWindow hdec.1 hdec.2 cBit)
        have hG := goodInv_recv_abort hInv1 hRC hot (by simp [hph1]) (fun _ _ _ => by simp [hph1])
          (by simp [hph1]) (op' := Function.update op1 ly (some yAud))
          (sim' := s2.setRecv sender otId .aborted) (by simp [ComOTSimState.setRecv])
          (fun s' ot' hne => setRecv_ne s2 sender s' otId ot' _ hne)
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (by simp only [s2, op1, ComOTSimState.setRecv, openSlot_bank_self])
          (fun q hq => by simp only [s2, ComOTSimState.setRecv, openSlot_bank_ne _ hq])
          (fun l hl => (hM2.1 l hl).trans (hM1.1 l hl)) (fun l hl => hM2.2.1 l (hM1.2.1 l hl))
          (fun l hl => by
            dsimp only [op1]
            rw [Function.update_of_ne (fun h => hl (by simp [h, ly])),
              Function.update_of_ne (fun h => hl (by simp [h, lb]))])
          (fun ot' hne l hRec => (hM2.2.2.1 ot' hne l hRec).trans (hM1.2.2.1 ot' hne l hRec))
          (fun ot' l hSnd => (hM2.2.2.2 ot' l hSnd).trans (hM1.2.2.2 ot' l hSnd))
        simpa [updateTrack, hRC, hot, updateTrackRecvStep, hph0, ComOTSimState.setRecv,
          MidTrack.set_self_eq, s2] using hG
  | stage1Init d =>
    rw [hTrNoop _ hph1 trivial]
    exact runWith_pure_goodInv (by simpa only [hph1] using hx)
      (goodInv_recvStep_stage1Init hInv1 hRC (hNotIdleHot (by simp [hph1])) hph1)
  | stage1Delta d idx =>
    obtain ⟨deltaVal, hEq, rfl⟩ := runWith_sample_pure_mem (by simpa only [hph1] using hx)
    rcases Prod.mk.inj hEq with ⟨_, rfl⟩
    have hot := hNotIdleHot (by simp [hph1])
    simp only [updateTrack, hRC, not_false_eq_true, hot, and_self, ↓reduceIte,
      updateTrackRecvStep, hSamePh _ hph1 (fun _ => by simp), ComOTSimState.setRecv,
      openSlot_bank_self, Function.update_self, Option.getD_some]
    exact goodInv_recvStep_stage1Delta hInv1 hRC hot deltaVal hph1
  | stage2Z d j =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    simp only [hph1] at hx
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte] at hx
      simp only [updateTrack, hRC, not_false_eq_true, hot, and_self, ↓reduceIte,
        updateTrackRecvStep, hph0, hj0, MidTrack.set_self_eq]
      exact runWith_pure_goodInv hx (by
        simpa [hj0, MidTrack.set_self_eq] using goodInv_recvStep_stage2Z hInv1 hRC hot false false
          hph1 (fun _ => ⟨rfl, rfl⟩) (fun h => by omega))
    · simp only [hj0, ↓reduceIte] at hx
      refine runWith_recv_check _ _ _ hInv1 hRC hot (by simp [hph1, SimRecvPhase.stage]) hx
        (fun hAb _ => by
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hAb
          rcases hAb with ⟨h, _⟩ | ⟨h, _⟩ <;>
            simp [updateTrack, hRC, hot, updateTrackRecvStep, hph0, hj0, ← hH1, h,
              MidTrack.set_self_eq])
        (fun _ hDel _ => by
          simp [updateTrack, hRC, hot, updateTrackRecvStep, hph0, hj0, ← hH1, hDel,
            MidTrack.set_self_eq])
        fun _ hDel hx =>
          runWith_recv_opt2 _ _ _ hInv1 hx
            (fun hNone _ => hNone.elim
              (fun hd0 => by
                simp [updateTrack, hRC, hot, updateTrackRecvStep, hph0, hj0, ← hH1, hDel, hd0,
                  MidTrack.set_self_eq])
              fun hd1 => by
                simp [updateTrack, hRC, hot, updateTrackRecvStep, hph0, hj0, ← hH1, hDel, hd1,
                  MidTrack.set_self_eq])
            fun d0 d1 hd0 hd1 hx => by
              simp only [updateTrack, hRC, not_false_eq_true, hot, and_self, ↓reduceIte,
                updateTrackRecvStep, hph0, hj0, ← hH1, hDel, hd0, hd1]
              exact runWith_pure_goodInv hx (by
                simpa [hj0] using goodInv_recvStep_stage2Z hInv1 hRC hot d0 d1 hph1
                  (fun h => absurd h hj0) (fun _ => ⟨hd0, hd1⟩))
  | stage2Circ d g =>
    have hot := hNotIdleHot (by simp [hph1])
    have hg : g < (majCircuit κ).gates.length := by
      simpa [hph1] using (hInv1.recvSlot sender hRC otId hot).idxBounds
    rw [hTrNoop _ hph1 trivial]
    simp only [hph1, List.getElem?_eq_getElem hg] at hx
    exact runWith_pure_goodInv hx (goodInv_recvStep_stage2Circ hInv1 hRC hot hph1 hg)
  | stage6OpenD d =>
    obtain ⟨dBit, hEq, rfl⟩ := runWith_sample_pure_mem (by simpa only [hph1] using hx)
    rcases Prod.mk.inj hEq with ⟨_, rfl⟩
    have hot := hNotIdleHot (by simp [hph1])
    simp only [updateTrack, hRC, not_false_eq_true, hot, and_self, ↓reduceIte,
      updateTrackRecvStep, hSamePh _ hph1 (fun _ => by simp), ComOTSimState.setRecv,
      openSlot_bank_self, Function.update_self, Option.getD_some]
    exact goodInv_recvStep_stage6OpenD hInv1 hRC hot dBit hph1

/-- `midInv` is preserved under outer `recvFinish` queries. -/
theorem midInv_step_recvFinish (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (otId slot0 slot1 : ℕ) (s : (comOTMidMachine cap otCap κ C).State)
    (hs : midInv cap otCap κ C s)
    (y : RoutedNetR ComOTOutput ComOTFullNetR × (comOTMidMachine cap otCap κ C).State)
    (hy : y ∈ (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle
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
    have hot : otId < otCap κ := by_contra fun hge => by
      rw [(hInv1.outOfRangeIdle sender otId (by omega)).2.1] at hph1
      cases hph1
    simp only [hph1] at hx
    by_cases hCond : (decide (slot0 < cap κ) && decide (slot1 < cap κ) &&
        (if sender ∈ C then true else
          s1.simSenderAnn sender otId == some ⟨slot0, slot1, d.slotOut⟩)) = true
    · simp only [hCond, ↓reduceIte] at hx
      refine runWith_recv_check _ _ _ hInv1 hRC hot (by simp [hph1, SimRecvPhase.stage]) hx
        (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ hDel hx =>
        runWith_recv_opt2 _ _ _ hInv1 hx (fun _ _ => rfl) fun e0 e1 he0 _ hx => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond hDel
      have hAuth : sender ∉ C → s1.simSenderAnn sender otId = some ⟨slot0, slot1, d.slotOut⟩ :=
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
            (finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1) (if ok then e0 else !e0)
          return (ComOTNetR.ack, s3.setRecv sender otId (.done slot0 slot1 d.slotOut))) ideal =
        (ProbOracleComp.runWith (idealPureOracle C) (do
          let _ ← if sender ∈ C then
              queryNet (.inl (sender, .comOTSend otId slot0 slot1 d.slotOut))
            else pure (.inl none)
          let _ ← queryNet (.inr (.deliverRecvOT sender otId))
          let rMatch ← queryNet (.inr (.commitOutOT sender otId))
          pure (match rMatch with | .inr (.outMatch (some b)) => b | _ => true))
          ideal).map fun (ok, id') =>
            let s2 := if ((s1.simHCom.hcom.bank (1 - sender)).bits d.slotOut).isNone then
                s1.commitSlot (1 - sender) d.slotOut false else s1
            let s3 := s2.openSlot (1 - sender)
              (finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1) (if ok then e0 else !e0)
            ((ComOTNetR.ack, s3.setRecv sender otId (.done slot0 slot1 d.slotOut)), id') := by
        by_cases hSC : sender ∈ C <;>
          simp only [hSC, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
            PMF.map_bind, PMF.pure_bind, PMF.pure_map]
      erw [hAssoc, hCommit, PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
      rcases hx with ⟨⟨_, rfl⟩, rfl⟩
      refine goodInv_recvFinish_step
        (z := if ((ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotC).getD false then
            ((ideal.hcomAnd.hcom.bank sender).bits slot1).getD false
          else ((ideal.hcomAnd.hcom.bank sender).bits slot0).getD false)
        hInv1 hRC hot hCond.1.1 hCond.1.2 hph1 hAuth hDel.1.1.1 hDel.1.1.2 he0
        (by cases (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut <;>
          simp [ComOTState.setOT, hInv1.otCapEq])
        (by cases (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut <;> rfl)
        (by cases (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut <;>
          simp [ComOTState.setOT, Function.update_of_ne (show sender ≠ 1 - sender by omega)])
        (by cases (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut <;> simp [ComOTState.setOT])
        (by cases (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut <;> simp [ComOTState.setOT])
        (fun s2 ot2 hne => by
          cases (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut <;>
            exact setOT_ne ideal sender s2 otId ot2 _ hne)
        fun hOk => by
          cases hB : (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut with
          | none => simp [ComOTState.setOT]
          | some b' =>
            simp only [hB, decide_eq_true_eq] at hOk
            simp [ComOTState.setOT, hB, hOk]
    · exact runWith_pure_goodInv (by simpa only [hCond, Bool.false_eq_true, ↓reduceIte] using hx)
        hInv1
  | _ => exact runWith_pure_goodInv (by simpa only [hph1] using hx) hInv1

/-! ### Master inductive invariant theorem `midInv_step` -/

/-- **Master inductive invariant of `comOTMidMachine`:** `midInv` is preserved across every step
of `comOTMidMachine cap otCap κ C`. -/
theorem midInv_step (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × ComOTInput) ⊕ RoutedNetQ 2 ComOTInput ComOTFullNetQ)
    (s : (comOTMidMachine cap otCap κ C).State) (hs : midInv cap otCap κ C s)
    (y : execSpec 2 ComOTInput ComOTOutput
        (RoutedNetQ 2 ComOTInput ComOTFullNetQ) (RoutedNetR ComOTOutput ComOTFullNetR) q ×
      (comOTMidMachine cap otCap κ C).State)
    (hy : y ∈ (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle q).run s)).support) :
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
