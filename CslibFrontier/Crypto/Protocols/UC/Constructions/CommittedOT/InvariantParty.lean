/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantFrame
-- Internal CommittedOT proof modules: reads unexposed definitions and private proof lemmas.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Protocol
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Simulator
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Steps
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Tape
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MidMachine
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Invariant
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantFrame

/-!
# Invariant Preservation: Honest Party Inputs (`.inl (i, x)`)

This internal proof-support module proves `midInv_step_inl`, establishing that `midInv` is
preserved under all honest party-port inputs to `fComOT` (`commit`, `openLin`, `proveAnd`,
`comOTSend`, `comOTRecv`, and read-only queries).
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### `commit`, `openLin`, and `proveAnd` party inputs -/

private theorem bankRel_partyInput_commit {C : Finset (Fin 2)} {c oc κ : ℕ} {i : Fin 2}
    {sim : ComOTSimState} {ideal : ComOTState} (hbI : BankRel C c oc κ i sim ideal)
    (hi : i ∉ C) {id : ℕ} (hid : id < c) (b : Bool)
    (hNone : (ideal.hcomAnd.hcom.bank i).bits id = none) :
    let b' : HComState :=
      { ideal.hcomAnd.hcom.bank i with
        bits := Function.update (ideal.hcomAnd.hcom.bank i).bits id (some b) }
    let ideal' : ComOTState :=
      { ideal with
        hcomAnd := { ideal.hcomAnd with
          hcom := { bank := Function.update ideal.hcomAnd.hcom.bank i b' } } }
    BankRel C c oc κ i sim ideal' := by
  intro b' ideal'
  have hEq : ideal'.hcomAnd.hcom.bank i = b' := by simp [ideal']
  have hExt : ∀ j, ((ideal.hcomAnd.hcom.bank i).bits j).isSome = true →
      (ideal'.hcomAnd.hcom.bank i).bits j = (ideal.hcomAnd.hcom.bank i).bits j := fun j hj => by
    rw [hEq]
    exact Function.update_of_ne (fun h => by subst h; simp [hNone] at hj) _ _
  refine
    { simCap := hbI.simCap, idealCap := by rw [hEq]; exact hbI.idealCap
      abortedEq := by simpa only [hEq] using hbI.abortedEq
      comDelUser := fun j hj => by simpa only [hEq] using hbI.comDelUser j hj
      openDelUser := fun l hl => by simpa only [hEq] using hbI.openDelUser l hl
      simBitsLt := hbI.simBitsLt
      idealBitsLt := fun j hj => by
        rw [hEq] at hj
        dsimp only [b'] at hj
        by_cases hji : j = id
        · subst hji
          exact hid
        · rw [Function.update_of_ne hji] at hj
          exact hbI.idealBitsLt j hj
      comDelBits := hbI.comDelBits, openDelOpened := hbI.openDelOpened
      idealComDelBits := fun j hj => by
        rw [hEq] at hj
        have h1 := hbI.idealComDelBits j hj
        rw [hExt j h1]
        exact h1
      idealOpenDelOpened := fun l hl => by
        rw [hEq] at hl ⊢
        exact hbI.idealOpenDelOpened l hl
      idealOpenedXor := realOpenedXor_of_bits_ext hbI.idealOpenedXor hExt
        (fun l v h => Or.inl (by rw [hEq] at h; exact h))
      corruptBits := fun hC => absurd hC hi, corruptOpened := fun hC => absurd hC hi
      corruptOpenedXor := fun hC => absurd hC hi, corruptAndHolds := fun hC => absurd hC hi
      corruptAndUser := fun hC => absurd hC hi
      honestBitsSub := fun _ j hj hSome => by
        have h1 := hbI.honestBitsSub hi j hj hSome
        rw [hExt j h1]
        exact h1
      honestOpenedSub := fun _ l v hl hv => by
        rw [hEq]
        exact hbI.honestOpenedSub hi l v hl hv
      honestAndUser := hbI.honestAndUser
      honestScratchBits := hbI.honestScratchBits }

private theorem goodInv_partyInput_commit {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {i : Fin 2} (hi : i ∉ C)
    (id : ℕ) (b : Bool) :
    GoodInv C cap otCap κ sim (ideal.stepInput i (.commit id b)).2 track := by
  have hbI := hInv.bankRel i
  simp only [ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepSender, hbI.idealCap]
  by_cases hcond : (id < cap κ && ((ideal.hcomAnd.hcom.bank i).bits id).isNone) = true
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hcond
    obtain ⟨hid, hNone⟩ := hcond
    let b' : HComState :=
      { ideal.hcomAnd.hcom.bank i with
        bits := Function.update (ideal.hcomAnd.hcom.bank i).bits id (some b) }
    let ideal' : ComOTState :=
      { ideal with
        hcomAnd := { ideal.hcomAnd with
          hcom := { bank := Function.update ideal.hcomAnd.hcom.bank i b' } } }
    have hCap' : b' = { ideal.hcomAnd.hcom.bank i with
        cap := cap κ, bits := Function.update (ideal.hcomAnd.hcom.bank i).bits id (some b) } := by
      simp [b', hbI.idealCap]
    rw [← hCap']
    change GoodInv C cap otCap κ sim ideal' track
    have hIdB_ext : ∀ q j, ((ideal.hcomAnd.hcom.bank q).bits j).isSome = true →
        (ideal'.hcomAnd.hcom.bank q).bits j = (ideal.hcomAnd.hcom.bank q).bits j := by
      intro q j hj; by_cases hqi : q = i
      · subst hqi; simp only [ideal', b', Function.update_self]
        exact Function.update_of_ne (fun h => by subst h; simp [hNone] at hj) _ _
      · simp [ideal', Function.update_of_ne hqi]
    refine
      { otCapEq := hInv.otCapEq
        bankRel := fun q => by
          by_cases hqi : q = i
          · subst hqi; exact bankRel_partyInput_commit hbI hi hid b hNone
          · exact (hInv.bankRel q).congr rfl (by simp [ideal', Function.update_of_ne hqi])
              rfl rfl rfl rfl
        fotRel := hInv.fotRel
        senderSlot := fun s hs ot hot =>
          (hInv.senderSlot s hs ot hot).of_bank_monotone rfl rfl rfl rfl (fun _ _ _ => rfl) rfl rfl
            (hIdB_ext s) (hIdB_ext (1 - s)) (fun _ _ => rfl) (fun _ _ _ _ ho => ho)
            (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ h => h)
            (fun hC hPast => corruptRecv_uSlot_isSome hInv hs hC hot hPast)
        recvSlot := fun s hr ot hot =>
          (hInv.recvSlot s hr ot hot).of_bank_monotone rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl rfl
            (hIdB_ext (1 - s)) (fun _ _ => rfl) (fun _ _ _ ho => ho) (fun _ _ => rfl)
            (fun _ _ hy => hy)
        corruptSenderIdle := hInv.corruptSenderIdle, corruptRecvIdle := hInv.corruptRecvIdle
        outOfRangeIdle := hInv.outOfRangeIdle }
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]; exact hInv

private theorem bankRel_partyInput_openLin {C : Finset (Fin 2)} {c oc κ : ℕ} {i : Fin 2}
    {sim : ComOTSimState} {ideal : ComOTState} (hbI : BankRel C c oc κ i sim ideal)
    (hi : i ∉ C) (ids : List ℕ) (hall : (ideal.hcomAnd.hcom.bank i).allCommitted ids = true) :
    let b' : HComState :=
      { ideal.hcomAnd.hcom.bank i with
        opened := Function.update (ideal.hcomAnd.hcom.bank i).opened ids
          (some (xorBits (ideal.hcomAnd.hcom.bank i).bits ids)) }
    let ideal' : ComOTState :=
      { ideal with
        hcomAnd := { ideal.hcomAnd with
          hcom := { bank := Function.update ideal.hcomAnd.hcom.bank i b' } } }
    BankRel C c oc κ i sim ideal' := by
  intro b' ideal'
  have hEq : ideal'.hcomAnd.hcom.bank i = b' := by simp [ideal']
  refine
    { simCap := hbI.simCap, idealCap := by rw [hEq]; exact hbI.idealCap
      abortedEq := by simpa only [hEq] using hbI.abortedEq
      comDelUser := fun j hj => by simpa only [hEq] using hbI.comDelUser j hj
      openDelUser := fun l hl => by simpa only [hEq] using hbI.openDelUser l hl
      simBitsLt := hbI.simBitsLt
      idealBitsLt := fun j hj => by
        rw [hEq] at hj
        exact hbI.idealBitsLt j hj
      comDelBits := hbI.comDelBits, openDelOpened := hbI.openDelOpened
      idealComDelBits := fun j hj => by
        rw [hEq] at hj ⊢
        exact hbI.idealComDelBits j hj
      idealOpenDelOpened := fun l hl => by
        rw [hEq] at hl ⊢
        dsimp only [b'] at hl ⊢
        by_cases hli : l = ids
        · subst hli
          simp
        · rw [Function.update_of_ne hli]
          exact hbI.idealOpenDelOpened l hl
      idealOpenedXor := fun l v hv => by
        rw [hEq] at hv ⊢
        dsimp only [b'] at hv ⊢
        by_cases hli : l = ids
        · subst hli
          simp only [Function.update_self, Option.some.injEq] at hv
          subst hv
          exact ⟨hall, rfl⟩
        · rw [Function.update_of_ne hli] at hv
          exact hbI.idealOpenedXor l v hv
      corruptBits := fun hC => absurd hC hi, corruptOpened := fun hC => absurd hC hi
      corruptOpenedXor := fun hC => absurd hC hi, corruptAndHolds := fun hC => absurd hC hi
      corruptAndUser := fun hC => absurd hC hi
      honestBitsSub := fun _ j hj h => by simpa only [hEq] using hbI.honestBitsSub hi j hj h
      honestOpenedSub := fun _ l v hl hv => by
        rw [hEq]
        dsimp only [b']
        by_cases hli : l = ids
        · subst hli
          simp [(hbI.idealOpenedXor l v (hbI.honestOpenedSub hi l v hl hv)).2]
        · rw [Function.update_of_ne hli]
          exact hbI.honestOpenedSub hi l v hl hv
      honestAndUser := hbI.honestAndUser, honestScratchBits := hbI.honestScratchBits }

private theorem goodInv_partyInput_openLin {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {i : Fin 2} (hi : i ∉ C) (ids : List ℕ) :
    GoodInv C cap otCap κ sim (ideal.stepInput i (.openLin ids)).2 track := by
  have hbI := hInv.bankRel i
  simp only [ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepSender]
  by_cases hall : (ideal.hcomAnd.hcom.bank i).allCommitted ids = true
  · simp only [hall, ↓reduceIte]
    let b' : HComState :=
      { ideal.hcomAnd.hcom.bank i with
        opened := Function.update (ideal.hcomAnd.hcom.bank i).opened ids
          (some (xorBits (ideal.hcomAnd.hcom.bank i).bits ids)) }
    let ideal' : ComOTState :=
      { ideal with
        hcomAnd := { ideal.hcomAnd with
          hcom := { bank := Function.update ideal.hcomAnd.hcom.bank i b' } } }
    change GoodInv C cap otCap κ sim ideal' track
    have hIdBits : ∀ p, (ideal'.hcomAnd.hcom.bank p).bits = (ideal.hcomAnd.hcom.bank p).bits :=
      fun p => by by_cases hpi : p = i <;> simp [ideal', b', hpi]
    refine
      { otCapEq := hInv.otCapEq
        bankRel := fun q => by
          by_cases hqi : q = i
          · subst hqi; exact bankRel_partyInput_openLin hbI hi ids hall
          · exact (hInv.bankRel q).congr rfl (by simp [ideal', Function.update_of_ne hqi])
              rfl rfl rfl rfl
        fotRel := hInv.fotRel
        senderSlot := fun s hs ot hot =>
          (hInv.senderSlot s hs ot hot).of_bank_monotone rfl rfl rfl rfl (fun _ _ _ => rfl) rfl rfl
            (fun j _ => congrFun (hIdBits s) j) (fun j _ => congrFun (hIdBits (1 - s)) j)
            (fun _ _ => rfl) (fun _ _ _ _ ho => ho) (fun _ _ _ => rfl) (fun _ _ => rfl)
            (fun _ _ _ _ h => h) (fun hC hPast => corruptRecv_uSlot_isSome hInv hs hC hot hPast)
        recvSlot := fun s hr ot hot =>
          (hInv.recvSlot s hr ot hot).of_bank_monotone rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl rfl
            (fun j _ => congrFun (hIdBits (1 - s)) j) (fun _ _ => rfl) (fun _ _ _ ho => ho)
            (fun _ _ => rfl) (fun _ _ hy => hy)
        corruptSenderIdle := hInv.corruptSenderIdle, corruptRecvIdle := hInv.corruptRecvIdle
        outOfRangeIdle := hInv.outOfRangeIdle }
  · simp only [hall, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]; exact hInv

private theorem goodInv_partyInput_proveAnd {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {i : Fin 2} (hi : i ∉ C)
    (idA idB idD : ℕ) :
    GoodInv C cap otCap κ sim (ideal.stepInput i (.proveAnd idA idB idD)).2 track := by
  have hbI := hInv.bankRel i
  simp only [ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput]
  by_cases hcond : (ideal.hcomAnd.andSlots i idD = AndSlotState.idle) ∧
      ideal.hcomAnd.andHolds i idA idB idD = true
  · obtain ⟨hIdle, hHolds⟩ := hcond
    simp only [hIdle, hHolds, decide_true, ↓reduceIte, Bool.and_true]
    refine
      { otCapEq := hInv.otCapEq
        bankRel := fun q => by
          by_cases hqi : q = i
          · subst hqi
            refine
              { simCap := hbI.simCap, idealCap := hbI.idealCap, abortedEq := hbI.abortedEq
                comDelUser := hbI.comDelUser, openDelUser := hbI.openDelUser
                simBitsLt := hbI.simBitsLt, idealBitsLt := hbI.idealBitsLt
                comDelBits := hbI.comDelBits, openDelOpened := hbI.openDelOpened
                idealComDelBits := hbI.idealComDelBits, idealOpenDelOpened := hbI.idealOpenDelOpened
                idealOpenedXor := hbI.idealOpenedXor, corruptBits := hbI.corruptBits
                corruptOpened := hbI.corruptOpened, corruptOpenedXor := hbI.corruptOpenedXor
                corruptAndHolds := fun hC => absurd hC hi, corruptAndUser := fun hC => absurd hC hi
                honestBitsSub := hbI.honestBitsSub, honestOpenedSub := hbI.honestOpenedSub
                honestAndUser := fun _ idD' hid' => by
                  by_cases heq : idD' = idD
                  · subst heq; have hOld := hbI.honestAndUser hi idD' hid'
                    simp only [HComAndState.setAnd, Function.update_self, reduceCtorEq, iff_false]
                    refine ⟨fun a b h => ?_, fun h => ?_, fun a b h => ?_⟩
                    · rw [(hOld.1 a b).mp h] at hIdle; cases hIdle
                    · rw [hOld.2.1.mp h] at hIdle; cases hIdle
                    · rw [hOld.2.2 a b h] at hIdle; cases hIdle
                  · simp only [HComAndState.setAnd, Function.update_self,
                      Function.update_of_ne heq]
                    exact hbI.honestAndUser hi idD' hid'
                honestScratchBits := hbI.honestScratchBits }
          · exact (hInv.bankRel q).congr rfl rfl rfl
              (by simp [HComAndState.setAnd, Function.update_of_ne hqi]) rfl rfl
        fotRel := hInv.fotRel
        senderSlot := fun s hs ot hot =>
          (hInv.senderSlot s hs ot hot).of_bank_monotone rfl rfl rfl rfl (fun _ _ _ => rfl) rfl rfl
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ ho => ho)
            (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ h => h)
            (fun hC hPast => corruptRecv_uSlot_isSome hInv hs hC hot hPast)
        recvSlot := fun s hr ot hot =>
          (hInv.recvSlot s hr ot hot).of_bank_monotone rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl rfl
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ ho => ho) (fun _ _ => rfl)
            (fun _ _ hy => hy)
        corruptSenderIdle := hInv.corruptSenderIdle, corruptRecvIdle := hInv.corruptRecvIdle
        outOfRangeIdle := hInv.outOfRangeIdle }
  · split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h hcond
    · exact hInv

/-! ### `comOTSend` and `comOTRecv` party inputs -/

private theorem senderSlotInv_partyInput_comOTSend {C : Finset (Fin 2)} {c oc κ : ℕ} {i : Fin 2}
    {otId slot0 slot1 slotOut : ℕ} {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hS0 : SenderSlotInv C c oc κ i otId sim ideal track)
    (hs0 : slot0 < c) (hs1 : slot1 < c) (hsOut : slotOut < c)
    (hSubNone : (ideal.otSlots i otId).senderSub = none)
    (hb0 : ((ideal.hcomAnd.hcom.bank i).bits slot0).isSome = true)
    (hb1 : ((ideal.hcomAnd.hcom.bank i).bits slot1).isSome = true) :
    let ideal' := ideal.setOT i otId
      { ideal.otSlots i otId with senderSub := some ⟨slot0, slot1, slotOut⟩ }
    SenderSlotInv C c oc κ i otId sim ideal' track := by
  intro ideal'
  have hAnnNone : sim.simSenderAnn i otId = none := by
    cases ha : sim.simSenderAnn i otId
    · rfl
    · have := (hS0.annMatch _ ha).1
      rw [hSubNone] at this
      cases this
  have hIdle0 : sim.simSender i otId = .idle := hS0.idleIff.mpr hAnnNone
  have hDelF : (ideal.otSlots i otId).senderDelivered = false := by
    cases hd : (ideal.otSlots i otId).senderDelivered
    · rfl
    · exfalso
      have := hS0.delHasSub hd
      simp [hSubNone] at this
  refine
    { annMatch := fun _ h => by rw [hAnnNone] at h; cases h
      idealSubValid := fun sub h => by
        simp only [ideal', ComOTState.setOT, Function.update_self, Option.some.injEq] at h
        subst h
        exact ⟨hs0, hs1, hsOut, hb0, hb1⟩
      idleIff := hS0.idleIff, dataSub := fun _ h => by
        rw [hIdle0] at h
        cases h
      doneIff := fun _ _ => by simp [hIdle0, ideal', ComOTState.setOT, hDelF]
      delHasSub := fun h => by simp [ideal', ComOTState.setOT, hDelF] at h
      abortedIff := by
        simp only [ideal', ComOTState.setOT, Function.update_self]
        exact hS0.abortedIff
      notBothDoneAborted := fun h => by simp [ideal', ComOTState.setOT, hDelF] at h
      idxBounds := hS0.idxBounds, sOpenedCoinEq := hS0.sOpenedCoinEq
      sOpenedAlignEq := hS0.sOpenedAlignEq, sOpenedEEq := hS0.sOpenedEEq
      sAlignZero := hS0.sAlignZero, trackDataMatch := hS0.trackDataMatch
      waitFinalMatch := fun _ _ _ _ h => by
        rw [hIdle0] at h
        cases h
      noEscapeRecv := hS0.noEscapeRecv, afterWaitRecvRot := hS0.afterWaitRecvRot
      rFailedAnyWitness := hS0.rFailedAnyWitness
      corruptRecvDeltaOpened := hS0.corruptRecvDeltaOpened, pivotValid := hS0.pivotValid
      corruptRecvCoinOpenTrack := hS0.corruptRecvCoinOpenTrack
      corruptRecvAudPassed := hS0.corruptRecvAudPassed
      corruptRecvNoFailAfterAudit := hS0.corruptRecvNoFailAfterAudit
      corruptRecvVerZ := hS0.corruptRecvVerZ, corruptRecvAlignMatch := hS0.corruptRecvAlignMatch
      corruptRecvVerCirc := hS0.corruptRecvVerCirc
      corruptRecvNoEarlySub := fun hC hSt => by
        simp only [ideal', ComOTState.setOT, Function.update_self]
        exact hS0.corruptRecvNoEarlySub hC hSt
      honestAudOpened := hS0.honestAudOpened, honestCSOpenDom := hS0.honestCSOpenDom
      honestCRSync := hS0.honestCRSync, noEarlyEOpen := hS0.noEarlyEOpen
      honestEOpened := fun _ _ _ _ h => by
        rw [hIdle0] at h
        cases h
      honestAlignOpenDom := hS0.honestAlignOpenDom
      honestEOpenDom := fun hNC surv0 delta0 br sl hsl v hv => by
        obtain ⟨hE, _⟩ := hS0.honestEOpenDom hNC surv0 delta0 br sl hsl v hv
        have hEF : (track i otId).sOpenedE = false := by simpa [hIdle0] using hS0.sOpenedEEq
        rw [hEF] at hE
        cases hE }

private theorem goodInv_partyInput_comOTSend {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {i : Fin 2} (hi : i ∉ C)
    (otId slot0 slot1 slotOut : ℕ) :
    GoodInv C cap otCap κ sim
      (ideal.stepInput i (.comOTSend otId slot0 slot1 slotOut)).2 track := by
  have hbI := hInv.bankRel i
  simp only [ComOTState.stepInput, hInv.otCapEq, hbI.idealCap]
  by_cases hcond : (otId < otCap κ && slot0 < cap κ && slot1 < cap κ && slotOut < cap κ &&
      (ideal.otSlots i otId).senderSub.isNone && ((ideal.hcomAnd.hcom.bank i).bits slot0).isSome &&
      ((ideal.hcomAnd.hcom.bank i).bits slot1).isSome) = true
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hcond
    obtain ⟨⟨⟨⟨⟨⟨hot, hs0⟩, hs1⟩, hsOut⟩, hSubNone⟩, hb0⟩, hb1⟩ := hcond
    let ideal' := ideal.setOT i otId
      { ideal.otSlots i otId with senderSub := some ⟨slot0, slot1, slotOut⟩ }
    have hS0 := hInv.senderSlot i hi otId hot
    have hOTNe : ∀ s1 ot1, s1 ≠ i ∨ ot1 ≠ otId → ideal'.otSlots s1 ot1 = ideal.otSlots s1 ot1 :=
      fun s1 ot1 hne => by
        dsimp only [ideal', ComOTState.setOT]
        exact update₂_of_ne ideal.otSlots i s1 otId ot1 _ hne
    refine
      { otCapEq := hInv.otCapEq
        bankRel := fun q => (hInv.bankRel q).congr rfl rfl rfl rfl rfl rfl
        fotRel := hInv.fotRel
        senderSlot := fun s' hs' ot1 hot1 => by
          by_cases hEq : s' = i ∧ ot1 = otId
          · rcases hEq with ⟨rfl, rfl⟩
            exact senderSlotInv_partyInput_comOTSend hS0 hs0 hs1 hsOut hSubNone hb0 hb1
          · exact (hInv.senderSlot s' hs' ot1 hot1).of_bank_monotone rfl rfl rfl rfl
              (fun _ _ _ => rfl) (hOTNe _ _ (by tauto)) rfl (fun _ _ => rfl) (fun _ _ => rfl)
              (fun _ _ => rfl) (fun _ _ _ _ ho => ho) (fun _ _ _ => rfl) (fun _ _ => rfl)
              (fun _ _ _ _ h => h) (fun hC hPast => corruptRecv_uSlot_isSome hInv hs' hC hot1 hPast)
        recvSlot := fun s' hr1 ot1 hot1 => by
          by_cases hEq : s' = i ∧ ot1 = otId
          · rcases hEq with ⟨rfl, rfl⟩
            have hR0 := hInv.recvSlot s' hr1 ot1 hot1
            have hRDelF : (ideal.otSlots s' ot1).recvDelivered = false := by
              cases hd : (ideal.otSlots s' ot1).recvDelivered
              · rfl
              · exfalso
                have := (hR0.delHasSub hd).1
                simp [hSubNone] at this
            exact { hR0 with
              annMatch := fun sub h => by
                simp only [ComOTState.setOT, Function.update_self]
                exact hR0.annMatch sub h
              idealSubValid := fun sub h => by
                simp only [ComOTState.setOT, Function.update_self] at h
                exact hR0.idealSubValid sub h
              dataSub := fun d h => by
                simp only [ComOTState.setOT, Function.update_self]
                exact hR0.dataSub d h
              doneIff := fun s0 s1' sl => by
                have h0 := hR0.doneIff s0 s1' sl
                simp only [ComOTState.setOT, Function.update_self, hRDelF, Bool.false_eq_true,
                  false_and, iff_false] at h0 ⊢
                exact h0
              doneHasOut := fun s0 s1' sl h => by
                simp only [ComOTState.setOT, Function.update_self]
                exact hR0.doneHasOut s0 s1' sl h
              delHasSub := fun h => by
                simp only [ComOTState.setOT, Function.update_self, hRDelF] at h
                cases h
              abortedIff := by
                simp only [ComOTState.setOT, Function.update_self]
                exact hR0.abortedIff
              notBothDoneAborted := by
                simp only [ComOTState.setOT, Function.update_self]
                exact hR0.notBothDoneAborted
              corruptSenderNoEarlySub := fun hC => absurd hC hi }
          · exact (hInv.recvSlot s' hr1 ot1 hot1).of_bank_monotone rfl rfl rfl rfl
              (fun _ _ _ _ => rfl) (hOTNe _ _ (by tauto)) rfl (fun _ _ => rfl) (fun _ _ => rfl)
              (fun _ _ _ ho => ho) (fun _ _ => rfl) (fun _ _ hy => hy)
        corruptSenderIdle := hInv.corruptSenderIdle, corruptRecvIdle := hInv.corruptRecvIdle
        outOfRangeIdle := fun s' ot1 hge => by
          have ho := hInv.outOfRangeIdle s' ot1 hge
          rw [hOTNe _ _ (Or.inr (by omega))]
          exact ho }
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact hInv

private theorem recvSlotInv_partyInput_comOTRecv {C : Finset (Fin 2)} {c oc κ : ℕ} {i : Fin 2}
    {otId slotC slotOut : ℕ} {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hR0 : RecvSlotInv C c oc κ (1 - i) otId sim ideal track)
    (hsC : slotC < c) (hsOut : slotOut < c)
    (hSubNone : (ideal.otSlots (1 - i) otId).recvSub = none)
    (hbC : ((ideal.hcomAnd.hcom.bank i).bits slotC).isSome = true) :
    let ideal' := ideal.setOT (1 - i) otId
      { ideal.otSlots (1 - i) otId with recvSub := some ⟨slotC, slotOut⟩ }
    RecvSlotInv C c oc κ (1 - i) otId sim ideal' track := by
  intro ideal'
  have hAnnNone : sim.simRecvAnn (1 - i) otId = none := by
    cases ha : sim.simRecvAnn (1 - i) otId
    · rfl
    · have := (hR0.annMatch _ ha).1
      rw [hSubNone] at this
      cases this
  have hIdle0 : sim.simRecv (1 - i) otId = .idle := hR0.idleIff.mpr hAnnNone
  have hDelF : (ideal.otSlots (1 - i) otId).recvDelivered = false := by
    cases hd : (ideal.otSlots (1 - i) otId).recvDelivered
    · rfl
    · exfalso
      have := hR0.delHasSub hd
      simp [hSubNone] at this
  refine
    { annMatch := fun _ h => by rw [hAnnNone] at h; cases h
      idealSubValid := fun sub h => by
        simp only [ideal', ComOTState.setOT, Function.update_self, Option.some.injEq] at h
        subst h
        exact ⟨hsC, hsOut, by rw [fin2_sub_self]; exact hbC⟩
      idleIff := hR0.idleIff, dataSub := fun _ h => by
        rw [hIdle0] at h
        cases h
      doneIff := fun _ _ _ => by simp [hIdle0, ideal', ComOTState.setOT, hDelF]
      doneHasOut := fun _ _ _ h => by
        rw [hIdle0] at h
        cases h
      delHasSub := fun h => by simp [ideal', ComOTState.setOT, hDelF] at h
      abortedIff := by
        simp only [ideal', ComOTState.setOT, Function.update_self]
        exact hR0.abortedIff
      notBothDoneAborted := fun h => by simp [ideal', ComOTState.setOT, hDelF] at h
      idxBounds := hR0.idxBounds, rCoinSentEq := hR0.rCoinSentEq, rAuditedEq := hR0.rAuditedEq
      rOpenedDeltaEq := hR0.rOpenedDeltaEq, rOpenedDEq := hR0.rOpenedDEq
      rAlignZero := hR0.rAlignZero, sentCoinRDom := hR0.sentCoinRDom
      trackDataMatch := hR0.trackDataMatch, noEscapeSend := hR0.noEscapeSend
      afterRotRecv := hR0.afterRotRecv, recvScratchHasSender := hR0.recvScratchHasSender
      afterWaitCoinS := hR0.afterWaitCoinS, corruptSendCoinTrack := hR0.corruptSendCoinTrack
      sFailedAnyWitness := hR0.sFailedAnyWitness
      corruptSendAudPassed := hR0.corruptSendAudPassed
      corruptSendNoFailAfterAudit := hR0.corruptSendNoFailAfterAudit
      corruptSenderNoEarlySub := fun hC hSt => by
        simp only [ideal', ComOTState.setOT, Function.update_self]
        exact hR0.corruptSenderNoEarlySub hC hSt
      honestPairSync := hR0.honestPairSync, rDeltaOpened := hR0.rDeltaOpened
      rDBitOpened := hR0.rDBitOpened, noEarlyFinalOpen := hR0.noEarlyFinalOpen
      rDeltaOpenDom := hR0.rDeltaOpenDom, rDOpenDom := hR0.rDOpenDom }

private theorem goodInv_partyInput_comOTRecv {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {i : Fin 2} (hi : i ∉ C)
    (otId slotC slotOut : ℕ) :
    GoodInv C cap otCap κ sim (ideal.stepInput i (.comOTRecv otId slotC slotOut)).2 track := by
  have hbI := hInv.bankRel i
  have hSubSelf : 1 - (1 - i) = i := fin2_sub_self i
  simp only [ComOTState.stepInput, hInv.otCapEq, hbI.idealCap]
  by_cases hcond : (otId < otCap κ && slotC < cap κ && slotOut < cap κ &&
      (ideal.otSlots (1 - i) otId).recvSub.isNone &&
      ((ideal.hcomAnd.hcom.bank i).bits slotC).isSome) = true
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hcond
    obtain ⟨⟨⟨⟨hot, hsC⟩, hsOut⟩, hSubNone⟩, hbC⟩ := hcond
    let ideal' := ideal.setOT (1 - i) otId
      { ideal.otSlots (1 - i) otId with recvSub := some ⟨slotC, slotOut⟩ }
    have hni : (1 - (1 - i)) ∉ C := by rwa [hSubSelf]
    have hR0 := hInv.recvSlot (1 - i) hni otId hot
    have hOTNe : ∀ s1 ot1, s1 ≠ 1 - i ∨ ot1 ≠ otId →
        ideal'.otSlots s1 ot1 = ideal.otSlots s1 ot1 := fun s1 ot1 hne => by
      dsimp only [ideal', ComOTState.setOT]
      exact update₂_of_ne ideal.otSlots (1 - i) s1 otId ot1 _ hne
    refine
      { otCapEq := hInv.otCapEq
        bankRel := fun q => (hInv.bankRel q).congr rfl rfl rfl rfl rfl rfl
        fotRel := hInv.fotRel
        senderSlot := fun s1 hs1 ot1 hot1 => by
          by_cases hEq : s1 = 1 - i ∧ ot1 = otId
          · rcases hEq with ⟨rfl, rfl⟩
            have hS0 := hInv.senderSlot (1 - i) hs1 ot1 hot1
            have hSDelF : (ideal.otSlots (1 - i) ot1).senderDelivered = false := by
              cases hd : (ideal.otSlots (1 - i) ot1).senderDelivered
              · rfl
              · exfalso
                have := (hS0.delHasSub hd).2
                simp [hSubNone] at this
            have hNotWF : ∀ d sl e0 e1, sim.simSender (1 - i) ot1 ≠ .waitFinal d sl e0 e1 :=
              fun d sl e0 e1 hwf => by
                have := ((hS0.waitFinalMatch d sl e0 e1 hwf).2.2.2.2 hni).1
                rw [hSubNone] at this
                cases this
            exact { hS0 with
              annMatch := fun sub h => by
                simp only [ComOTState.setOT, Function.update_self]
                exact hS0.annMatch sub h
              idealSubValid := fun sub h => by
                simp only [ComOTState.setOT, Function.update_self] at h
                exact hS0.idealSubValid sub h
              dataSub := fun d h => by
                simp only [ComOTState.setOT, Function.update_self]
                exact hS0.dataSub d h
              doneIff := fun sc sl => by
                have h0 := hS0.doneIff sc sl
                simp only [ComOTState.setOT, Function.update_self, hSDelF, Bool.false_eq_true,
                  false_and, iff_false] at h0 ⊢
                exact h0
              delHasSub := fun h => by
                simp only [ComOTState.setOT, Function.update_self, hSDelF] at h
                cases h
              abortedIff := by
                simp only [ComOTState.setOT, Function.update_self]
                exact hS0.abortedIff
              notBothDoneAborted := by
                simp only [ComOTState.setOT, Function.update_self]
                exact hS0.notBothDoneAborted
              waitFinalMatch := fun d sl e0 e1 h => absurd h (hNotWF d sl e0 e1)
              corruptRecvNoEarlySub := fun hC => absurd (hSubSelf ▸ hC) hi
              honestEOpenDom := fun hNC surv0 delta0 br sl hsl v hv => by
                simp only [ComOTState.setOT, Function.update_self]
                exact hS0.honestEOpenDom hNC surv0 delta0 br sl hsl v hv }
          · exact (hInv.senderSlot s1 hs1 ot1 hot1).of_bank_monotone rfl rfl rfl rfl
              (fun _ _ _ => rfl) (hOTNe _ _ (by tauto)) rfl (fun _ _ => rfl) (fun _ _ => rfl)
              (fun _ _ => rfl) (fun _ _ _ _ ho => ho) (fun _ _ _ => rfl) (fun _ _ => rfl)
              (fun _ _ _ _ h => h) (fun hC hPast => corruptRecv_uSlot_isSome hInv hs1 hC hot1 hPast)
        recvSlot := fun s1 hr1 ot1 hot1 => by
          by_cases hEq : s1 = 1 - i ∧ ot1 = otId
          · rcases hEq with ⟨rfl, rfl⟩
            exact recvSlotInv_partyInput_comOTRecv hR0 hsC hsOut hSubNone hbC
          · exact (hInv.recvSlot s1 hr1 ot1 hot1).of_bank_monotone rfl rfl rfl rfl
              (fun _ _ _ _ => rfl) (hOTNe _ _ (by tauto)) rfl (fun _ _ => rfl) (fun _ _ => rfl)
              (fun _ _ _ ho => ho) (fun _ _ => rfl) (fun _ _ hy => hy)
        corruptSenderIdle := hInv.corruptSenderIdle, corruptRecvIdle := hInv.corruptRecvIdle
        outOfRangeIdle := fun s1 ot1 hge => by
          have ho := hInv.outOfRangeIdle s1 ot1 hge
          rw [hOTNe _ _ (Or.inr (by omega))]
          exact ho }
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact hInv

/-- `midInv` is preserved under honest party-port inputs `.inl (i, x)`. -/
theorem midInv_step_inl (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : ComOTInput) (s : (comOTMidMachine cap otCap κ C).State)
    (hs : midInv cap otCap κ C s)
    (y : Option ComOTOutput × (comOTMidMachine cap otCap κ C).State)
    (hy : y ∈ (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle
      (.inl (i, x))).run s)).support) :
    midInv cap otCap κ C y.2 := by
  cases s with
  | escaped real =>
    exact midInv_escaped_step cap otCap κ C (.inl (i, x)) real y hy
  | good sim ideal track =>
    change y ∈ (Machine.closeEval (if i ∈ C then pure (none, MidState.good sim ideal track)
      else let res := ideal.stepInput i x; pure (res.1, MidState.good sim res.2 track))).support
      at hy
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, Machine.closeEval_pure] at hy
      erw [PMF.mem_support_pure_iff] at hy
      rw [hy]; exact hs
    · simp only [hi, ↓reduceIte, Machine.closeEval_pure] at hy
      erw [PMF.mem_support_pure_iff] at hy
      rw [hy]
      cases x with
      | commit id b => exact goodInv_partyInput_commit hs hi id b
      | openLin ids => exact goodInv_partyInput_openLin hs hi ids
      | proveAnd a b d => exact goodInv_partyInput_proveAnd hs hi a b d
      | comOTSend ot s0 s1 sO => exact goodInv_partyInput_comOTSend hs hi ot s0 s1 sO
      | comOTRecv ot sC sO => exact goodInv_partyInput_comOTRecv hs hi ot sC sO
      | queryCommit _ | queryOpen _ =>
        simpa only [ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput,
          HCom2State.stepInput, HComState.stepReceiver] using hs
      | queryAnd _ _ _ =>
        simp only [ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput]
        split_ifs
        · cases ideal.hcomAnd.andSlots (1 - i) _ <;> dsimp only <;>
            (try split_ifs) <;> simpa using hs
        · cases ideal.hcomAnd.andSlots (1 - i) _ <;> dsimp only <;>
            (try split_ifs) <;> simpa using hs
        · exact hs
        · exact hs
      | queryOT s ot =>
        simp only [ComOTState.stepInput]
        split_ifs
        · cases (ideal.otSlots s ot).senderSub <;> cases (ideal.otSlots s ot).recvSub <;> exact hs
        · exact hs
        · exact hs
        · cases (ideal.otSlots s ot).senderSub <;> cases (ideal.otSlots s ot).recvSub <;>
            cases (ideal.otSlots s ot).outputBit <;> exact hs
        · exact hs
        · exact hs

end Cslib.Crypto.Protocols.UC
