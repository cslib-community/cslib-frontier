/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantSenderBase
-- Internal CommittedOT proof modules: reads unexposed definitions and private proof lemmas.
import all CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment
import all CslibFrontier.Crypto.Protocols.UC.Functionality.CommittedOT
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MajorityCircuit
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Layout
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Protocol
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Simulator
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Steps
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Tape
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MidMachine
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Invariant
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantFrame
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantParty
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantSenderBase
import CslibFrontier.Tactic.UpdateSimp

/-!
# Mid-Machine Invariant Preservation: Honest-Receiver Transitions

This internal proof-support module proves `GoodInv` preservation for honest-receiver abort
(`goodInv_recv_abort`) and all ten non-terminal `simHandleRecvStep` phases (`rotChoose`, `rotRecv`,
`waitCoinS`, `coinSend`, `auditStep`, `stage1Init`, `stage1Delta`, `stage2Z`, `stage2Circ`, and
`stage6OpenD`), reusing shared frame lemmas (`goodInv_recv_frame`, `SenderSlotInv.of_recv_step`,
and `RecvSlotInv.of_step`).
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Receiver-side slot/list injectivity and disjointness helpers -/

private theorem bSlot_inj {c κ ot1 ot2 j1 j2 k1 k2 : ℕ} {s1 s2 : Bool}
    (hj1 : j1 < majWidth κ) (hk1 : k1 < privRep κ) (hj2 : j2 < majWidth κ) (hk2 : k2 < privRep κ)
    (h : bSlot c κ ot1 j1 k1 s1 = bSlot c κ ot2 j2 k2 s2) :
    ot1 = ot2 ∧ j1 = j2 ∧ k1 = k2 ∧ s1 = s2 := by
  have hr1 : rotIdx κ j1 k1 s1 < 2 * numPairs κ := by simpa [numRots] using rotIdx_lt hj1 hk1 s1
  have hr2 : rotIdx κ j2 k2 s2 < 2 * numPairs κ := by simpa [numRots] using rotIdx_lt hj2 hk2 s2
  have ho1 : 5 * numPairs κ + 2 * rotIdx κ j1 k1 s1 < comOTStride κ := by
    unfold comOTStride; omega
  have ho2 : 5 * numPairs κ + 2 * rotIdx κ j2 k2 s2 < comOTStride κ := by
    unfold comOTStride; omega
  have h' : otBase c κ ot1 + (5 * numPairs κ + 2 * rotIdx κ j1 k1 s1) =
      otBase c κ ot2 + (5 * numPairs κ + 2 * rotIdx κ j2 k2 s2) := by
    unfold bSlot at h; omega
  obtain ⟨hot, hoff⟩ := otBase_add_inj ho1 ho2 h'
  have hrot : rotIdx κ j1 k1 s1 = rotIdx κ j2 k2 s2 := by omega
  have hdec := congrArg (decodeRot κ) hrot
  rw [decodeRot_rotIdx hk1, decodeRot_rotIdx hk2] at hdec
  cases hdec
  exact ⟨hot, rfl, rfl, rfl⟩

private theorem list_ne_of_head_lt {c x0 : ℕ} {xs l0 : List ℕ}
    (hx0 : x0 < c) (h0 : ∀ x ∈ l0, c ≤ x) : x0 :: xs ≠ l0 := by
  intro hEq; have := h0 x0 (hEq ▸ List.mem_cons_self ..); omega

private theorem list_ne_of_exists_lt {c : ℕ} {l l0 : List ℕ}
    (h1 : ∃ x ∈ l, x < c) (h0 : ∀ y ∈ l0, c ≤ y) : l ≠ l0 := by
  intro hEq; subst hEq; obtain ⟨x, hx, hlt⟩ := h1; have := h0 x hx; omega

/-- The final Beaver opening list starts at `slotOut < c`, so it never collides with `dOpenList`. -/
theorem dOpenList_ne_finalCheck {c κ ot sc sOut sC : ℕ} (hsOut : sOut < c) (e0 e1 : Bool) :
    finalCheckList c κ ot sOut sC e0 e1 ≠ dOpenList c κ ot sc := by
  intro h
  have h0 := (List.cons.inj h).1
  unfold uSlot otBase at h0; omega

private theorem zCheckList_ne_delta (c κ ot : ℕ) (surv : ℕ → Bool) (j j' k' : ℕ)
    (d0 d1 side : Bool) :
    [bSlot c κ ot j' k' side, uSlot c κ ot] ≠ zCheckList c κ ot surv j d0 d1 := by
  intro h
  have hlen := congrArg List.length h
  have hpr : 4 ≤ privRep κ := by unfold privRep; omega
  simp only [zCheckList, blockYSlots, List.length_cons, List.length_append, List.length_map,
    List.length_range, List.length_nil] at hlen
  split_ifs at hlen <;> omega

private theorem circXorList_ne_delta (c κ ot dst : ℕ) (srcs : List ℕ) (j' k' : ℕ)
    (hj' : j' < majWidth κ) (hk' : k' < privRep κ) (side : Bool) :
    [bSlot c κ ot j' k' side, uSlot c κ ot] ≠ circXorList c κ ot dst srcs := by
  intro h
  have h0 := (List.cons.inj h).1
  have hr : rotIdx κ j' k' side < 2 * numPairs κ := by simpa [numRots] using rotIdx_lt hj' hk' side
  unfold bSlot majWireSlot zSlot circWireSlot at h0
  split_ifs at h0 <;> omega

private theorem dOpenList_ne_delta (c κ ot sc j' k' : ℕ) (hsc : sc < c) (side : Bool) :
    [bSlot c κ ot j' k' side, uSlot c κ ot] ≠ dOpenList c κ ot sc := by
  intro h
  have h1 := (List.cons.inj (List.cons.inj h).2).1
  unfold uSlot otBase at h1; omega

private theorem allUser_ne_of_exists_ge {c : ℕ} {l l0 : List ℕ}
    (hl : l.all (· < c) = true) (h0 : ∃ x ∈ l0, c ≤ x) : l ≠ l0 := by
  intro hEq; subst hEq
  obtain ⟨x, hx, hge⟩ := h0
  simp only [List.all_eq_true, decide_eq_true_eq] at hl
  have := hl x hx; omega

/-! ### Non-dependent `RecvSlotInv` condition helpers -/

private def recvIdxOk (κ : ℕ) : SimRecvPhase → Prop
  | .rotChoose _ idx | .rotRecv _ idx => idx < numRots κ
  | .waitCoinS _ idx | .coinSend _ idx | .auditStep _ idx | .stage1Delta _ idx => idx < numPairs κ
  | .stage2Z _ j => j < majWidth κ
  | .stage2Circ _ g => g < (majCircuit κ).gates.length
  | _ => True

private def recvCoinSentCond (κ : ℕ) (tr : SlotTrack) : SimRecvPhase → Prop
  | .idle | .rotChoose _ _ | .rotRecv _ _ | .waitCoinS _ _ => tr.rCoinSent = 0
  | .coinSend _ idx => tr.rCoinSent = idx
  | .aborted => tr.rCoinSent ≤ numPairs κ
  | _ => tr.rCoinSent = numPairs κ

private def recvAuditedCond (κ : ℕ) (tr : SlotTrack) : SimRecvPhase → Prop
  | .idle | .rotChoose _ _ | .rotRecv _ _ | .waitCoinS _ _ | .coinSend _ _ => tr.rAudited = 0
  | .auditStep _ idx => tr.rAudited = idx
  | .aborted => tr.rAudited ≤ numPairs κ
  | _ => tr.rAudited = numPairs κ

private def recvOpenedDeltaCond (κ : ℕ) (tr : SlotTrack) : SimRecvPhase → Prop
  | .idle | .rotChoose _ _ | .rotRecv _ _ | .waitCoinS _ _ | .coinSend _ _
  | .auditStep _ _ | .stage1Init _ => tr.rOpenedDelta = 0
  | .stage1Delta _ idx => tr.rOpenedDelta = idx
  | .aborted => tr.rOpenedDelta ≤ numPairs κ
  | _ => tr.rOpenedDelta = numPairs κ

private def recvOpenedDCond (tr : SlotTrack) : SimRecvPhase → Prop
  | .stage6Finish _ | .done _ _ _ => tr.rOpenedD = true
  | .aborted => True
  | _ => tr.rOpenedD = false

private def recvAfterRotCond (κ j k : ℕ) (side : Bool) (tr : SlotTrack) : SimRecvPhase → Prop
  | .rotRecv _ idx => rotIdx κ j k side < idx ∨ 0 < tr.rCoinSent
  | ph => (3 ≤ ph.stage ∧ ph ≠ .aborted) ∨ 0 < tr.rCoinSent

private def recvAfterWaitCSCond (κ j k : ℕ) (tr : SlotTrack) : SimRecvPhase → Prop
  | .waitCoinS _ idx => pairIdx κ j k < idx ∨ 0 < tr.rCoinSent
  | ph => (4 ≤ ph.stage ∧ ph ≠ .aborted) ∨ 0 < tr.rCoinSent

private def recvAudSideCond (κ pIdx : ℕ) : SimRecvPhase → Prop
  | .auditStep _ idx => pIdx < idx
  | ph => 6 ≤ ph.stage ∧ pIdx < numPairs κ

private def recvAlignCond (κ j : ℕ) : SimRecvPhase → Prop
  | .stage2Z _ j0 => j < j0
  | ph => 9 ≤ ph.stage ∧ j < majWidth κ

private def recvAudPassCond (pIdx : ℕ) : SimRecvPhase → Prop
  | .auditStep _ idx => pIdx < idx
  | ph => 6 ≤ ph.stage ∧ ph ≠ .aborted

/-! ### Shared honest-sender slot preservation across honest-receiver steps -/

/-- Preserves `SenderSlotInv` at `(sender, otId)` in the honest-honest case (`sender ∉ C`,
`1 - sender ∉ C`) across any `simHandleRecvStep` transition. -/
private theorem SenderSlotInv.of_recv_step {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {sim sim' : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hS : SenderSlotInv C c oc κ sender otId sim ideal track)
    (hr : (1 - sender) ∉ C) {tr' : SlotTrack}
    (hKeep : sim'.simSender sender otId = sim.simSender sender otId ∧
      sim'.simSenderAnn sender otId = sim.simSenderAnn sender otId ∧
      sim'.simABits sender otId = sim.simABits sender otId ∧
      sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender)
    (hTr : tr'.sOpenedCoin = (track sender otId).sOpenedCoin ∧
      tr'.sOpenedAlign = (track sender otId).sOpenedAlign ∧
      tr'.sOpenedE = (track sender otId).sOpenedE ∧
      tr'.sCS = (track sender otId).sCS ∧ tr'.sCR = (track sender otId).sCR ∧
      tr'.sDelta = (track sender otId).sDelta ∧
      tr'.sAlign0 = (track sender otId).sAlign0 ∧ tr'.sAlign1 = (track sender otId).sAlign1 ∧
      tr'.sDBit = (track sender otId).sDBit ∧
      tr'.sE0 = (track sender otId).sE0 ∧ tr'.sE1 = (track sender otId).sE1)
    (hCR : ∀ p < numPairs κ, ∀ v, sim.simSentCoinR sender otId p = some v →
      sim'.simSentCoinR sender otId p = some v)
    (hDelta : ∀ j < majWidth κ, ∀ k < privRep κ, ∀ side v,
      (sim.simHCom.hcom.bank (1 - sender)).opened [bSlot c κ otId j k side, uSlot c κ otId] =
        some v →
      (sim'.simHCom.hcom.bank (1 - sender)).opened [bSlot c κ otId j k side, uSlot c κ otId] =
        some v)
    (hD : ∀ sc < c, ∀ v,
      (sim.simHCom.hcom.bank (1 - sender)).opened (dOpenList c κ otId sc) = some v →
      (sim'.simHCom.hcom.bank (1 - sender)).opened (dOpenList c κ otId sc) = some v)
    (hFin : ∀ sOut sC e0 e1, sOut < c →
      (sim'.simHCom.hcom.bank (1 - sender)).opened (finalCheckList c κ otId sOut sC e0 e1) =
        (sim.simHCom.hcom.bank (1 - sender)).opened (finalCheckList c κ otId sOut sC e0 e1)) :
    SenderSlotInv C c oc κ sender otId sim' ideal (track.set sender otId tr') := by
  have hTrSelf : (track.set sender otId tr') sender otId = tr' := by simp [MidTrack.set]
  exact
    { annMatch := fun sub h => by rw [hKeep.2.1] at h; exact hS.annMatch sub h
      idealSubValid := hS.idealSubValid
      idleIff := by rw [hKeep.1, hKeep.2.1]; exact hS.idleIff
      dataSub := fun d h => by rw [hKeep.1] at h; exact hS.dataSub d h
      doneIff := fun sc sl => by rw [hKeep.1]; exact hS.doneIff sc sl
      delHasSub := hS.delHasSub
      abortedIff := by rw [hKeep.1]; exact hS.abortedIff
      notBothDoneAborted := hS.notBothDoneAborted
      idxBounds := by rw [hKeep.1]; exact hS.idxBounds
      sOpenedCoinEq := by dsimp only; rw [hKeep.1, hTrSelf, hTr.1]; exact hS.sOpenedCoinEq
      sOpenedAlignEq := by dsimp only; rw [hKeep.1, hTrSelf, hTr.2.1]; exact hS.sOpenedAlignEq
      sOpenedEEq := by dsimp only; rw [hKeep.1, hTrSelf, hTr.2.2.1]; exact hS.sOpenedEEq
      sAlignZero := by rw [hTrSelf, hTr.2.2.2.2.2.2.1, hTr.2.2.2.2.2.2.2.1]; exact hS.sAlignZero
      trackDataMatch := fun d hd => by
        rw [hKeep.1] at hd ⊢; dsimp only; rw [hTrSelf]
        obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := hS.trackDataMatch d hd
        refine ⟨by simpa [hTr.1, hTr.2.2.2.1] using t1,
          by simpa [hTr.2.2.2.2.1] using t2, fun p hp => ?_, t4, t5,
          by rw [hTr.2.2.2.2.2.2.1]; exact t6, by rw [hTr.2.2.2.2.2.2.2.1]; exact t7,
          by simpa [hTr.2.1, hTr.2.2.2.2.2.2.1, hTr.2.2.2.2.2.2.2.1] using t8⟩
        have hpLt : p < numPairs κ := by
          have hBd := hS.idxBounds
          cases h0 : sim.simSender sender otId <;> simp only [h0] at hp hBd <;> omega
        have hdec := decodePair_lt hpLt
        obtain ⟨hd1, hd2⟩ := t3 p hp
        refine ⟨by rw [hTr.2.2.2.2.2.1]; exact hd1, ?_⟩
        dsimp only [trSurv]; rw [hTr.2.2.2.1, hTr.2.2.2.2.1, hTr.2.2.2.2.2.1]
        exact hDelta _ hdec.1 _ hdec.2 _ _ hd2
      waitFinalMatch := fun d sc e0 e1 hph => by
        rw [hKeep.1] at hph; dsimp only; rw [hTrSelf]
        have hsc : sc < c := by simpa [hph] using hS.idxBounds
        have hOut : d.slotOut < c := (hS.idealSubValid _ (hS.dataSub d (by simp [hph,
            SimSenderPhase.data?]))).2.2.1
        obtain ⟨w1, w2, w3, _, w5⟩ := hS.waitFinalMatch d sc e0 e1 hph
        refine ⟨by rw [hTr.2.2.2.2.2.2.2.2.2.1]; exact w1,
          by rw [hTr.2.2.2.2.2.2.2.2.2.2]; exact w2,
          by rw [hTr.2.2.2.2.2.2.2.2.1]; exact hD sc hsc _ w3,
          fun hC => absurd hC hr, fun _ => ⟨(w5 hr).1,
            fun hf => (w5 hr).2 (by rwa [hFin _ _ _ _ hOut] at hf)⟩⟩
      noEscapeRecv := fun hC => absurd hC hr
      afterWaitRecvRot := fun hC => absurd hC hr
      rFailedAnyWitness := fun hC => absurd hC hr
      corruptRecvDeltaOpened := fun hC => absurd hC hr
      pivotValid := fun hC => absurd hC hr
      corruptRecvCoinOpenTrack := fun hC => absurd hC hr
      corruptRecvAudPassed := fun hC => absurd hC hr
      corruptRecvNoFailAfterAudit := fun hC => absurd hC hr
      corruptRecvVerZ := fun hC => absurd hC hr
      corruptRecvAlignMatch := fun hC => absurd hC hr
      corruptRecvVerCirc := fun hC => absurd hC hr
      corruptRecvNoEarlySub := fun hC => absurd hC hr
      honestAudOpened := fun _ p hp => by
        rw [hTrSelf, hTr.1] at hp; dsimp only
        rw [hTrSelf, hTr.2.2.2.1, hTr.2.2.2.2.1, hKeep.2.2.1, hKeep.2.2.2]
        exact hS.honestAudOpened hr p hp
      honestCSOpenDom := fun p hp v hv => by
        rw [hKeep.2.2.2] at hv; rw [hTrSelf, hTr.1, hTr.2.2.2.1]
        exact hS.honestCSOpenDom p hp v hv
      honestCRSync := fun _ p hp hSt => by
        rw [hKeep.1, hTrSelf, hTr.1] at hSt; rw [hTrSelf, hTr.2.2.2.2.1]
        exact hCR p hp _ (hS.honestCRSync hr p hp hSt)
      noEarlyEOpen := fun s0 d0 br sl hsl hSt => by
        rw [hKeep.1] at hSt; rw [hKeep.2.2.2]; exact hS.noEarlyEOpen s0 d0 br sl hsl hSt
      honestEOpened := fun d sc e0 e1 hph => by
        rw [hKeep.1] at hph; rw [hKeep.2.2.2, hTrSelf, hTr.2.2.2.2.2.2.2.2.1]
        exact hS.honestEOpened d sc e0 e1 hph
      honestAlignOpenDom := fun _ sA dA br j hj1 hj2 v hv => by
        rw [hKeep.2.2.2] at hv; dsimp only; unfold trSurv
        rw [hTrSelf, hTr.2.1, hTr.2.2.2.1, hTr.2.2.2.2.1, hTr.2.2.2.2.2.1,
          hTr.2.2.2.2.2.2.1, hTr.2.2.2.2.2.2.2.1]
        exact hS.honestAlignOpenDom hr sA dA br j hj1 hj2 v hv
      honestEOpenDom := fun _ s0 d0 br sl hsl v hv => by
        rw [hKeep.2.2.2] at hv; dsimp only; unfold trSurv
        rw [hTrSelf, hTr.2.2.1, hTr.2.2.2.1, hTr.2.2.2.2.1, hTr.2.2.2.2.2.1,
          hTr.2.2.2.2.2.2.2.2.1, hTr.2.2.2.2.2.2.2.2.2.1, hTr.2.2.2.2.2.2.2.2.2.2]
        exact hS.honestEOpenDom hr s0 d0 br sl hsl v hv }

/-! ### Shared honest-receiver abort (`goodInv_recv_abort`) -/

/-- Shared `GoodInv` preservation for honest-receiver abort (covers both pure abort and
`auditStep`'s abort after opening `[bSlot]` and `[ySlot]`). -/
private theorem goodInv_recv_abort {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim sim' : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {op' : List ℕ → Option Bool}
    (hNeIdle : sim.simRecv sender otId ≠ .idle)
    (hNeDone : ∀ s0 s1 sl, sim.simRecv sender otId ≠ .done s0 s1 sl)
    (hNeAb : sim.simRecv sender otId ≠ .aborted)
    (hPhSelf : sim'.simRecv sender otId = .aborted)
    (hPhNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → sim'.simRecv s1 ot1 = sim.simRecv s1 ot1)
    (hAux : sim'.simSender = sim.simSender ∧ sim'.simSenderAnn = sim.simSenderAnn ∧
      sim'.simRecvAnn = sim.simRecvAnn ∧ sim'.simSentCoinR = sim.simSentCoinR ∧
      sim'.simABits = sim.simABits ∧ sim'.simFOT = sim.simFOT ∧
      sim'.simHCom.andSlots = sim.simHCom.andSlots)
    (hBankSelf : sim'.simHCom.hcom.bank (1 - sender) =
      { sim.simHCom.hcom.bank (1 - sender) with opened := op' })
    (hBankOther : ∀ q ≠ 1 - sender, sim'.simHCom.hcom.bank q = sim.simHCom.hcom.bank q)
    (hOpUser : ∀ l, l.all (· < cap κ) = true →
      op' l = (sim.simHCom.hcom.bank (1 - sender)).opened l)
    (hOpExt : ∀ l, ((sim.simHCom.hcom.bank (1 - sender)).opened l).isSome = true →
      (op' l).isSome = true)
    (hOpLen2 : ∀ l : List ℕ, l.length ≠ 1 →
      op' l = (sim.simHCom.hcom.bank (1 - sender)).opened l)
    (hOpOtherR : ∀ ot' ≠ otId, ∀ l, isRecvList (cap κ) κ ot' l →
      op' l = (sim.simHCom.hcom.bank (1 - sender)).opened l)
    (hOpOtherS : ∀ ot', ∀ l, isSenderList (cap κ) κ ot' l →
      op' l = (sim.simHCom.hcom.bank (1 - sender)).opened l) :
    GoodInv C cap otCap κ sim' (ideal.stepBackdoor (.abortOT sender otId (1 - sender))).2
      track := by
  let ideal' := (ideal.stepBackdoor (.abortOT sender otId (1 - sender))).2
  have hR0 := hInv.recvSlot sender hr otId hot
  have hDelF := hR0.notDelivered_of_ne_done hNeDone
  have hAbF := hR0.notAborted_of_ne_aborted hNeAb
  have hNeS : 1 - sender ≠ sender := by omega
  have hOTSelf : ideal'.otSlots sender otId =
      { ideal.otSlots sender otId with recvAborted := true } := by
    simp [ideal', ComOTState.stepBackdoor, hInv.otCapEq, hNeS, hDelF, ComOTState.setOT]
  have hOTNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → ideal'.otSlots s1 ot1 = ideal.otSlots s1 ot1 :=
    fun s1 ot1 hne => by
      simp only [ideal', ComOTState.stepBackdoor, hNeS, ↓reduceIte, hDelF]
      exact setOT_ne ideal sender s1 otId ot1 _ hne
  have hHCom : ideal'.hcomAnd = ideal.hcomAnd := by
    simp [ideal', ComOTState.stepBackdoor, hInv.otCapEq, hNeS, hDelF, ComOTState.setOT]
  have hCapEq : ideal'.otCap = otCap κ := by
    simp [ideal', ComOTState.stepBackdoor, hInv.otCapEq, hNeS, hDelF, ComOTState.setOT]
  have hCoinLe : (track sender otId).rCoinSent ≤ numPairs κ := by
    have hEq := hR0.rCoinSentEq; have hBd := hR0.idxBounds
    cases h0 : sim.simRecv sender otId <;> simp only [h0] at hEq hBd <;> omega
  have hAudLe : sender ∉ C → (track sender otId).rAudited ≤ numPairs κ := fun hNC => by
    have hEq := hR0.rAuditedEq hNC; have hBd := hR0.idxBounds
    cases h0 : sim.simRecv sender otId <;> simp only [h0] at hEq hBd <;> omega
  have hDelLe : (track sender otId).rOpenedDelta ≤ numPairs κ := by
    have hEq := hR0.rOpenedDeltaEq; have hBd := hR0.idxBounds
    cases h0 : sim.simRecv sender otId <;> simp only [h0] at hEq hBd <;> omega
  refine
    { otCapEq := hCapEq
      bankRel := fun q => by
        by_cases hqr : q = 1 - sender
        · subst hqr
          have hb0 := hInv.bankRel (1 - sender)
          exact { hb0 with
            simCap := by rw [hBankSelf]; exact hb0.simCap
            idealCap := by rw [hHCom]; exact hb0.idealCap
            abortedEq := by rw [hBankSelf, hHCom]; exact hb0.abortedEq
            comDelUser := fun id hid => by rw [hBankSelf, hHCom]; exact hb0.comDelUser id hid
            openDelUser := fun ids h => by rw [hBankSelf, hHCom]; exact hb0.openDelUser ids h
            simBitsLt := fun id h => by rw [hBankSelf] at h; exact hb0.simBitsLt id h
            idealBitsLt := fun id h => by rw [hHCom] at h; exact hb0.idealBitsLt id h
            comDelBits := fun id h => by rw [hBankSelf] at h ⊢; exact hb0.comDelBits id h
            openDelOpened := fun ids h => by
              rw [hBankSelf] at h ⊢; exact hOpExt ids (hb0.openDelOpened ids h)
            idealComDelBits := fun id h => by rw [hHCom] at h ⊢; exact hb0.idealComDelBits id h
            idealOpenDelOpened := fun ids h =>
              by rw [hHCom] at h ⊢; exact hb0.idealOpenDelOpened ids h
            idealOpenedXor := fun ids v h => by rw [hHCom] at h ⊢; exact hb0.idealOpenedXor ids v h
            corruptBits := fun hC => absurd hC hr, corruptOpened := fun hC => absurd hC hr
            corruptOpenedXor := fun hC => absurd hC hr, corruptAndHolds := fun hC => absurd hC hr
            corruptAndUser := fun hC => absurd hC hr
            honestBitsSub := fun hq id hid h => by
              rw [hBankSelf] at h; rw [hHCom]; exact hb0.honestBitsSub hq id hid h
            honestOpenedSub := fun hq ids v hall h => by
              rw [hBankSelf] at h; dsimp only at h; rw [hOpUser ids hall] at h
              rw [hHCom]; exact hb0.honestOpenedSub hq ids v hall h
            honestAndUser := fun hq idD hidD => by
              rw [hAux.2.2.2.2.2.2, hHCom]; exact hb0.honestAndUser hq idD hidD
            honestScratchBits := fun hq x hge hlt exp hexp => by
              rw [hBankSelf]; rw [hAux.1, fin2_sub_self] at hexp
              by_cases hotEq : slotOTId (cap κ) κ x = otId
              · rw [hotEq, hPhSelf] at hexp; unfold scratchOcc at hexp
                by_cases h4 : slotOff (cap κ) κ x < 4 * numPairs κ
                · simp only [h4, ↓reduceIte] at hexp
                  have hOcc : scratchOcc κ (sim.simSender (1 - sender) otId)
                      (sim.simRecv sender otId) (slotOff (cap κ) κ x) = some exp := by
                    unfold scratchOcc; simp only [h4, ↓reduceIte]; exact hexp
                  rw [← hotEq] at hOcc
                  have h0 := hb0.honestScratchBits hq x hge hlt exp
                  rw [fin2_sub_self] at h0; exact h0 hOcc
                · by_cases h5 : slotOff (cap κ) κ x < 5 * numPairs κ
                  · simp only [h4, h5, ↓reduceIte] at hexp
                    have hOcc : scratchOcc κ (sim.simSender (1 - sender) otId)
                        (sim.simRecv sender otId) (slotOff (cap κ) κ x) = some exp := by
                      unfold scratchOcc; simp only [h4, h5, ↓reduceIte]; exact hexp
                    rw [← hotEq] at hOcc
                    have h0 := hb0.honestScratchBits hq x hge hlt exp
                    rw [fin2_sub_self] at h0; exact h0 hOcc
                  · simp only [h4, h5, ↓reduceIte] at hexp
                    split_ifs at hexp
              · rw [hPhNe sender _ (Or.inr hotEq)] at hexp
                have h0 := hb0.honestScratchBits hq x hge hlt exp
                rw [fin2_sub_self] at h0; exact h0 hexp }
        · exact (hInv.bankRel q).congr (hBankOther q hqr) (by rw [hHCom])
            (by rw [hAux.2.2.2.2.2.2]) (by rw [hHCom]) (by rw [hAux.1])
            (funext fun ot => hPhNe (1 - q) ot (Or.inl fun h => hqr (by rw [← h, fin2_sub_self])))
      fotRel :=
        { hInv.fotRel with
          delNotAborted := fun d' sid' h =>
            by rw [hAux.2.2.2.2.2.1] at h ⊢; exact hInv.fotRel.delNotAborted d' sid' h
          delHasBoth := fun d' sid' h =>
            by rw [hAux.2.2.2.2.2.1] at h ⊢; exact hInv.fotRel.delHasBoth d' sid' h
          honestSenderInRange := fun d' hd' sid' h1 h2 h3 hab => by
            rw [hAux.1] at hab ⊢; rw [hAux.2.2.2.2.2.1]
            exact hInv.fotRel.honestSenderInRange d' hd' sid' h1 h2 h3 hab
          honestSenderOutOfRange := fun d' hd' sid' h => by
            rw [hAux.2.2.2.2.2.1]; exact hInv.fotRel.honestSenderOutOfRange d' hd' sid' h
          honestRecvInRange := fun d' hd' sid' h1 h2 h3 hab => by
            by_cases hEq : d' = sender ∧ sid'.otId = otId
            · rcases hEq with ⟨rfl, h2'⟩; rw [h2', hPhSelf] at hab; exact absurd rfl hab
            · rw [hPhNe d' sid'.otId (not_and_or.mp hEq)] at hab ⊢; rw [hAux.2.2.2.2.2.1]
              exact hInv.fotRel.honestRecvInRange d' hd' sid' h1 h2 h3 hab
          honestRecvOutOfRange := fun d' hd' sid' h => by
            rw [hAux.2.2.2.2.2.1]; exact hInv.fotRel.honestRecvOutOfRange d' hd' sid' h
          corruptRecvDeliveredABit := fun d' hd' hC' sid' h1 h2 h3 msgs β hDel hSM hRC => by
            rw [hAux.2.2.2.2.2.1] at hDel hSM hRC; rw [hAux.2.2.2.2.1]
            exact hInv.fotRel.corruptRecvDeliveredABit d' hd' hC' sid' h1 h2 h3 msgs β hDel hSM hRC
          simABitsKnown := fun d' hd' ot' hot' j' hj' k' hk' side' β hSome => by
            rw [hAux.2.2.2.2.1] at hSome
            rcases hInv.fotRel.simABitsKnown d' hd' ot' hot' j' hj' k' hk' side' β hSome with
              ⟨hC', hRC⟩ | ⟨h2, h3⟩
            · exact Or.inl ⟨hC', by rw [hAux.2.2.2.2.2.1]; exact hRC⟩
            · exact Or.inr ⟨h2, h3.imp id fun ⟨hC', hSide, hβ⟩ =>
                ⟨hC', hSide, by rw [hBankOther (1 - d') (fun h => hr (h ▸ hC'))]; exact hβ⟩⟩ }
      senderSlot := fun s1 hs1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩
          have hS0 := hInv.senderSlot s1 hs1 ot1 hot1
          have hS1 := hS0.of_recv_step hr
            ⟨by rw [hAux.1], by rw [hAux.2.1], by rw [hAux.2.2.2.2.1],
              hBankOther s1 (show s1 ≠ 1 - s1 by omega)⟩
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (fun _ _ _ h => by rw [hAux.2.2.2.1]; exact h)
            (fun _ _ _ _ _ _ h => by rw [hBankSelf]; dsimp only; rw [hOpLen2 _ (by simp)]; exact h)
            (fun _ _ _ h =>
              by rw [hBankSelf]; dsimp only; rw [hOpLen2 _ (by simp [dOpenList])]; exact h)
            (fun _ _ e0 e1 _ => by
              rw [hBankSelf]; dsimp only
              refine hOpLen2 _ (by unfold finalCheckList; split_ifs <;> simp))
          rw [MidTrack.set_self_eq] at hS1
          exact { hS1 with
            annMatch := fun sub h => by rw [hOTSelf, hHCom]; exact hS1.annMatch sub h
            idealSubValid := fun sub h =>
              by rw [hOTSelf] at h; rw [hHCom]; exact hS1.idealSubValid sub h
            dataSub := fun d h => by rw [hOTSelf]; exact hS1.dataSub d h
            doneIff := fun sc sl => by rw [hOTSelf]; exact hS1.doneIff sc sl
            delHasSub := by rw [hOTSelf]; exact hS1.delHasSub
            abortedIff := by rw [hOTSelf]; exact hS1.abortedIff
            notBothDoneAborted := by rw [hOTSelf]; exact hS1.notBothDoneAborted
            waitFinalMatch := fun d sc e0 e1 hph => by
              obtain ⟨a, b, c, d1, d2⟩ := hS1.waitFinalMatch d sc e0 e1 hph
              exact ⟨a, b, c, fun hC => absurd hC hr, fun hNC => by
                rw [hOTSelf, hHCom]; exact d2 hNC⟩
            corruptRecvNoEarlySub := fun hC => absurd hC hr
            honestEOpenDom := fun hNC s0 d0 br sl hsl v hv => by
              rw [hOTSelf]; exact hS1.honestEOpenDom hNC s0 d0 br sl hsl v hv }
        · exact (hInv.senderSlot s1 hs1 ot1 hot1).of_other_open
            (by rw [hAux.1]) (by rw [hAux.2.1]) (by rw [hAux.2.2.2.1]) (by rw [hAux.2.2.2.2.1])
            (fun _ _ _ => by rw [hAux.2.2.2.2.2.1]) (hOTNe s1 ot1 (not_and_or.mp hEq)) rfl
            (fun _ _ => by rw [hHCom]) (fun _ _ => by rw [hHCom])
            (fun _ _ => by
              by_cases hqr : 1 - s1 = 1 - sender
              · rw [hqr, hBankSelf]
              · rw [hBankOther _ hqr])
            (fun ids hRec => by
              by_cases hqr : 1 - s1 = 1 - sender
              · have hsEq : s1 = sender := by rw [← fin2_sub_self s1, hqr, fin2_sub_self]
                subst hsEq
                have hne : ot1 ≠ otId := (not_and_or.mp hEq).resolve_left (not_not.mpr rfl)
                rw [hBankSelf]; exact hOpOtherR ot1 hne ids hRec
              · rw [hBankOther _ hqr])
            (fun ids hSnd => by
              by_cases hqr : s1 = 1 - sender
              · rw [hqr, hBankSelf]; exact hOpOtherS ot1 ids hSnd
              · rw [hBankOther _ hqr])
            (fun _ _ _ _ h => by rw [hAux.2.2.2.2.2.2]; exact h)
            (fun hC hPast => corruptRecv_uSlot_isSome hInv hs1 hC hot1 hPast)
      recvSlot := fun s1 hr1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩
          have hSB := hBankOther s1 (show s1 ≠ 1 - s1 by omega)
          exact
            { annMatch := fun sub h => by
                rw [hAux.2.2.1] at h; rw [hOTSelf, hHCom]; exact hR0.annMatch sub h
              idealSubValid := fun sub h => by
                rw [hOTSelf] at h; rw [hHCom]; exact hR0.idealSubValid sub h
              idleIff := by
                rw [hPhSelf, hAux.2.2.1]; simp only [reduceCtorEq, false_iff]
                exact hR0.annSome_of_ne_idle hNeIdle
              dataSub := fun _ h => by simp [hPhSelf, SimRecvPhase.data?] at h
              doneIff := fun _ _ _ => by
                dsimp only [ideal'] at hOTSelf; simp [hPhSelf, hOTSelf, hDelF]
              doneHasOut := fun _ _ _ h => by simp [hPhSelf] at h
              delHasSub := fun h => by
                dsimp only [ideal'] at hOTSelf; rw [hOTSelf, hDelF] at h; cases h
              abortedIff := by dsimp only [ideal'] at hOTSelf; simp [hPhSelf, hOTSelf]
              notBothDoneAborted := fun h => by
                dsimp only [ideal'] at hOTSelf; rw [hOTSelf, hDelF] at h; cases h
              idxBounds := by simp [hPhSelf]
              rCoinSentEq := by simp [hPhSelf, hCoinLe]
              rAuditedEq := fun hNC => by simp [hPhSelf, hAudLe hNC]
              rOpenedDeltaEq := by simp [hPhSelf, hDelLe]
              rOpenedDEq := by simp [hPhSelf]
              rAlignZero := hR0.rAlignZero
              sentCoinRDom := fun p => by rw [hAux.2.2.2.1]; exact hR0.sentCoinRDom p
              trackDataMatch := fun _ h => by simp [hPhSelf, SimRecvPhase.data?] at h
              noEscapeSend := hR0.noEscapeSend
              afterRotRecv := fun j hj k hk side h => by
                rw [hPhSelf] at h; simp only [SimRecvPhase.stage, ne_eq, not_true_eq_false,
                  and_false, false_or] at h
                rw [hSB, hAux.2.2.2.2.2.1]; exact hR0.afterRotRecv j hj k hk side (Or.inr h)
              recvScratchHasSender := by
                rw [hBankSelf, hAux.2.2.2.2.2.1]; exact hR0.recvScratchHasSender
              afterWaitCoinS := fun hC j hj k hk h => by
                rw [hPhSelf] at h; simp only [SimRecvPhase.stage, ne_eq, not_true_eq_false,
                  and_false, false_or] at h
                rw [hSB]; exact hR0.afterWaitCoinS hC j hj k hk (Or.inr h)
              corruptSendCoinTrack := fun hC p hp => by
                dsimp only [sideDisagree, sideConsistent]; rw [hSB, hAux.2.2.2.2.2.1]
                exact hR0.corruptSendCoinTrack hC p hp
              sFailedAnyWitness := fun hC hF => by
                dsimp only [sideDisagree]; rw [hSB, hAux.2.2.2.2.2.1]
                exact hR0.sFailedAnyWitness hC hF
              corruptSendAudPassed := fun _ _ _ h => by simp [hPhSelf] at h
              corruptSendNoFailAfterAudit := fun _ _ h => absurd hPhSelf h
              corruptSenderNoEarlySub := fun _ h => by simp [hPhSelf, SimRecvPhase.stage] at h
              honestPairSync := fun _ _ h => by simp [hPhSelf, SimRecvPhase.data?] at h
              rDeltaOpened := fun p hp => by
                rw [hBankSelf]; dsimp only; rw [hOpLen2 _ (by simp)]; exact hR0.rDeltaOpened p hp
              rDeltaOpenDom := fun j hj k hk side v hv => by
                rw [hBankSelf] at hv; dsimp only at hv; rw [hOpLen2 _ (by simp)] at hv
                exact hR0.rDeltaOpenDom j hj k hk side v hv
              rDBitOpened := fun _ _ h => by simp [hPhSelf, SimRecvPhase.data?] at h
              rDOpenDom := fun sc hsc v hv => by
                rw [hBankSelf] at hv; dsimp only at hv; rw [hOpLen2 _ (by simp [dOpenList])] at hv
                exact hR0.rDOpenDom sc hsc v hv
              noEarlyFinalOpen := fun sOut sC e0 e1 hlt _ => by
                rw [hBankSelf]; dsimp only
                rw [hOpLen2 _ (by unfold finalCheckList; split_ifs <;> simp)]
                exact hR0.noEarlyFinalOpen sOut sC e0 e1 hlt (Or.inl hNeDone) }
        · exact (hInv.recvSlot s1 hr1 ot1 hot1).of_other_open
            (hPhNe s1 ot1 (not_and_or.mp hEq)) (by rw [hAux.2.2.1]) (by rw [hAux.1])
            (by rw [hAux.2.2.2.1]) (fun _ _ _ _ => by rw [hAux.2.2.2.2.2.1])
            (hOTNe s1 ot1 (not_and_or.mp hEq)) rfl (fun _ _ => by rw [hHCom])
            (fun _ _ => by
              by_cases hqr : s1 = 1 - sender
              · rw [hqr, hBankSelf]
              · rw [hBankOther _ hqr])
            (fun ids hSnd => by
              by_cases hqr : s1 = 1 - sender
              · rw [hqr, hBankSelf]; exact hOpOtherS ot1 ids hSnd
              · rw [hBankOther _ hqr])
            (fun ids hRec => by
              by_cases hqr : 1 - s1 = 1 - sender
              · have hsEq : s1 = sender := by rw [← fin2_sub_self s1, hqr, fin2_sub_self]
                subst hsEq
                have hne : ot1 ≠ otId := (not_and_or.mp hEq).resolve_left (not_not.mpr rfl)
                rw [hBankSelf]; exact hOpOtherR ot1 hne ids hRec
              · rw [hBankOther _ hqr])
            (fun _ _ _ h => by
              by_cases hqr : 1 - s1 = 1 - sender
              · rw [hqr, hBankSelf] at h; rw [hqr]; exact h
              · rw [hBankOther _ hqr] at h; exact h)
      corruptSenderIdle := fun s1 hC ot1 => by
        rw [hAux.1, hAux.2.1]; exact hInv.corruptSenderIdle s1 hC ot1
      corruptRecvIdle := fun s1 hC ot1 => by
        rw [hPhNe s1 ot1 (Or.inl fun h => hr (h ▸ hC)), hAux.2.2.1, hAux.2.2.2.1]
        exact hInv.corruptRecvIdle s1 hC ot1
      outOfRangeIdle := fun s1 ot1 hge => by
        have ho := hInv.outOfRangeIdle s1 ot1 hge
        rw [hAux.1, hPhNe s1 ot1 (Or.inr (by omega)), hAux.2.1, hAux.2.2.1,
          hOTNe s1 ot1 (Or.inr (by omega)), hAux.2.2.2.1]; exact ho }

/-! ### Shared honest-receiver step frame (`goodInv_recv_frame`) -/

/-- Shared `GoodInv` preservation frame for all ten non-aborting `simHandleRecvStep` transitions
where `ideal` and `sender`'s bank are unchanged. -/
private theorem goodInv_recv_frame {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim sim' : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {tr' : SlotTrack}
    (hAux : sim'.simSender = sim.simSender ∧ sim'.simSenderAnn = sim.simSenderAnn ∧
      sim'.simRecvAnn = sim.simRecvAnn ∧ sim'.simABits = sim.simABits ∧
      sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender ∧
      sim'.simHCom.andSlots sender = sim.simHCom.andSlots sender)
    (hPhNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → sim'.simRecv s1 ot1 = sim.simRecv s1 ot1)
    (hCRNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId →
      sim'.simSentCoinR s1 ot1 = sim.simSentCoinR s1 ot1)
    (hFOTNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → ∀ j k side,
      sim'.simFOT s1 ⟨ot1, j, k, side⟩ = sim.simFOT s1 ⟨ot1, j, k, side⟩)
    (hRBBitsMono : ∀ id, ((sim.simHCom.hcom.bank (1 - sender)).bits id).isSome = true →
      (sim'.simHCom.hcom.bank (1 - sender)).bits id = (sim.simHCom.hcom.bank (1 - sender)).bits id)
    (hRBOtherScr : ∀ ot' ≠ otId, ∀ off, 5 * numPairs κ ≤ off → off < comOTStride κ →
      ((sim'.simHCom.hcom.bank (1 - sender)).bits (otBase (cap κ) κ ot' + off)).isSome = true →
      ((sim.simHCom.hcom.bank (1 - sender)).bits (otBase (cap κ) κ ot' + off)).isSome = true)
    (hRBOtherR : ∀ ot' ≠ otId, ∀ ids, isRecvList (cap κ) κ ot' ids →
      (sim'.simHCom.hcom.bank (1 - sender)).opened ids =
        (sim.simHCom.hcom.bank (1 - sender)).opened ids)
    (hRBOtherS : ∀ ot', ∀ ids, isSenderList (cap κ) κ ot' ids →
      (sim'.simHCom.hcom.bank (1 - sender)).opened ids =
        (sim.simHCom.hcom.bank (1 - sender)).opened ids)
    (hBankR : BankRel C (cap κ) (otCap κ) κ (1 - sender) sim' ideal)
    (hFot : FotRel C (cap κ) (otCap κ) κ sim' (track.set sender otId tr'))
    (hSOwn : sender ∉ C → SenderSlotInv C (cap κ) (otCap κ) κ sender otId sim' ideal
      (track.set sender otId tr'))
    (hRNew : RecvSlotInv C (cap κ) (otCap κ) κ sender otId sim' ideal
      (track.set sender otId tr')) :
    GoodInv C cap otCap κ sim' ideal (track.set sender otId tr') := by
  refine
    { otCapEq := hInv.otCapEq
      bankRel := fun q => by
        by_cases hqr : q = 1 - sender
        · subst hqr; exact hBankR
        · have hqs : q = sender := by fin_cases sender <;> fin_cases q <;> simp_all
          rw [hqs]
          exact (hInv.bankRel sender).congr hAux.2.2.2.2.1 rfl hAux.2.2.2.2.2 rfl
            (congrFun hAux.1 sender)
            (funext fun ot => hPhNe (1 - sender) ot (Or.inl (show 1 - sender ≠ sender by omega)))
      fotRel := hFot
      senderSlot := fun s1 hs1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩; exact hSOwn hs1
        · exact (hInv.senderSlot s1 hs1 ot1 hot1).of_other_open
            (by rw [hAux.1]) (by rw [hAux.2.1]) (hCRNe s1 ot1 (not_and_or.mp hEq))
            (by rw [hAux.2.2.2.1]) (hFOTNe s1 ot1 (not_and_or.mp hEq)) rfl
            (MidTrack.set_ne track sender s1 otId ot1 tr' (not_and_or.mp hEq))
            (fun _ _ => rfl) (fun _ _ => rfl)
            (fun id hid => by
              by_cases hqr : 1 - s1 = 1 - sender
              · rw [hqr]; exact hRBBitsMono id (by rwa [← hqr])
              · have hqs : 1 - s1 = sender := by fin_cases sender <;> fin_cases s1 <;> simp_all
                rw [hqs, hAux.2.2.2.2.1])
            (fun ids hRec => by
              by_cases hqr : 1 - s1 = 1 - sender
              · have hsEq : s1 = sender := by rw [← fin2_sub_self s1, hqr, fin2_sub_self]
                subst hsEq
                exact hRBOtherR ot1 ((not_and_or.mp hEq).resolve_left (not_not.mpr rfl)) ids hRec
              · have hqs : 1 - s1 = sender := by fin_cases sender <;> fin_cases s1 <;> simp_all
                rw [hqs, hAux.2.2.2.2.1])
            (fun ids hSnd => by
              by_cases hqr : s1 = 1 - sender
              · rw [hqr]; exact hRBOtherS ot1 ids hSnd
              · have hqs : s1 = sender := by fin_cases sender <;> fin_cases s1 <;> simp_all
                rw [hqs, hAux.2.2.2.2.1])
            (fun hC1 _ _ _ h => by
              have hqs : 1 - s1 = sender := by
                fin_cases sender <;> fin_cases s1 <;> simp_all
              rw [hqs] at h ⊢; rw [hAux.2.2.2.2.2]; exact h)
            (fun hC1 hPast => corruptRecv_uSlot_isSome hInv hs1 hC1 hot1 hPast)
      recvSlot := fun s1 hr1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩; exact hRNew
        · exact (hInv.recvSlot s1 hr1 ot1 hot1).of_other_open
            (hPhNe s1 ot1 (not_and_or.mp hEq)) (by rw [hAux.2.2.1]) (by rw [hAux.1])
            (hCRNe s1 ot1 (not_and_or.mp hEq))
            (fun j k side _ => by rw [hFOTNe s1 ot1 (not_and_or.mp hEq) j k side]) rfl
            (MidTrack.set_ne track sender s1 otId ot1 tr' (not_and_or.mp hEq))
            (fun _ _ => rfl)
            (fun id hid => by
              by_cases hqr : s1 = 1 - sender
              · rw [hqr]; exact hRBBitsMono id (by rwa [← hqr])
              · have hqs : s1 = sender := by fin_cases sender <;> fin_cases s1 <;> simp_all
                rw [hqs, hAux.2.2.2.2.1])
            (fun ids hSnd => by
              by_cases hqr : s1 = 1 - sender
              · rw [hqr]; exact hRBOtherS ot1 ids hSnd
              · have hqs : s1 = sender := by fin_cases sender <;> fin_cases s1 <;> simp_all
                rw [hqs, hAux.2.2.2.2.1])
            (fun ids hRec => by
              by_cases hqr : 1 - s1 = 1 - sender
              · have hsEq : s1 = sender := by rw [← fin2_sub_self s1, hqr, fin2_sub_self]
                subst hsEq
                exact hRBOtherR ot1 ((not_and_or.mp hEq).resolve_left (not_not.mpr rfl)) ids hRec
              · have hqs : 1 - s1 = sender := by fin_cases sender <;> fin_cases s1 <;> simp_all
                rw [hqs, hAux.2.2.2.2.1])
            (fun off hlo hhi hb => by
              by_cases hqr : 1 - s1 = 1 - sender
              · have hsEq : s1 = sender := by rw [← fin2_sub_self s1, hqr, fin2_sub_self]
                subst hsEq
                exact hRBOtherScr ot1 ((not_and_or.mp hEq).resolve_left (not_not.mpr rfl))
                  off hlo hhi hb
              · have hqs : 1 - s1 = sender := by fin_cases sender <;> fin_cases s1 <;> simp_all
                rw [hqs, hAux.2.2.2.2.1] at hb; rw [hqs]; exact hb)
      corruptSenderIdle := fun s1 hC ot1 => by
        rw [hAux.1, hAux.2.1]; exact hInv.corruptSenderIdle s1 hC ot1
      corruptRecvIdle := fun s1 hC ot1 => by
        have hne : s1 ≠ sender := fun h => hr (h ▸ hC)
        rw [hPhNe s1 ot1 (Or.inl hne), hAux.2.2.1, hCRNe s1 ot1 (Or.inl hne)]
        exact hInv.corruptRecvIdle s1 hC ot1
      outOfRangeIdle := fun s1 ot1 hge => by
        have ho := hInv.outOfRangeIdle s1 ot1 hge
        have hne : ot1 ≠ otId := by omega
        rw [hAux.1, hPhNe s1 ot1 (Or.inr hne), hAux.2.1, hAux.2.2.1,
          hCRNe s1 ot1 (Or.inr hne)]; exact ho }

/-- Helper for `FotRel` when `simFOT`, `simSender`, `simABits`, `bank sender`, and sender-side
track fields are unchanged, and `recvBLim κ next = recvBLim κ old` (all phases except
`rotChoose`). -/
private theorem FotRel.of_recv_sameBLim {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {sim sim' : ComOTSimState} {track : MidTrack} {tr' : SlotTrack}
    (hf : FotRel C c oc κ sim track) (hr : (1 - sender) ∉ C)
    (hOldNotAb : sim.simRecv sender otId ≠ .aborted)
    (hNextNotAb : sim'.simRecv sender otId ≠ .aborted)
    (hBLim : recvBLim κ (sim'.simRecv sender otId) = recvBLim κ (sim.simRecv sender otId))
    (hPhNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → sim'.simRecv s1 ot1 = sim.simRecv s1 ot1)
    (hKeep : sim'.simFOT = sim.simFOT ∧ sim'.simSender = sim.simSender ∧
      sim'.simABits = sim.simABits ∧
      sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender)
    (hTrS : tr'.sOpenedCoin = (track sender otId).sOpenedCoin ∧
      tr'.sCS = (track sender otId).sCS ∧ tr'.sCR = (track sender otId).sCR) :
    FotRel C c oc κ sim' (track.set sender otId tr') :=
  { delNotAborted := fun d' sid' h => by rw [hKeep.1] at h ⊢; exact hf.delNotAborted d' sid' h
    delHasBoth := fun d' sid' h => by rw [hKeep.1] at h ⊢; exact hf.delHasBoth d' sid' h
    honestSenderInRange := fun d' hd' sid' h1 h2 h3 hab => by
      rw [hKeep.2.1] at hab ⊢; rw [hKeep.1]
      exact hf.honestSenderInRange d' hd' sid' h1 h2 h3 hab
    honestSenderOutOfRange := fun d' hd' sid' h => by
      rw [hKeep.1]; exact hf.honestSenderOutOfRange d' hd' sid' h
    honestRecvInRange := fun d' hd' sid' h1 h2 h3 hab => by
      rw [hKeep.1]
      by_cases hEq : d' = sender ∧ sid'.otId = otId
      · rcases hEq with ⟨rfl, h2'⟩; rw [h2', hBLim]
        have hOld := hf.honestRecvInRange d' hd' sid' h1 h2 h3 (by rw [h2']; exact hOldNotAb)
        rwa [h2'] at hOld
      · rw [hPhNe d' sid'.otId (not_and_or.mp hEq)] at hab ⊢
        exact hf.honestRecvInRange d' hd' sid' h1 h2 h3 hab
    honestRecvOutOfRange := fun d' hd' sid' h => by
      rw [hKeep.1]; exact hf.honestRecvOutOfRange d' hd' sid' h
    corruptRecvDeliveredABit := fun d' hd' hC' sid' h1 h2 h3 msgs β hDel hSM hRC => by
      rw [hKeep.1] at hDel hSM hRC; rw [hKeep.2.2.1]
      exact hf.corruptRecvDeliveredABit d' hd' hC' sid' h1 h2 h3 msgs β hDel hSM hRC
    simABitsKnown := fun d' hd' ot' hot' j' hj' k' hk' side' β hSome => by
      rw [hKeep.2.2.1] at hSome
      rcases hf.simABitsKnown d' hd' ot' hot' j' hj' k' hk' side' β hSome with
        ⟨hC', hRC⟩ | ⟨h2, h3⟩
      · exact Or.inl ⟨hC', by rw [hKeep.1]; exact hRC⟩
      · have hTrEq : (track.set sender otId tr' d' ot').sOpenedCoin = (track d' ot').sOpenedCoin ∧
            (track.set sender otId tr' d' ot').sCS = (track d' ot').sCS ∧
            (track.set sender otId tr' d' ot').sCR = (track d' ot').sCR := by
          by_cases hEq : d' = sender ∧ ot' = otId
          · rcases hEq with ⟨rfl, rfl⟩; simp [MidTrack.set, hTrS]
          · rw [MidTrack.set_ne track sender d' otId ot' tr' (not_and_or.mp hEq)]
            exact ⟨rfl, rfl, rfl⟩
        dsimp only; rw [hTrEq.1, hTrEq.2.1, hTrEq.2.2]
        refine Or.inr ⟨h2, h3.imp id fun ⟨hC', hSide, hβ⟩ => ⟨hC', hSide, ?_⟩⟩
        have hqs : 1 - d' = sender := by
          fin_cases sender <;> fin_cases d' <;> simp_all
        rw [hqs] at hβ ⊢; rw [hKeep.2.2.2]; exact hβ }

/-- Helper for `BankRel` on honest `r = 1 - sender ∉ C` when committing one single scratch slot
`otBase c κ otId + off` inside `otId` (reused by `rotChoose`, `rotRecv`, `stage1Init`, `stage2Z`,
`stage2Circ`). -/
private theorem BankRel.of_recv_commit_single {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId off : ℕ} {sim sim' : ComOTSimState} {ideal : ComOTState}
    (hb : BankRel C c oc κ (1 - sender) sim ideal) (hr : (1 - sender) ∉ C)
    (hot : otId < oc) (hoff : off < comOTStride κ)
    (hnone : (sim.simHCom.hcom.bank (1 - sender)).bits (otBase c κ otId + off) = none)
    (hBEq : sim'.simHCom.hcom.bank (1 - sender) =
      { sim.simHCom.hcom.bank (1 - sender) with
        bits := Function.update (sim.simHCom.hcom.bank (1 - sender)).bits
          (otBase c κ otId + off) (some false) })
    (hAnd : sim'.simHCom.andSlots (1 - sender) = sim.simHCom.andSlots (1 - sender))
    (hSameS : sim'.simSender = sim.simSender)
    (hPhNe : ∀ ot' ≠ otId, sim'.simRecv sender ot' = sim.simRecv sender ot')
    (hSelfOcc : ∀ off' < comOTStride κ, ∀ exp,
      scratchOcc κ (sim'.simSender (1 - sender) otId) (sim'.simRecv sender otId) off' = some exp →
      (off' = off → exp = true) ∧
      (off' ≠ off → scratchOcc κ (sim.simSender (1 - sender) otId)
        (sim.simRecv sender otId) off' = some exp)) :
    BankRel C c oc κ (1 - sender) sim' ideal := by
  refine hb.of_commit_slot_step hr hBEq hAnd
    (fun x hx => by unfold otBase; update_simp)
    (fun x hx => Function.update_of_ne (fun h => by subst h; simp [hnone] at hx) _ _)
    (fun x hx => by
      by_cases hEq : x = otBase c κ otId + off
      · subst hEq; exact otBase_add_lt hot hoff
      · rw [Function.update_of_ne hEq] at hx; exact hb.simBitsLt x hx)
    (fun x hge hlt hne => by
      have hDecomp : otBase c κ (slotOTId c κ x) + slotOff c κ x = x := by
        unfold otBase slotOTId slotOff
        have := Nat.div_add_mod (x - c) (comOTStride κ); rw [Nat.mul_comm] at this; omega
      have hOffX : slotOff c κ x < comOTStride κ :=
        Nat.mod_lt _ (by unfold comOTStride; omega)
      have hneX : x ≠ otBase c κ otId + off := fun h => by
        rw [← hDecomp] at h; exact hne (otBase_add_inj hOffX hoff h).1
      rw [Function.update_of_ne hneX, hSameS, fin2_sub_self, hPhNe _ hne]
      exact ⟨rfl, rfl⟩)
    (fun x _ _ _ hDecomp exp hexp => by
      rw [fin2_sub_self] at hexp ⊢
      have hOffX : slotOff c κ x < comOTStride κ :=
        Nat.mod_lt _ (by unfold comOTStride; omega)
      obtain ⟨hOn, hOff⟩ := hSelfOcc (slotOff c κ x) hOffX exp hexp
      by_cases he : slotOff c κ x = off
      · left; rw [← hDecomp, he, Function.update_self, hOn he]; rfl
      · right
        have hneX : x ≠ otBase c κ otId + off := fun h => by
          rw [← hDecomp] at h; exact he (otBase_add_inj hOffX hoff h).2
        rw [Function.update_of_ne hneX]
        exact ⟨rfl, hOff he⟩)

/-- `SlotTrack` equality on all 11 sender-owned fields (preserved across receiver steps). -/
private def sameSenderTrack (t1 t2 : SlotTrack) : Prop :=
  t1.sOpenedCoin = t2.sOpenedCoin ∧ t1.sOpenedAlign = t2.sOpenedAlign ∧
  t1.sOpenedE = t2.sOpenedE ∧ t1.sCS = t2.sCS ∧ t1.sCR = t2.sCR ∧
  t1.sDelta = t2.sDelta ∧ t1.sAlign0 = t2.sAlign0 ∧ t1.sAlign1 = t2.sAlign1 ∧
  t1.sDBit = t2.sDBit ∧ t1.sE0 = t2.sE0 ∧ t1.sE1 = t2.sE1

/-- Helper for `BankRel` on honest `r = 1 - sender ∉ C` when committing the next wire slot at
offset `9 * numPairs κ + 1 + w` and advancing `recvWireLim` from `w` to `w + 1`. -/
private theorem BankRel.of_recv_commit_wire {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId slot w : ℕ} {next : SimRecvPhase} {sim : ComOTSimState} {ideal : ComOTState}
    (hb : BankRel C c oc κ (1 - sender) sim ideal) (hr : (1 - sender) ∉ C) (hot : otId < oc)
    (hOff : 9 * numPairs κ + 1 + w < comOTStride κ)
    (hSlotEq : slot = otBase c κ otId + (9 * numPairs κ + 1 + w))
    (hNone : (sim.simHCom.hcom.bank (1 - sender)).bits slot = none)
    (hOldNotAb : sim.simRecv sender otId ≠ .aborted) (hNextNotAb : next ≠ .aborted)
    (hLims : recvBLim κ next = recvBLim κ (sim.simRecv sender otId) ∧
      recvYLim κ next = recvYLim κ (sim.simRecv sender otId) ∧
      recvULim next = recvULim (sim.simRecv sender otId) ∧
      recvWireLim κ (sim.simRecv sender otId) = w ∧ recvWireLim κ next = w + 1) :
    BankRel C c oc κ (1 - sender)
      ((sim.commitSlot (1 - sender) slot false).setRecv sender otId next) ideal := by
  refine hb.of_recv_commit_single hr hot hOff (hSlotEq ▸ hNone)
    (by simp [ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank,
      hSlotEq]) rfl rfl
    (fun ot' hne => setRecv_ne _ sender sender otId ot' next (Or.inr hne)) fun off _ exp hexp => by
    simp only [ComOTSimState.setRecv, Function.update_self] at hexp
    unfold scratchOcc at hexp ⊢
    by_cases h4 : off < 4 * numPairs κ
    · simp only [h4, ↓reduceIte] at hexp ⊢; exact ⟨fun h => by omega, fun _ => hexp⟩
    · by_cases h5 : off < 5 * numPairs κ
      · simp only [h4, h5, ↓reduceIte] at hexp ⊢; exact ⟨fun h => by omega, fun _ => hexp⟩
      · by_cases h9 : off < 9 * numPairs κ
        · simp only [h4, h5, h9, ↓reduceIte] at hexp ⊢
          refine ⟨fun h => by omega, fun _ => ?_⟩
          cases h1 : next <;> cases h2 : sim.simRecv sender otId <;>
            first | exact absurd h1 hNextNotAb | exact absurd h2 hOldNotAb |
              (simp only [h1, h2] at hLims hexp ⊢; simpa [hLims.1, hLims.2.1] using hexp)
        · simp only [h4, h5, h9, ↓reduceIte] at hexp ⊢
          by_cases hu : off = 9 * numPairs κ
          · simp only [hu, ↓reduceIte] at hexp ⊢
            refine ⟨fun h => by omega, fun _ => ?_⟩
            cases h1 : next <;> cases h2 : sim.simRecv sender otId <;>
              first | exact absurd h1 hNextNotAb | exact absurd h2 hOldNotAb |
                (simp only [h1, h2] at hLims hexp ⊢; simpa [hLims.2.2.1] using hexp)
          · simp only [hu, ↓reduceIte] at hexp ⊢
            have hexp' : decide (off - (9 * numPairs κ + 1) < w + 1) = exp := by
              cases h1 : next with
              | aborted => exact absurd h1 hNextNotAb
              | _ =>
                simp only [h1] at hLims hexp
                exact Option.some.inj (by simpa [hLims.2.2.2.2] using hexp)
            refine ⟨fun hEq => by subst hEq; rw [← hexp', decide_eq_true_iff]; omega, fun hne => ?_⟩
            cases h2 : sim.simRecv sender otId with
            | aborted => exact absurd h2 hOldNotAb
            | _ =>
              simp only [h2] at hLims
              rw [hLims.2.2.2.1, ← hexp']; congr 1
              exact Bool.decide_congr (by constructor <;> intro h <;> omega)

/-- Helper for `BankRel` on honest `r = 1 - sender ∉ C` when only `simRecv sender otId` changes
(with unchanged occupancy limits `recvBLim`, `recvYLim`, `recvULim`, `recvWireLim`) and `op'`
updates only non-user openings on `bank r`. -/
private theorem BankRel.of_recv_openStep {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {sim sim' : ComOTSimState} {ideal : ComOTState}
    (hb : BankRel C c oc κ (1 - sender) sim ideal) (hr : (1 - sender) ∉ C)
    (hOldNotAb : sim.simRecv sender otId ≠ .aborted)
    (hNextNotAb : sim'.simRecv sender otId ≠ .aborted)
    (hLims : recvBLim κ (sim'.simRecv sender otId) = recvBLim κ (sim.simRecv sender otId) ∧
      recvYLim κ (sim'.simRecv sender otId) = recvYLim κ (sim.simRecv sender otId) ∧
      recvULim (sim'.simRecv sender otId) = recvULim (sim.simRecv sender otId) ∧
      recvWireLim κ (sim'.simRecv sender otId) = recvWireLim κ (sim.simRecv sender otId))
    (hPhNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → sim'.simRecv s1 ot1 = sim.simRecv s1 ot1)
    (hAux : sim'.simSender = sim.simSender ∧ sim'.simHCom.andSlots = sim.simHCom.andSlots)
    (hOp : ∃ op', sim'.simHCom.hcom.bank (1 - sender) =
        { sim.simHCom.hcom.bank (1 - sender) with opened := op' } ∧
      (∀ l, l.all (· < c) = true → op' l = (sim.simHCom.hcom.bank (1 - sender)).opened l) ∧
      (∀ l, ((sim.simHCom.hcom.bank (1 - sender)).opened l).isSome = true →
        (op' l).isSome = true)) :
    BankRel C c oc κ (1 - sender) sim' ideal := by
  refine hb.of_open_scratch hr hOp (by rw [hAux.2]) fun ot off => ?_
  rw [hAux.1, fin2_sub_self]
  by_cases hotEq : ot = otId
  · subst hotEq; unfold scratchOcc
    by_cases h4 : off < 4 * numPairs κ
    · simp only [h4, ↓reduceIte]
    · by_cases h5 : off < 5 * numPairs κ
      · simp only [h4, h5, ↓reduceIte]
      · by_cases h9 : off < 9 * numPairs κ
        · simp only [h4, h5, h9, ↓reduceIte]
          cases h1 : sim'.simRecv sender ot <;> cases h2 : sim.simRecv sender ot <;>
            first | exact absurd h1 hNextNotAb | exact absurd h2 hOldNotAb |
              (simp only [h1, h2] at hLims; simp [hLims.1, hLims.2.1])
        · by_cases hu : off = 9 * numPairs κ
          · simp only [hu, ↓reduceIte]
            cases h1 : sim'.simRecv sender ot <;> cases h2 : sim.simRecv sender ot <;>
              first | exact absurd h1 hNextNotAb | exact absurd h2 hOldNotAb |
                (simp only [h1, h2] at hLims; simp [hLims.2.2.1])
          · simp only [h4, h5, h9, hu, ↓reduceIte]
            cases h1 : sim'.simRecv sender ot <;> cases h2 : sim.simRecv sender ot <;>
              first | exact absurd h1 hNextNotAb | exact absurd h2 hOldNotAb |
                (simp only [h1, h2] at hLims; simp [hLims.2.2.2])
  · rw [hPhNe sender ot (Or.inr hotEq)]

/-- Shared `RecvSlotInv` builder for non-aborting, non-finishing `simHandleRecvStep` transitions
where `ideal`, `simSender`, `simRecvAnn`, and `bank sender` are unchanged. -/
private theorem RecvSlotInv.of_step {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {sim sim' : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hR0 : RecvSlotInv C c oc κ sender otId sim ideal track)
    {d d' : SimRecvData} {next : SimRecvPhase} {tr' : SlotTrack}
    (hOldData : (sim.simRecv sender otId).data? = some d)
    (hPh' : sim'.simRecv sender otId = next) (hNextData : next.data? = some d')
    (hAux : sim'.simSender = sim.simSender ∧ sim'.simRecvAnn = sim.simRecvAnn ∧
      sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender ∧
      ∀ j k side, ((sim'.simFOT sender ⟨otId, j, k, side⟩).getD {}).senderMsgs =
        ((sim.simFOT sender ⟨otId, j, k, side⟩).getD {}).senderMsgs)
    (hSubEq : d'.slotC = d.slotC ∧ d'.slotOut = d.slotOut)
    (hIdx : recvIdxOk κ next)
    (hCoinEq : recvCoinSentCond κ tr' next)
    (hAudEq : sender ∉ C → recvAuditedCond κ tr' next)
    (hDelEq : recvOpenedDeltaCond κ tr' next)
    (hDEq : recvOpenedDCond tr' next)
    (hAl0 : tr'.rAlign0 0 = false ∧ tr'.rAlign1 0 = false)
    (hCRDom : ∀ pIdx, (sim'.simSentCoinR sender otId pIdx).isSome = decide (pIdx < tr'.rCoinSent))
    (hData : (∀ pIdx < tr'.rCoinSent, sim'.simSentCoinR sender otId pIdx = some (d'.cRBits pIdx)) ∧
      (sender ∈ C → ∀ pIdx < tr'.rCoinSent,
        let (j, k) := decodePair κ pIdx
        let cSCom := ((sim.simHCom.hcom.bank sender).bits (cSSlot c κ otId j k)).getD false
        tr'.rAudSide pIdx = (cSCom ^^ d'.cRBits pIdx) ∧ tr'.rAudB pIdx = d'.audBBits pIdx) ∧
      (∀ pIdx, recvAudSideCond κ pIdx next →
        tr'.rAudSide pIdx = (d'.cSBits pIdx ^^ d'.cRBits pIdx)) ∧
      (∀ pIdx < tr'.rOpenedDelta, d'.deltaBits pIdx = tr'.rDelta pIdx) ∧
      (∀ j, 1 ≤ j → recvAlignCond κ j next →
        let surv := survSide κ d'.cSBits d'.cRBits
        let delta := fun j' k' => d'.deltaBits (pairIdx κ j' k')
        (sim.simHCom.hcom.bank sender).opened (alignList c κ otId surv delta false j) =
          some (tr'.rAlign0 j) ∧
        (sim.simHCom.hcom.bank sender).opened (alignList c κ otId surv delta true j) =
          some (tr'.rAlign1 j)) ∧
      (next = .stage6Finish d' → tr'.rDBit = d'.dBit))
    (hNoEsc : sender ∈ C → escapeSend κ tr' = false)
    (hAfterRot : ∀ j < majWidth κ, ∀ k < privRep κ, ∀ side,
      recvAfterRotCond κ j k side tr' next →
      ((sim.simHCom.hcom.bank sender).bits (a0Slot c κ otId j k side)).isSome = true ∧
      ((sim.simHCom.hcom.bank sender).bits (a1Slot c κ otId j k side)).isSome = true ∧
      ((sim.simFOT sender ⟨otId, j, k, side⟩).getD {}).senderMsgs.isSome = true)
    (hScrHasS :
      (∀ j < majWidth κ, ∀ k < privRep κ, ∀ side,
        ((sim'.simHCom.hcom.bank (1 - sender)).bits (ySlot c κ otId j k side)).isSome = true →
        ((sim.simFOT sender ⟨otId, j, k, side⟩).getD {}).senderMsgs.isSome = true) ∧
      ((∃ off, 9 * numPairs κ < off ∧ off < comOTStride κ ∧
          ((sim'.simHCom.hcom.bank (1 - sender)).bits (otBase c κ otId + off)).isSome = true) →
        ∀ j < majWidth κ, ∀ k < privRep κ, ∀ side,
          ((sim.simFOT sender ⟨otId, j, k, side⟩).getD {}).senderMsgs.isSome = true))
    (hAfterCS : sender ∈ C → ∀ j < majWidth κ, ∀ k < privRep κ,
      recvAfterWaitCSCond κ j k tr' next →
      ((sim.simHCom.hcom.bank sender).bits (cSSlot c κ otId j k)).isSome = true)
    (hCorTrack : sender ∈ C → ∀ pIdx < tr'.rCoinSent,
      let (j, k) := decodePair κ pIdx
      let aud := tr'.rAudSide pIdx
      let surv := !aud
      (tr'.sFailedAny = false → sideDisagree sim c κ sender otId j k aud (tr'.rAudB pIdx) = false) ∧
      (tr'.sBadBlock j = false → sideConsistent sim c κ sender otId j k surv = true))
    (hSFail : sender ∈ C → tr'.sFailedAny = true →
      ∃ pIdx < tr'.rCoinSent, let (j, k) := decodePair κ pIdx
        sideDisagree sim c κ sender otId j k (tr'.rAudSide pIdx) (tr'.rAudB pIdx) = true)
    (hAudPass : sender ∈ C → ∀ pIdx < numPairs κ, recvAudPassCond pIdx next →
      let (j, k) := decodePair κ pIdx
      sideDisagree sim c κ sender otId j k (tr'.rAudSide pIdx) (tr'.rAudB pIdx) = false)
    (hNoFail : sender ∈ C → 6 ≤ next.stage → next ≠ .aborted → tr'.sFailedAny = false)
    (hNoEarlySub : sender ∈ C → next.stage ≤ 11 → (ideal.otSlots sender otId).senderSub = none)
    (hPairSync : sender ∉ C → ∀ pIdx, recvAudSideCond κ pIdx next →
      pIdx < tr'.sOpenedCoin ∧ d'.cSBits pIdx = tr'.sCS pIdx ∧
      (∀ dS, (sim.simSender sender otId).data? = some dS →
        5 ≤ (sim.simSender sender otId).stage → d'.cRBits pIdx = tr'.sCR pIdx))
    (hRDelta : ∀ pIdx < tr'.rOpenedDelta, let (j, k) := decodePair κ pIdx
      (sim'.simHCom.hcom.bank (1 - sender)).opened [bSlot c κ otId j k !tr'.rAudSide pIdx,
        uSlot c κ otId] = some (tr'.rDelta pIdx))
    (hRDeltaDom : ∀ j < majWidth κ, ∀ k < privRep κ, ∀ side v,
      (sim'.simHCom.hcom.bank (1 - sender)).opened [bSlot c κ otId j k side, uSlot c κ otId] =
        some v →
      pairIdx κ j k < tr'.rOpenedDelta ∧ side = !tr'.rAudSide (pairIdx κ j k) ∧
        v = tr'.rDelta (pairIdx κ j k))
    (hRDBit : tr'.rOpenedD = true →
      (sim'.simHCom.hcom.bank (1 - sender)).opened (dOpenList c κ otId d'.slotC) = some tr'.rDBit)
    (hRDOpenDom : ∀ sc < c, ∀ v,
      (sim'.simHCom.hcom.bank (1 - sender)).opened (dOpenList c κ otId sc) = some v →
      tr'.rOpenedD = true ∧ v = tr'.rDBit)
    (hNoFin : ∀ sOut sC e0 e1, sOut < c →
      (sim'.simHCom.hcom.bank (1 - sender)).opened (finalCheckList c κ otId sOut sC e0 e1) = none) :
    RecvSlotInv C c oc κ sender otId sim' ideal (track.set sender otId tr') := by
  have hOldNe : sim.simRecv sender otId ≠ .idle ∧ sim.simRecv sender otId ≠ .aborted ∧
      ∀ s0 s1 sl, sim.simRecv sender otId ≠ .done s0 s1 sl := by
    cases h0 : sim.simRecv sender otId <;> simp only [h0, SimRecvPhase.data?] at hOldData <;>
      first | (cases hOldData; done) | exact ⟨by simp, by simp, fun _ _ _ => by simp⟩
  have hNextNe : next ≠ .idle ∧ next ≠ .aborted ∧ ∀ s0 s1 sl, next ≠ .done s0 s1 sl := by
    cases next <;> simp only [SimRecvPhase.data?] at hNextData <;>
      first | (cases hNextData; done) | exact ⟨by simp, by simp, fun _ _ _ => by simp⟩
  have hTrSelf : (track.set sender otId tr') sender otId = tr' := by simp [MidTrack.set]
  have hSideEq : ∀ j k side β,
      sideDisagree sim' c κ sender otId j k side β = sideDisagree sim c κ sender otId j k side β :=
    fun j k side β => by simp only [sideDisagree, hAux.2.2.1, hAux.2.2.2]
  exact
    { annMatch := fun sub h => by rw [hAux.2.1] at h; exact hR0.annMatch sub h
      idealSubValid := hR0.idealSubValid
      idleIff := by
        rw [hPh', hAux.2.1]; simp only [hNextNe.1, false_iff]
        exact hR0.annSome_of_ne_idle hOldNe.1
      dataSub := fun d1 hd1 => by
        rw [hPh', hNextData, Option.some.injEq] at hd1; subst hd1
        have hSub := hR0.dataSub d hOldData; rwa [hSubEq.1, hSubEq.2]
      doneIff := fun s0 s1 sl => by
        rw [hPh']; simp [hNextNe.2.2 s0 s1 sl, hR0.notDelivered_of_ne_done hOldNe.2.2]
      doneHasOut := fun s0 s1 sl h => by rw [hPh'] at h; exact absurd h (hNextNe.2.2 s0 s1 sl)
      delHasSub := hR0.delHasSub
      abortedIff := by rw [hPh']; simp [hNextNe.2.1, hR0.notAborted_of_ne_aborted hOldNe.2.1]
      notBothDoneAborted := hR0.notBothDoneAborted
      idxBounds := by rw [hPh']; cases next <;> exact hIdx
      rCoinSentEq := by dsimp only; rw [hPh', hTrSelf]; cases next <;> exact hCoinEq
      rAuditedEq := fun hNC => by dsimp only; rw [hPh', hTrSelf]; cases next <;> exact hAudEq hNC
      rOpenedDeltaEq := by dsimp only; rw [hPh', hTrSelf]; cases next <;> exact hDelEq
      rOpenedDEq := by dsimp only; rw [hPh', hTrSelf]; cases next <;> exact hDEq
      rAlignZero := by rw [hTrSelf]; exact hAl0
      sentCoinRDom := fun p => by rw [hTrSelf]; exact hCRDom p
      trackDataMatch := fun d1 hd1 => by
        rw [hPh', hNextData, Option.some.injEq] at hd1; subst hd1; dsimp only; rw [hPh', hTrSelf]
        exact ⟨hData.1, fun hC p hp => by rw [hAux.2.2.1]; exact hData.2.1 hC p hp,
          fun p hp => hData.2.2.1 p (by cases next <;> exact hp), hData.2.2.2.1, hAl0.1, hAl0.2,
          fun j hj1 hj2 => by rw [hAux.2.2.1]; exact hData.2.2.2.2.1 j hj1 (by cases next <;>
            exact hj2),
          hData.2.2.2.2.2⟩
      noEscapeSend := fun hC => by rw [hTrSelf]; exact hNoEsc hC
      afterRotRecv := fun j hj k hk side h => by
        rw [hPh', hTrSelf] at h; rw [hAux.2.2.1, hAux.2.2.2]
        exact hAfterRot j hj k hk side (by cases next <;> exact h)
      recvScratchHasSender :=
        ⟨fun j hj k hk side hy => by rw [hAux.2.2.2]; exact hScrHasS.1 j hj k hk side hy,
         fun hex j hj k hk side => by rw [hAux.2.2.2]; exact hScrHasS.2 hex j hj k hk side⟩
      afterWaitCoinS := fun hC j hj k hk h => by
        rw [hPh', hTrSelf] at h; rw [hAux.2.2.1]
        exact hAfterCS hC j hj k hk (by cases next <;> exact h)
      corruptSendCoinTrack := fun hC p hp => by
        rw [hTrSelf] at hp ⊢; dsimp only [sideConsistent]
        simp only [hSideEq]; exact hCorTrack hC p hp
      sFailedAnyWitness := fun hC hF => by
        rw [hTrSelf] at hF ⊢; dsimp only; simp only [hSideEq]; exact hSFail hC hF
      corruptSendAudPassed := fun hC p hp h => by
        rw [hPh'] at h; rw [hTrSelf]; dsimp only; simp only [hSideEq]
        exact hAudPass hC p hp (by cases next <;> exact h)
      corruptSendNoFailAfterAudit := fun hC hSt hAb => by
        rw [hPh'] at hSt hAb; rw [hTrSelf]; exact hNoFail hC hSt hAb
      corruptSenderNoEarlySub := fun hC hSt => by rw [hPh'] at hSt; exact hNoEarlySub hC hSt
      honestPairSync := fun hNC d1 hd1 p hp => by
        rw [hPh', hNextData, Option.some.injEq] at hd1; subst hd1; rw [hPh'] at hp; dsimp only
        rw [hTrSelf, hAux.1]; exact hPairSync hNC p (by cases next <;> exact hp)
      rDeltaOpened := fun p hp => by rw [hTrSelf] at hp ⊢; exact hRDelta p hp
      rDeltaOpenDom := fun j hj k hk side v hv =>
        by rw [hTrSelf]; exact hRDeltaDom j hj k hk side v hv
      rDBitOpened := fun hD d1 hd1 => by
        rw [hPh', hNextData, Option.some.injEq] at hd1; subst hd1; rw [hTrSelf] at hD ⊢
        exact hRDBit hD
      rDOpenDom := fun sc hsc v hv => by rw [hTrSelf]; exact hRDOpenDom sc hsc v hv
      noEarlyFinalOpen := fun sOut sC e0 e1 hlt _ => hNoFin sOut sC e0 e1 hlt }

/-- Bundles the 7 post-audit `RecvSlotInv` obligations (`afterWaitCoinS` through `honestPairSync`)
when `sim.simRecv sender otId` is already at stage `≥ 6` (non-aborted) and the coin/audit fields
of `d'` and `tr'` are unchanged. -/
private theorem RecvSlotInv.postAudit_carry {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hR0 : RecvSlotInv C c oc κ sender otId sim ideal track)
    {d d' : SimRecvData} {next : SimRecvPhase} {tr' : SlotTrack}
    (hOldData : (sim.simRecv sender otId).data? = some d)
    (hStage : 6 ≤ (sim.simRecv sender otId).stage) (hNeAb : sim.simRecv sender otId ≠ .aborted)
    (hSameD : d'.cSBits = d.cSBits ∧ d'.cRBits = d.cRBits)
    (hSameTr : tr'.rCoinSent = (track sender otId).rCoinSent ∧
      tr'.rAudSide = (track sender otId).rAudSide ∧ tr'.rAudB = (track sender otId).rAudB ∧
      tr'.sFailedAny = (track sender otId).sFailedAny ∧
      tr'.sBadBlock = (track sender otId).sBadBlock ∧
      tr'.sOpenedCoin = (track sender otId).sOpenedCoin ∧
      tr'.sCS = (track sender otId).sCS ∧ tr'.sCR = (track sender otId).sCR)
    (hAudLt : ∀ p, recvAudSideCond κ p next → p < numPairs κ) :
    (sender ∈ C → ∀ j < majWidth κ, ∀ k < privRep κ, recvAfterWaitCSCond κ j k tr' next →
      ((sim.simHCom.hcom.bank sender).bits (cSSlot c κ otId j k)).isSome = true) ∧
    (sender ∈ C → ∀ pIdx < tr'.rCoinSent, let (j, k) := decodePair κ pIdx
      let aud := tr'.rAudSide pIdx; let surv := !aud
      (tr'.sFailedAny = false → sideDisagree sim c κ sender otId j k aud (tr'.rAudB pIdx) = false) ∧
      (tr'.sBadBlock j = false → sideConsistent sim c κ sender otId j k surv = true)) ∧
    (sender ∈ C → tr'.sFailedAny = true → ∃ pIdx < tr'.rCoinSent, let (j, k) := decodePair κ pIdx
      sideDisagree sim c κ sender otId j k (tr'.rAudSide pIdx) (tr'.rAudB pIdx) = true) ∧
    (sender ∈ C → ∀ pIdx < numPairs κ, recvAudPassCond pIdx next → let (j, k) := decodePair κ pIdx
      sideDisagree sim c κ sender otId j k (tr'.rAudSide pIdx) (tr'.rAudB pIdx) = false) ∧
    (sender ∈ C → 6 ≤ next.stage → next ≠ .aborted → tr'.sFailedAny = false) ∧
    (sender ∈ C → next.stage ≤ 11 → (ideal.otSlots sender otId).senderSub = none) ∧
    (sender ∉ C → ∀ pIdx, recvAudSideCond κ pIdx next →
      pIdx < tr'.sOpenedCoin ∧ d'.cSBits pIdx = tr'.sCS pIdx ∧
      (∀ dS, (sim.simSender sender otId).data? = some dS →
        5 ≤ (sim.simSender sender otId).stage → d'.cRBits pIdx = tr'.sCR pIdx)) := by
  have hPh6 : ∀ (P : SimRecvPhase → Prop),
      (∀ ph, ph.data? = some d → 6 ≤ ph.stage → ph.stage ≤ 11 → ph ≠ .aborted → P ph) →
      P (sim.simRecv sender otId) := fun P hP => by
    cases h : sim.simRecv sender otId <;>
      simp only [h, SimRecvPhase.data?, SimRecvPhase.stage] at hOldData hStage hNeAb <;>
      first | (cases hOldData; done) | omega |
        exact hP _ hOldData hStage (by simp [SimRecvPhase.stage]) hNeAb
  refine ⟨fun hC j hj k hk _ => hR0.afterWaitCoinS hC j hj k hk (Or.inl (by
      cases h : sim.simRecv sender otId <;>
        simp only [h, SimRecvPhase.data?, SimRecvPhase.stage] at hOldData hStage hNeAb ⊢ <;>
        first | (cases hOldData; done) | omega | exact ⟨by omega, hNeAb⟩)),
    by simp only [hSameTr.1, hSameTr.2.1, hSameTr.2.2.1, hSameTr.2.2.2.1, hSameTr.2.2.2.2.1]
       exact hR0.corruptSendCoinTrack,
    by simp only [hSameTr.1, hSameTr.2.1, hSameTr.2.2.1, hSameTr.2.2.2.1]
       exact hR0.sFailedAnyWitness,
    fun hC p hp _ => by
      simp only [hSameTr.2.1, hSameTr.2.2.1]
      exact hR0.corruptSendAudPassed hC p hp (by
        cases h : sim.simRecv sender otId <;>
          simp only [h, SimRecvPhase.data?, SimRecvPhase.stage] at hOldData hStage hNeAb ⊢ <;>
          first | (cases hOldData; done) | omega | exact ⟨by omega, hNeAb⟩),
    fun hC _ _ => by rw [hSameTr.2.2.2.1]; exact hR0.corruptSendNoFailAfterAudit hC hStage hNeAb,
    fun hC _ =>
      hR0.corruptSenderNoEarlySub hC (hPh6 (fun ph => ph.stage ≤ 11) fun _ _ _ h11 _ => h11),
    fun hNC p hp => by
      simp only [hSameD.1, hSameD.2, hSameTr.2.2.2.2.2.1, hSameTr.2.2.2.2.2.2.1,
        hSameTr.2.2.2.2.2.2.2]
      exact hR0.honestPairSync hNC d hOldData p (by
        cases h : sim.simRecv sender otId <;>
          simp only [h, SimRecvPhase.data?, SimRecvPhase.stage] at hOldData hStage ⊢ <;>
          first | (cases hOldData; done) | omega | exact ⟨by omega, hAudLt p hp⟩)⟩

/-! ### Receiver phases `rotChoose`, `rotRecv`, `waitCoinS`, `coinSend` -/

private theorem goodInv_recvStep_rotChoose {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ}
    (hph : sim.simRecv sender otId = .rotChoose d idx) :
    let rc := decodeRot κ idx
    let sid : ComOTSid := ⟨otId, rc.block, rc.idx, rc.side⟩
    let s1 := sim.commitSlot (1 - sender) (bSlot (cap κ) κ otId rc.block rc.idx rc.side) false
    let st0 := (s1.simFOT sender sid).getD {}
    let st1 := if st0.receiverChoice.isNone then { st0 with receiverChoice := some false } else st0
    let s2 := s1.setFOT sender sid st1
    let next := if idx + 1 < numRots κ then .rotChoose d (idx + 1) else .rotRecv d 0
    GoodInv C cap otCap κ (s2.setRecv sender otId next) ideal track := by
  intro rc sid s1 st0 st1 s2 next
  let sim' := s2.setRecv sender otId next
  have hR0 := hInv.recvSlot sender hr otId hot
  have hidx : idx < numRots κ := by simpa [hph] using hR0.idxBounds
  have hdec := decodeRot_lt hidx
  have hRotEq : rotIdx κ rc.block rc.idx rc.side = idx := rotIdx_decodeRot κ idx
  have hOff : 5 * numPairs κ + 2 * idx < comOTStride κ := by
    unfold numRots at hidx; unfold comOTStride; omega
  have hbEq : bSlot (cap κ) κ otId rc.block rc.idx rc.side =
      otBase (cap κ) κ otId + (5 * numPairs κ + 2 * idx) := by
    unfold bSlot; rw [hRotEq]; omega
  have hbNone : (sim.simHCom.hcom.bank (1 - sender)).bits
      (bSlot (cap κ) κ otId rc.block rc.idx rc.side) = none := by
    rw [hbEq]; apply (hInv.bankRel (1 - sender)).scratch_bit_none hr hot hOff
    rw [fin2_sub_self, hph]; unfold scratchOcc
    have h1 : ¬(5 * numPairs κ + 2 * idx < 4 * numPairs κ) := by omega
    have h2 : ¬(5 * numPairs κ + 2 * idx < 5 * numPairs κ) := by omega
    have h3 : 5 * numPairs κ + 2 * idx < 9 * numPairs κ := by unfold numRots at hidx; omega
    simp only [h1, h2, h3, ↓reduceIte, recvBLim]
    have hm : (5 * numPairs κ + 2 * idx - 5 * numPairs κ) % 2 = 0 := by omega
    have hd : (5 * numPairs κ + 2 * idx - 5 * numPairs κ) / 2 = idx := by omega
    simp
  have hBankR : BankRel C (cap κ) (otCap κ) κ (1 - sender) sim' ideal := by
    refine (hInv.bankRel (1 - sender)).of_recv_commit_single hr hot hOff (hbEq ▸ hbNone)
      (by simp [sim', s2, s1, ComOTSimState.setRecv, ComOTSimState.setFOT, ComOTSimState.commitSlot,
        ComOTSimState.setBank, hbEq]) rfl rfl
      (fun ot' hne => setRecv_ne s2 sender sender otId ot' next (Or.inr hne)) fun off _ exp hexp =>
        by
      simp only [sim', ComOTSimState.setRecv, Function.update_self] at hexp; rw [hph]
      unfold scratchOcc at hexp ⊢
      by_cases h4 : off < 4 * numPairs κ
      · simp only [h4, ↓reduceIte] at hexp ⊢; exact ⟨fun h => by omega, fun _ => hexp⟩
      · by_cases h5 : off < 5 * numPairs κ
        · simp only [h4, h5, ↓reduceIte] at hexp ⊢; exact ⟨fun h => by omega, fun _ => hexp⟩
        · by_cases h9 : off < 9 * numPairs κ
          · simp only [h4, h5, h9, ↓reduceIte] at hexp ⊢
            refine ⟨fun hEq => ?_, fun hne => ?_⟩
            · subst hEq
              have hm : (5 * numPairs κ + 2 * idx - 5 * numPairs κ) % 2 = 0 := by omega
              have hd : (5 * numPairs κ + 2 * idx - 5 * numPairs κ) / 2 = idx := by omega
              dsimp only [next] at hexp; split_ifs at hexp with hlt <;>
                (dsimp only at hexp; simp only [hd, Option.some.injEq] at hexp
                 rw [← hexp, decide_eq_true_iff]; simp only [recvBLim]; omega)
            · have hrel : (off - 5 * numPairs κ) % 2 = 0 ∨ (off - 5 * numPairs κ) % 2 = 1 := by
                omega
              rcases hrel with hm | hm
              · have hneDiv : (off - 5 * numPairs κ) / 2 ≠ idx := by omega
                dsimp only [next] at hexp; split_ifs at hexp with hlt <;>
                  (dsimp only at hexp ⊢; simp only [hm, ↓reduceIte, Option.some.injEq] at hexp ⊢
                   rw [← hexp]; refine Bool.decide_congr ?_; simp only [recvBLim]
                   constructor <;> intro h <;> omega)
              · dsimp only [next] at hexp
                by_cases hlt : idx + 1 < numRots κ <;>
                  (simp only [hlt, ↓reduceIte, hm, Nat.one_ne_zero] at hexp ⊢; exact hexp)
          · simp only [h4, h5, h9, ↓reduceIte] at hexp ⊢
            refine ⟨fun h => by unfold numRots at hidx; omega, fun _ => ?_⟩
            by_cases hu : off = 9 * numPairs κ
            · simp only [hu, ↓reduceIte] at hexp ⊢
              dsimp only [next] at hexp; split_ifs at hexp <;> exact hexp
            · simp only [hu, ↓reduceIte] at hexp ⊢
              dsimp only [next] at hexp; split_ifs at hexp <;> exact hexp
  have hRcNone : st0.receiverChoice = none := by
    have hOld := (hInv.fotRel.honestRecvInRange sender hr sid hot hdec.1 hdec.2
      (by dsimp only [sid]; simp [hph])).1
    simp only [sid, hph, recvBLim, hRotEq, lt_self_iff_false, decide_false] at hOld
    dsimp only [st0, s1, ComOTSimState.commitSlot, ComOTSimState.setBank]
    cases h : ((sim.simFOT sender sid).getD {}).receiverChoice
    · rfl
    · simp [sid, h] at hOld
  have hDelF : st0.delivered = false := by
    cases hd : st0.delivered
    · rfl
    · dsimp only [st0, s1, ComOTSimState.commitSlot, ComOTSimState.setBank] at hd hRcNone
      have h2 := (hInv.fotRel.delHasBoth sender sid hd).2
      rw [hRcNone] at h2; cases h2
  have hSt1 : st1 = { st0 with receiverChoice := some false } := by simp [st1, hRcNone]
  have hFot : FotRel C (cap κ) (otCap κ) κ sim' track := by
    refine hInv.fotRel.of_rot_step (dir := sender) (sid := sid)
      ⟨hot, hdec.1, hdec.2⟩ rfl
      (fun d' sid' hne => setFOT_ne s1 sender d' sid sid' st1 hne)
      (by simp [sim', s2, ComOTSimState.setRecv, ComOTSimState.setFOT, hSt1, hDelF])
      (fun d' hd' sid' h1 h2 h3 hab => by
        have hS := hInv.fotRel.honestSenderInRange d' hd' sid' h1 h2 h3 hab
        by_cases hEq : d' = sender ∧ sid' = sid
        · rcases hEq with ⟨rfl, rfl⟩
          simp only [sim', s2, ComOTSimState.setRecv, ComOTSimState.setFOT, Function.update_self,
            Option.getD_some, hSt1]; exact hS
        · rw [show sim'.simFOT d' sid' = sim.simFOT d' sid' from
            setFOT_ne s1 sender d' sid sid' st1 (not_and_or.mp hEq)]; exact hS)
      (fun d' hd' sid' h1 h2 h3 hab => by
        by_cases hEq : d' = sender ∧ sid'.otId = otId
        · rcases hEq with ⟨rfl, h2'⟩
          by_cases hSid : sid' = sid
          · subst hSid
            have hotSid : sid.otId = otId := rfl
            simp only [sim', s2, ComOTSimState.setRecv, ComOTSimState.setFOT, hotSid,
              Function.update_self, Option.getD_some, hSt1, Option.isSome_some]
            refine ⟨?_, fun _ => trivial⟩
            symm; dsimp only [next, sid]; rw [hRotEq]; split_ifs with hlt <;>
              (rw [decide_eq_true_iff]; simp only [recvBLim]; omega)
          · rw [show sim'.simFOT d' sid' = sim.simFOT d' sid' from
              setFOT_ne s1 d' d' sid sid' st1 (Or.inr hSid)]
            have hOld := hInv.fotRel.honestRecvInRange d' hd' sid' h1 h2 h3 (by simp [h2', hph])
            rw [h2', hph] at hOld; dsimp only [recvBLim] at hOld
            have hrtLt : rotIdx κ sid'.block sid'.idx sid'.side < numRots κ :=
              rotIdx_lt h2 h3 sid'.side
            have hneRot : rotIdx κ sid'.block sid'.idx sid'.side ≠ idx := fun hEqR => hSid (by
              have hd := congrArg (decodeRot κ) hEqR
              rw [decodeRot_rotIdx h3] at hd
              cases sid' with
              | mk o b i s =>
                simp only [sid, rc, ComOTSid.mk.injEq] at h2' ⊢
                exact ⟨h2', congrArg RotCoord.block hd, congrArg RotCoord.idx hd,
                  congrArg RotCoord.side hd⟩)
            simp only [sim', ComOTSimState.setRecv, h2', Function.update_self]
            refine ⟨hOld.1.trans ?_, fun hlt' => hOld.2 ?_⟩
            · refine Bool.decide_congr ?_
              dsimp only [next]; split_ifs <;> simp only [recvBLim] <;>
                (constructor <;> intro h <;> omega)
            · dsimp only [next] at hlt'
              split_ifs at hlt' <;> simp only [recvBLim] at hlt' <;> omega
        · rw [show sim'.simFOT d' sid' = sim.simFOT d' sid' from
            setFOT_ne s1 sender d' sid sid' st1 (Or.imp id (fun h heq =>
              h (heq ▸ rfl)) (not_and_or.mp hEq))]
          rw [setRecv_ne s2 sender d' otId sid'.otId next (not_and_or.mp hEq)] at hab ⊢
          exact hInv.fotRel.honestRecvInRange d' hd' sid' h1 h2 h3 hab)
      (fun d' hd' ot' hot' j' hj' k' hk' side' β hSome => by
        rcases hInv.fotRel.simABitsKnown d' hd' ot' hot' j' hj' k' hk' side' β hSome with
          ⟨hC', hSM', hRC⟩ | ⟨h2, h3⟩
        · have hneD : d' ≠ sender := fun h => hr (h ▸ hC')
          have hF : sim'.simFOT d' ⟨ot', j', k', side'⟩ = sim.simFOT d' ⟨ot', j', k', side'⟩ :=
            setFOT_ne s1 sender d' sid _ st1 (Or.inl hneD)
          exact Or.inl ⟨hC', by rw [hF]; exact hSM', by rw [hF]; exact hRC⟩
        · exact Or.inr ⟨h2, h3.imp id fun ⟨hC', hSide, hβ⟩ => ⟨hC', hSide, by
            have hneD : 1 - d' ≠ 1 - sender := fun h => hr (h ▸ hC')
            simp [sim', s2, s1, ComOTSimState.setRecv, ComOTSimState.setFOT,
              ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_of_ne hneD, hβ]⟩⟩)
  have hOpEq : (sim'.simHCom.hcom.bank (1 - sender)).opened =
      (sim.simHCom.hcom.bank (1 - sender)).opened := by
    simp [sim', s2, s1, ComOTSimState.setRecv, ComOTSimState.setFOT, ComOTSimState.commitSlot,
      ComOTSimState.setBank]
  rw [← MidTrack.set_self_eq track sender otId]
  refine goodInv_recv_frame hInv hr hot (tr' := track sender otId)
    ⟨rfl, rfl, rfl, rfl,
      by simp [s2, s1, ComOTSimState.setRecv, ComOTSimState.setFOT, ComOTSimState.commitSlot,
        ComOTSimState.setBank, Function.update_of_ne (show sender ≠ 1 - sender by omega)], rfl⟩
    (fun s' ot' hne => setRecv_ne s2 sender s' otId ot' next hne)
    (fun _ _ _ => rfl)
    (fun s' ot' hne j k side => setFOT_ne s1 sender s' sid ⟨ot', j, k, side⟩ st1
      (hne.imp id fun ho hEq => ho (congrArg ComOTSid.otId hEq)))
    (fun id hid => by
      simp only [s2, s1, ComOTSimState.setRecv, ComOTSimState.setFOT,
        ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_self]
      exact Function.update_of_ne (fun h => by subst h; simp [hbNone] at hid) _ _)
    (fun ot' hne off _ hhi hb => by
      simp only [s2, s1, ComOTSimState.setRecv, ComOTSimState.setFOT,
        ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_self] at hb
      have hneSlot : otBase (cap κ) κ ot' + off ≠ bSlot (cap κ) κ otId rc.block rc.idx rc.side := by
        rw [hbEq]; intro hEq; exact hne (otBase_add_inj hhi hOff hEq).1
      rwa [Function.update_of_ne hneSlot] at hb)
    (fun _ _ _ _ => by rw [hOpEq]) (fun _ _ _ => by rw [hOpEq]) hBankR
    (by rw [MidTrack.set_self_eq]; exact hFot)
    (fun hs => (hInv.senderSlot sender hs otId hot).of_recv_step hr
      ⟨rfl, rfl, rfl,
        by simp [s2, s1, ComOTSimState.setRecv, ComOTSimState.setFOT, ComOTSimState.commitSlot,
          ComOTSimState.setBank, Function.update_of_ne (show sender ≠ 1 - sender by omega)]⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => by rw [hOpEq]; exact h)
      (fun _ _ _ h => by rw [hOpEq]; exact h) (fun _ _ _ _ _ => by rw [hOpEq])) ?_
  have hCoin0 : (track sender otId).rCoinSent = 0 := by simpa [hph] using hR0.rCoinSentEq
  have hDel0 : (track sender otId).rOpenedDelta = 0 := by simpa [hph] using hR0.rOpenedDeltaEq
  have hD0 : (track sender otId).rOpenedD = false := by simpa [hph] using hR0.rOpenedDEq
  have hT0 := hR0.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  refine hR0.of_step (d := d) (d' := d) (next := next) (tr' := track sender otId)
    (by simp [hph, SimRecvPhase.data?]) (by simp [ComOTSimState.setRecv])
    (by dsimp only [next]; split_ifs <;> rfl)
    ⟨rfl, rfl,
      by simp [s2, s1, ComOTSimState.setRecv, ComOTSimState.setFOT, ComOTSimState.commitSlot,
        ComOTSimState.setBank, Function.update_of_ne (show sender ≠ 1 - sender by omega)],
      fun j k side => by
        by_cases hEq : (⟨otId, j, k, side⟩ : ComOTSid) = sid
        · rw [hEq]; simp [s2, s1, ComOTSimState.setRecv, ComOTSimState.setFOT,
            ComOTSimState.commitSlot, ComOTSimState.setBank, hSt1, st0]
        · rw [show sim'.simFOT sender ⟨otId, j, k, side⟩ = sim.simFOT sender ⟨otId, j, k, side⟩ from
            setFOT_ne s1 sender sender sid _ st1 (Or.inr hEq)]⟩
    ⟨rfl, rfl⟩
    (by dsimp only [next]; split_ifs with hlt
        · exact hlt
        · dsimp only [recvIdxOk]; unfold numRots; have := numPairs_pos κ; omega)
    (by dsimp only [next]; split_ifs <;> exact hCoin0)
    (fun hNC => by
      have hA0 : (track sender otId).rAudited = 0 := by simpa [hph] using hR0.rAuditedEq hNC
      dsimp only [next]; split_ifs <;> exact hA0)
    (by dsimp only [next]; split_ifs <;> exact hDel0)
    (by dsimp only [next]; split_ifs <;> exact hD0)
    hR0.rAlignZero hR0.sentCoinRDom
    ⟨hT0.1, hT0.2.1,
      fun _ h => by dsimp only [next] at h; split_ifs at h <;>
        simp [recvAudSideCond, SimRecvPhase.stage] at h,
      hT0.2.2.2.1,
      fun _ _ h => by dsimp only [next] at h; split_ifs at h <;>
        simp [recvAlignCond, SimRecvPhase.stage] at h,
      fun h => by dsimp only [next] at h; split_ifs at h⟩
    hR0.noEscapeSend
    (fun _ _ _ _ _ h => by
      dsimp only [next] at h
      split_ifs at h <;> simp [recvAfterRotCond, SimRecvPhase.stage, hCoin0] at h)
    ⟨fun j hj k hk side hy => by
      simp only [s2, s1, ComOTSimState.setRecv, ComOTSimState.setFOT,
        ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_self] at hy
      have hne : ySlot (cap κ) κ otId j k side ≠ bSlot (cap κ) κ otId rc.block rc.idx rc.side := by
        unfold ySlot bSlot; omega
      rw [Function.update_of_ne hne] at hy
      exact hR0.recvScratchHasSender.1 j hj k hk side hy,
     fun ⟨off, hlo, hhi, hb⟩ => by
      simp only [s2, s1, ComOTSimState.setRecv, ComOTSimState.setFOT,
        ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_self] at hb
      have hne : otBase (cap κ) κ otId + off ≠ bSlot (cap κ) κ otId rc.block rc.idx rc.side := by
        rw [hbEq]; unfold numRots at hidx; omega
      rw [Function.update_of_ne hne] at hb
      exact hR0.recvScratchHasSender.2 ⟨off, hlo, hhi, hb⟩⟩
    (fun _ _ _ _ _ h => by
      dsimp only [next] at h
      split_ifs at h <;> simp [recvAfterWaitCSCond, SimRecvPhase.stage, hCoin0] at h)
    hR0.corruptSendCoinTrack hR0.sFailedAnyWitness
    (fun _ _ _ h => by dsimp only [next] at h; split_ifs at h <;>
      simp [recvAudPassCond, SimRecvPhase.stage] at h)
    (fun _ h => by dsimp only [next] at h; split_ifs at h <;> simp [SimRecvPhase.stage] at h)
    (fun hC _ => hR0.corruptSenderNoEarlySub hC (by simp [hph, SimRecvPhase.stage]))
    (fun _ _ h => by dsimp only [next] at h; split_ifs at h <;>
      simp [recvAudSideCond, SimRecvPhase.stage] at h)
    (fun p hp => by rw [hOpEq]; exact hR0.rDeltaOpened p hp)
    (fun j' hj' k' hk' side' v hv =>
      by rw [hOpEq] at hv; exact hR0.rDeltaOpenDom j' hj' k' hk' side' v hv)
    (fun h => by rw [hD0] at h; cases h)
    (fun sc hsc v hv => by rw [hOpEq] at hv; exact hR0.rDOpenDom sc hsc v hv)
    (fun sOut sC e0 e1 hlt => by
      rw [hOpEq]; exact hR0.noEarlyFinalOpen sOut sC e0 e1 hlt (Or.inl fun _ _ _ => by simp [hph]))

private theorem goodInv_recvStep_rotRecv {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ}
    (hph : sim.simRecv sender otId = .rotRecv d idx)
    (hDelA0 : (sim.simHCom.hcom.bank sender).comDelivered
      (a0Slot (cap κ) κ otId (decodeRot κ idx).block (decodeRot κ idx).idx
        (decodeRot κ idx).side) = true)
    (hDelA1 : (sim.simHCom.hcom.bank sender).comDelivered
      (a1Slot (cap κ) κ otId (decodeRot κ idx).block (decodeRot κ idx).idx
        (decodeRot κ idx).side) = true)
    (hSM : ((sim.simFOT sender ⟨otId, (decodeRot κ idx).block, (decodeRot κ idx).idx,
      (decodeRot κ idx).side⟩).getD {}).senderMsgs.isSome = true) :
    let rc := decodeRot κ idx
    let s1 := sim.commitSlot (1 - sender) (ySlot (cap κ) κ otId rc.block rc.idx rc.side) false
    let next := if idx + 1 < numRots κ then .rotRecv d (idx + 1) else .waitCoinS d 0
    GoodInv C cap otCap κ (s1.setRecv sender otId next) ideal track := by
  intro rc s1 next
  let sim' := s1.setRecv sender otId next
  have hR0 := hInv.recvSlot sender hr otId hot
  have hidx : idx < numRots κ := by simpa [hph] using hR0.idxBounds
  have hdec := decodeRot_lt hidx
  have hRotEq : rotIdx κ rc.block rc.idx rc.side = idx := rotIdx_decodeRot κ idx
  have hOff : 5 * numPairs κ + 2 * idx + 1 < comOTStride κ := by
    unfold numRots at hidx; unfold comOTStride; omega
  have hyEq : ySlot (cap κ) κ otId rc.block rc.idx rc.side =
      otBase (cap κ) κ otId + (5 * numPairs κ + 2 * idx + 1) := by
    unfold ySlot; rw [hRotEq]; omega
  have hyNone : (sim.simHCom.hcom.bank (1 - sender)).bits
      (ySlot (cap κ) κ otId rc.block rc.idx rc.side) = none := by
    rw [hyEq]; apply (hInv.bankRel (1 - sender)).scratch_bit_none hr hot hOff
    rw [fin2_sub_self, hph]; unfold scratchOcc
    have h1 : ¬(5 * numPairs κ + 2 * idx + 1 < 4 * numPairs κ) := by omega
    have h2 : ¬(5 * numPairs κ + 2 * idx + 1 < 5 * numPairs κ) := by omega
    have h3 : 5 * numPairs κ + 2 * idx + 1 < 9 * numPairs κ := by unfold numRots at hidx; omega
    simp only [h1, h2, h3, ↓reduceIte, recvYLim]
    have hm : (5 * numPairs κ + 2 * idx + 1 - 5 * numPairs κ) % 2 ≠ 0 := by omega
    have hd : (5 * numPairs κ + 2 * idx + 1 - 5 * numPairs κ) / 2 = idx := by omega
    simp [hm, hd]
  have hBankR : BankRel C (cap κ) (otCap κ) κ (1 - sender) sim' ideal := by
    refine (hInv.bankRel (1 - sender)).of_recv_commit_single hr hot hOff (hyEq ▸ hyNone)
      (by simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.commitSlot,
        ComOTSimState.setBank, hyEq]) rfl rfl
      (fun ot' hne => setRecv_ne s1 sender sender otId ot' next (Or.inr hne)) fun off _ exp hexp =>
        by
      simp only [sim', ComOTSimState.setRecv, Function.update_self] at hexp; rw [hph]
      unfold scratchOcc at hexp ⊢
      by_cases h4 : off < 4 * numPairs κ
      · simp only [h4, ↓reduceIte] at hexp ⊢; exact ⟨fun h => by omega, fun _ => hexp⟩
      · by_cases h5 : off < 5 * numPairs κ
        · simp only [h4, h5, ↓reduceIte] at hexp ⊢; exact ⟨fun h => by omega, fun _ => hexp⟩
        · by_cases h9 : off < 9 * numPairs κ
          · simp only [h4, h5, h9, ↓reduceIte] at hexp ⊢
            refine ⟨fun hEq => ?_, fun hne => ?_⟩
            · subst hEq
              have hm : (5 * numPairs κ + 2 * idx + 1 - 5 * numPairs κ) % 2 ≠ 0 := by omega
              have hd : (5 * numPairs κ + 2 * idx + 1 - 5 * numPairs κ) / 2 = idx := by omega
              dsimp only [next] at hexp; split_ifs at hexp with hlt <;>
                (dsimp only at hexp; simp only [hd, Option.some.injEq] at hexp
                 rw [← hexp, decide_eq_true_iff]; simp only [recvYLim]; omega)
            · have hrel : (off - 5 * numPairs κ) % 2 = 0 ∨ (off - 5 * numPairs κ) % 2 = 1 := by
                omega
              rcases hrel with hm | hm
              · dsimp only [next] at hexp
                by_cases hlt : idx + 1 < numRots κ <;>
                  (simp only [hlt, ↓reduceIte, hm] at hexp ⊢; exact hexp)
              · have hneDiv : (off - 5 * numPairs κ) / 2 ≠ idx := by omega
                dsimp only [next] at hexp; split_ifs at hexp with hlt <;>
                  (dsimp only at hexp ⊢
                   simp only [hm, Nat.one_ne_zero, ↓reduceIte, Option.some.injEq] at hexp ⊢
                   rw [← hexp]; refine Bool.decide_congr ?_; simp only [recvYLim]
                   constructor <;> intro h <;> omega)
          · simp only [h4, h5, h9, ↓reduceIte] at hexp ⊢
            refine ⟨fun h => by unfold numRots at hidx; omega, fun _ => ?_⟩
            by_cases hu : off = 9 * numPairs κ
            · simp only [hu, ↓reduceIte] at hexp ⊢
              dsimp only [next] at hexp; split_ifs at hexp <;> exact hexp
            · simp only [hu, ↓reduceIte] at hexp ⊢
              dsimp only [next] at hexp; split_ifs at hexp <;> exact hexp
  have hCoin0 : (track sender otId).rCoinSent = 0 := by simpa [hph] using hR0.rCoinSentEq
  have hDel0 : (track sender otId).rOpenedDelta = 0 := by simpa [hph] using hR0.rOpenedDeltaEq
  have hD0 : (track sender otId).rOpenedD = false := by simpa [hph] using hR0.rOpenedDEq
  have hT0 := hR0.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  have hSB : sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender := by
    simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank,
      Function.update_of_ne (show sender ≠ 1 - sender by omega)]
  have hOpEq : (sim'.simHCom.hcom.bank (1 - sender)).opened =
      (sim.simHCom.hcom.bank (1 - sender)).opened := by
    simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank]
  rw [← MidTrack.set_self_eq track sender otId]
  refine goodInv_recv_frame hInv hr hot (tr' := track sender otId)
    ⟨rfl, rfl, rfl, rfl, hSB, rfl⟩
    (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' next hne)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun id hid => by
      simp only [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot,
        ComOTSimState.setBank, Function.update_self]
      exact Function.update_of_ne (fun h => by subst h; simp [hyNone] at hid) _ _)
    (fun ot' hne off _ hhi hb => by
      simp only [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot,
        ComOTSimState.setBank, Function.update_self] at hb
      have hneSlot : otBase (cap κ) κ ot' + off ≠ ySlot (cap κ) κ otId rc.block rc.idx rc.side := by
        rw [hyEq]; intro hEq; exact hne (otBase_add_inj hhi hOff hEq).1
      rwa [Function.update_of_ne hneSlot] at hb)
    (fun _ _ _ _ => by rw [hOpEq]) (fun _ _ _ => by rw [hOpEq]) hBankR
    (hInv.fotRel.of_recv_sameBLim hr (by simp [hph])
      (by simp only [ComOTSimState.setRecv, Function.update_self]; dsimp only [next]
          split_ifs <;> simp)
      (by simp only [ComOTSimState.setRecv, Function.update_self, hph]; dsimp only [next]
          split_ifs <;> rfl)
      (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' next hne)
      ⟨rfl, rfl, rfl, hSB⟩ ⟨rfl, rfl, rfl⟩)
    (fun hs => (hInv.senderSlot sender hs otId hot).of_recv_step hr ⟨rfl, rfl, rfl, hSB⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => by rw [hOpEq]; exact h)
      (fun _ _ _ h => by rw [hOpEq]; exact h) (fun _ _ _ _ _ => by rw [hOpEq])) ?_
  refine hR0.of_step (d := d) (d' := d) (next := next) (tr' := track sender otId)
    (by simp [hph, SimRecvPhase.data?]) (by simp [ComOTSimState.setRecv])
    (by dsimp only [next]; split_ifs <;> rfl)
    ⟨rfl, rfl, hSB, fun _ _ _ => rfl⟩ ⟨rfl, rfl⟩
    (by dsimp only [next]; split_ifs with hlt
        · exact hlt
        · exact numPairs_pos κ)
    (by dsimp only [next]; split_ifs <;> exact hCoin0)
    (fun hNC => by
      have hA0 : (track sender otId).rAudited = 0 := by simpa [hph] using hR0.rAuditedEq hNC
      dsimp only [next]; split_ifs <;> exact hA0)
    (by dsimp only [next]; split_ifs <;> exact hDel0)
    (by dsimp only [next]; split_ifs <;> exact hD0)
    hR0.rAlignZero hR0.sentCoinRDom
    ⟨hT0.1, hT0.2.1,
      fun _ h => by dsimp only [next] at h; split_ifs at h <;>
        simp [recvAudSideCond, SimRecvPhase.stage] at h,
      hT0.2.2.2.1,
      fun _ _ h => by dsimp only [next] at h; split_ifs at h <;>
        simp [recvAlignCond, SimRecvPhase.stage] at h,
      fun h => by dsimp only [next] at h; split_ifs at h⟩
    hR0.noEscapeSend
    (fun j hj k hk side h => by
      have hlt' : rotIdx κ j k side < idx + 1 := by
        have hltR := rotIdx_lt hj hk side
        dsimp only [next] at h; split_ifs at h with hlt <;>
          simp only [recvAfterRotCond, SimRecvPhase.stage, hCoin0] at h <;> omega
      by_cases hEq : rotIdx κ j k side = idx
      · have hdecEq := congrArg (decodeRot κ) hEq
        rw [decodeRot_rotIdx hk] at hdecEq
        have hjE : j = rc.block := congrArg RotCoord.block hdecEq
        have hkE : k = rc.idx := congrArg RotCoord.idx hdecEq
        have hsE : side = rc.side := congrArg RotCoord.side hdecEq
        subst hjE hkE hsE
        exact ⟨(hInv.bankRel sender).comDelBits _ hDelA0, (hInv.bankRel sender).comDelBits _ hDelA1,
          hSM⟩
      · exact hR0.afterRotRecv j hj k hk side (Or.inl (by simp [hph]; omega)))
    ⟨fun j hj k hk side hy => by
      simp only [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot,
        ComOTSimState.setBank, Function.update_self] at hy
      by_cases hEq : ySlot (cap κ) κ otId j k side = ySlot (cap κ) κ otId rc.block rc.idx rc.side
      · have hrEq : rotIdx κ j k side = rotIdx κ rc.block rc.idx rc.side := by
          unfold ySlot at hEq; omega
        have hdecEq := congrArg (decodeRot κ) hrEq
        rw [decodeRot_rotIdx hk, hRotEq] at hdecEq
        have hjE : j = rc.block := congrArg RotCoord.block hdecEq
        have hkE : k = rc.idx := congrArg RotCoord.idx hdecEq
        have hsE : side = rc.side := congrArg RotCoord.side hdecEq
        subst hjE hkE hsE; exact hSM
      · rw [Function.update_of_ne hEq] at hy
        exact hR0.recvScratchHasSender.1 j hj k hk side hy,
     fun ⟨off, hlo, hhi, hb⟩ => by
      simp only [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot,
        ComOTSimState.setBank, Function.update_self] at hb
      have hne : otBase (cap κ) κ otId + off ≠ ySlot (cap κ) κ otId rc.block rc.idx rc.side := by
        rw [hyEq]; unfold numRots at hidx; omega
      rw [Function.update_of_ne hne] at hb
      exact hR0.recvScratchHasSender.2 ⟨off, hlo, hhi, hb⟩⟩
    (fun _ _ _ _ _ h => by
      dsimp only [next] at h
      split_ifs at h <;> simp [recvAfterWaitCSCond, SimRecvPhase.stage, hCoin0] at h)
    hR0.corruptSendCoinTrack hR0.sFailedAnyWitness
    (fun _ _ _ h => by dsimp only [next] at h; split_ifs at h <;>
      simp [recvAudPassCond, SimRecvPhase.stage] at h)
    (fun _ h => by dsimp only [next] at h; split_ifs at h <;> simp [SimRecvPhase.stage] at h)
    (fun hC _ => hR0.corruptSenderNoEarlySub hC (by simp [hph, SimRecvPhase.stage]))
    (fun _ _ h => by dsimp only [next] at h; split_ifs at h <;>
      simp [recvAudSideCond, SimRecvPhase.stage] at h)
    (fun p hp => by rw [hOpEq]; exact hR0.rDeltaOpened p hp)
    (fun j' hj' k' hk' side' v hv =>
      by rw [hOpEq] at hv; exact hR0.rDeltaOpenDom j' hj' k' hk' side' v hv)
    (fun h => by rw [hD0] at h; cases h)
    (fun sc hsc v hv => by rw [hOpEq] at hv; exact hR0.rDOpenDom sc hsc v hv)
    (fun sOut sC e0 e1 hlt => by
      rw [hOpEq]; exact hR0.noEarlyFinalOpen sOut sC e0 e1 hlt (Or.inl fun _ _ _ => by simp [hph]))

private theorem goodInv_recvStep_waitCoinS {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ}
    (hph : sim.simRecv sender otId = .waitCoinS d idx)
    (hDelCS : (sim.simHCom.hcom.bank sender).comDelivered
      (cSSlot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2) = true) :
    let next := if idx + 1 < numPairs κ then .waitCoinS d (idx + 1) else .coinSend d 0
    GoodInv C cap otCap κ (sim.setRecv sender otId next) ideal track := by
  intro next
  let sim' := sim.setRecv sender otId next
  have hR0 := hInv.recvSlot sender hr otId hot
  have hidx : idx < numPairs κ := by simpa [hph] using hR0.idxBounds
  have hCoin0 : (track sender otId).rCoinSent = 0 := by simpa [hph] using hR0.rCoinSentEq
  have hDel0 : (track sender otId).rOpenedDelta = 0 := by simpa [hph] using hR0.rOpenedDeltaEq
  have hD0 : (track sender otId).rOpenedD = false := by simpa [hph] using hR0.rOpenedDEq
  have hT0 := hR0.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  rw [← MidTrack.set_self_eq track sender otId]
  refine goodInv_recv_frame hInv hr hot (tr' := track sender otId)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun s' ot' hne => setRecv_ne sim sender s' otId ot' next hne)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
    ((hInv.bankRel (1 - sender)).of_recv_openStep hr (by simp [hph])
      (by simp only [ComOTSimState.setRecv, Function.update_self]; dsimp only [next]
          split_ifs <;> simp)
      (by simp only [ComOTSimState.setRecv, Function.update_self, hph]; dsimp only [next]
          split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩)
      (fun s' ot' hne => setRecv_ne sim sender s' otId ot' next hne) ⟨rfl, rfl⟩
      ⟨(sim.simHCom.hcom.bank (1 - sender)).opened, rfl, fun _ _ => rfl, fun _ h => h⟩)
    (hInv.fotRel.of_recv_sameBLim hr (by simp [hph])
      (by simp only [ComOTSimState.setRecv, Function.update_self]; dsimp only [next]
          split_ifs <;> simp)
      (by simp only [ComOTSimState.setRecv, Function.update_self, hph]; dsimp only [next]
          split_ifs <;> rfl)
      (fun s' ot' hne => setRecv_ne sim sender s' otId ot' next hne)
      ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)
    (fun hs => (hInv.senderSlot sender hs otId hot).of_recv_step hr ⟨rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ _ _ => rfl)) ?_
  refine hR0.of_step (d := d) (d' := d) (next := next) (tr' := track sender otId)
    (by simp [hph, SimRecvPhase.data?]) (by simp [ComOTSimState.setRecv])
    (by dsimp only [next]; split_ifs <;> rfl) ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩ ⟨rfl, rfl⟩
    (by dsimp only [next]; split_ifs with hlt
        · exact hlt
        · exact numPairs_pos κ)
    (by dsimp only [next]; split_ifs <;> exact hCoin0)
    (fun hNC => by
      have hA0 : (track sender otId).rAudited = 0 := by simpa [hph] using hR0.rAuditedEq hNC
      dsimp only [next]; split_ifs <;> exact hA0)
    (by dsimp only [next]; split_ifs <;> exact hDel0)
    (by dsimp only [next]; split_ifs <;> exact hD0)
    hR0.rAlignZero hR0.sentCoinRDom
    ⟨hT0.1, hT0.2.1,
      fun _ h => by dsimp only [next] at h; split_ifs at h <;>
        simp [recvAudSideCond, SimRecvPhase.stage] at h,
      hT0.2.2.2.1,
      fun _ _ h => by dsimp only [next] at h; split_ifs at h <;>
        simp [recvAlignCond, SimRecvPhase.stage] at h,
      fun h => by dsimp only [next] at h; split_ifs at h⟩
    hR0.noEscapeSend
    (fun j hj k hk side _ => hR0.afterRotRecv j hj k hk side (Or.inl (by simp [hph,
      SimRecvPhase.stage])))
    hR0.recvScratchHasSender
    (fun hC j hj k hk h => by
      have hlt' : pairIdx κ j k < idx + 1 := by
        have hp := pairIdx_lt hj hk
        dsimp only [next] at h; split_ifs at h with hlt <;>
          simp only [recvAfterWaitCSCond, SimRecvPhase.stage, hCoin0] at h <;> omega
      by_cases hEq : pairIdx κ j k = idx
      · have hdecEq := congrArg (decodePair κ) hEq
        rw [decodePair_pairIdx hk] at hdecEq
        have hjE : j = (decodePair κ idx).1 := congrArg Prod.fst hdecEq
        have hkE : k = (decodePair κ idx).2 := congrArg Prod.snd hdecEq
        subst hjE hkE; exact (hInv.bankRel sender).comDelBits _ hDelCS
      · exact hR0.afterWaitCoinS hC j hj k hk (Or.inl (by simp [hph]; omega)))
    hR0.corruptSendCoinTrack hR0.sFailedAnyWitness
    (fun _ _ _ h => by dsimp only [next] at h; split_ifs at h <;>
      simp [recvAudPassCond, SimRecvPhase.stage] at h)
    (fun _ h => by dsimp only [next] at h; split_ifs at h <;> simp [SimRecvPhase.stage] at h)
    (fun hC _ => hR0.corruptSenderNoEarlySub hC (by simp [hph, SimRecvPhase.stage]))
    (fun _ _ h => by dsimp only [next] at h; split_ifs at h <;>
      simp [recvAudSideCond, SimRecvPhase.stage] at h)
    hR0.rDeltaOpened hR0.rDeltaOpenDom (fun h => by rw [hD0] at h; cases h) hR0.rDOpenDom
    (fun sOut sC e0 e1 hlt => hR0.noEarlyFinalOpen sOut sC e0 e1 hlt (Or.inl fun _ _ _ =>
      by simp [hph]))

private theorem goodInv_recvStep_coinSend {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ} (cR bAud : Bool)
    (hph : sim.simRecv sender otId = .coinSend d idx) :
    let d' : SimRecvData :=
      { d with cRBits := Function.update d.cRBits idx cR,
               audBBits := Function.update d.audBBits idx bAud }
    let next := if idx + 1 < numPairs κ then .coinSend d' (idx + 1) else .auditStep d' 0
    let sim' := (sim.setCoinR sender otId idx cR).setRecv sender otId next
    let tr' := updateTrackRecvStep C (cap κ) κ sender otId sim sim' (track sender otId)
    (sender ∈ C → escapeSend κ tr' = false) →
    GoodInv C cap otCap κ sim' ideal (track.set sender otId tr') := by
  intro d' next sim' tr' hNoEsc
  have hR0 := hInv.recvSlot sender hr otId hot
  have hidx : idx < numPairs κ := by simpa [hph] using hR0.idxBounds
  have hCoin0 : (track sender otId).rCoinSent = idx := by simpa [hph] using hR0.rCoinSentEq
  have hDel0 : (track sender otId).rOpenedDelta = 0 := by simpa [hph] using hR0.rOpenedDeltaEq
  have hD0 : (track sender otId).rOpenedD = false := by simpa [hph] using hR0.rOpenedDEq
  have hT0 := hR0.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  have hTrDef : tr' =
      if sender ∈ C then
        let j := (decodePair κ idx).1
        let k := (decodePair κ idx).2
        let cSCom := ((sim.simHCom.hcom.bank sender).bits (cSSlot (cap κ) κ otId j k)).getD false
        let cBit := cSCom ^^ cR
        { track sender otId with
          rCoinSent := idx + 1
          rAudSide := Function.update (track sender otId).rAudSide idx cBit
          rAudB := Function.update (track sender otId).rAudB idx bAud
          sFailedAny := (track sender otId).sFailedAny ||
            sideDisagree sim (cap κ) κ sender otId j k cBit bAud
          sBadBlock :=
            if !sideConsistent sim (cap κ) κ sender otId j k (!cBit) then
              Function.update (track sender otId).sBadBlock j true
            else (track sender otId).sBadBlock }
      else { track sender otId with rCoinSent := idx + 1 } := by
    dsimp only [tr', updateTrackRecvStep]; rw [hph]
    have hCR : sim'.simSentCoinR sender otId idx = some cR := by
      simp [sim', ComOTSimState.setRecv, ComOTSimState.setCoinR]
    have hRecv' : sim'.simRecv sender otId = next := by
      simp [sim', ComOTSimState.setRecv]
    dsimp only; rw [hCR, hRecv']
    dsimp only [next]
    by_cases hlt : idx + 1 < numPairs κ <;> simp only [hlt, ↓reduceIte] <;>
      by_cases hsC : sender ∈ C <;> simp [hsC, d']
  have hTrCoin : tr'.rCoinSent = idx + 1 := by rw [hTrDef]; split_ifs <;> rfl
  have hTrKeep : sameSenderTrack tr' (track sender otId) := by
    rw [hTrDef]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hTrR : tr'.rAudited = (track sender otId).rAudited ∧ tr'.rOpenedDelta = 0 ∧
      tr'.rOpenedD = false ∧ tr'.rDelta = (track sender otId).rDelta ∧
      tr'.rAlign0 = (track sender otId).rAlign0 ∧ tr'.rAlign1 = (track sender otId).rAlign1 ∧
      tr'.rDBit = (track sender otId).rDBit := by
    rw [hTrDef]; split_ifs <;> exact ⟨rfl, hDel0, hD0, rfl, rfl, rfl, rfl⟩
  have hCRNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId →
      sim'.simSentCoinR s1 ot1 = sim.simSentCoinR s1 ot1 := fun s1 ot1 hne => by
    unfold sim' ComOTSimState.setRecv ComOTSimState.setCoinR; dsimp only
    rcases hne with h | h
    · simp [Function.update_of_ne h]
    · by_cases hs : s1 = sender
      · subst hs; simp [Function.update_of_ne h]
      · simp [Function.update_of_ne hs]
  refine goodInv_recv_frame hInv hr hot (tr' := tr')
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun s' ot' hne => setRecv_ne (sim.setCoinR sender otId idx cR) sender s' otId ot' next hne)
    hCRNe (fun _ _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
    ((hInv.bankRel (1 - sender)).of_recv_openStep hr (by simp [hph])
      (by simp only [sim', ComOTSimState.setRecv, Function.update_self]; dsimp only [next]
          split_ifs <;> simp)
      (by simp only [sim', ComOTSimState.setRecv, Function.update_self, hph]; dsimp only [next]
          split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩)
      (fun s' ot' hne => setRecv_ne _ sender s' otId ot' next hne) ⟨rfl, rfl⟩
      ⟨(sim.simHCom.hcom.bank (1 - sender)).opened, rfl, fun _ _ => rfl, fun _ h => h⟩)
    (hInv.fotRel.of_recv_sameBLim hr (by simp [hph])
      (by simp only [sim', ComOTSimState.setRecv, Function.update_self]; dsimp only [next]
          split_ifs <;> simp)
      (by simp only [sim', ComOTSimState.setRecv, Function.update_self, hph]; dsimp only [next]
          split_ifs <;> rfl)
      (fun s' ot' hne => setRecv_ne _ sender s' otId ot' next hne)
      ⟨rfl, rfl, rfl, rfl⟩ ⟨hTrKeep.1, hTrKeep.2.2.2.1, hTrKeep.2.2.2.2.1⟩)
    (fun hs => (hInv.senderSlot sender hs otId hot).of_recv_step hr ⟨rfl, rfl, rfl, rfl⟩ hTrKeep
      (fun p _ v hv => by
        have hlt : p < idx := by
          have hd := hR0.sentCoinRDom p; rw [hv, hCoin0] at hd; simpa using hd.symm
        simp [sim', ComOTSimState.setRecv, ComOTSimState.setCoinR,
          Function.update_of_ne (show p ≠ idx by omega), hv])
      (fun _ _ _ _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ _ _ => rfl)) ?_
  refine hR0.of_step (d := d) (d' := d') (next := next) (tr' := tr')
    (by simp [hph, SimRecvPhase.data?]) (by simp [sim', ComOTSimState.setRecv])
    (by dsimp only [next]; split_ifs <;> rfl) ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩ ⟨rfl, rfl⟩
    (by dsimp only [next]; split_ifs with hlt
        · exact hlt
        · exact numPairs_pos κ)
    (by dsimp only [next]; split_ifs with hlt <;> (dsimp only [recvCoinSentCond]; omega))
    (fun hNC => by
      have hA0 : (track sender otId).rAudited = 0 := by simpa [hph] using hR0.rAuditedEq hNC
      dsimp only [next]; split_ifs <;> (dsimp only [recvAuditedCond]; rw [hTrR.1, hA0]))
    (by dsimp only [next]; split_ifs <;> exact hTrR.2.1)
    (by dsimp only [next]; split_ifs <;> exact hTrR.2.2.1)
    ⟨by rw [hTrR.2.2.2.2.1]; exact hR0.rAlignZero.1,
     by rw [hTrR.2.2.2.2.2.1]; exact hR0.rAlignZero.2⟩
    (fun p => by
      rw [hTrCoin]
      by_cases hpe : p = idx
      · subst p; simp [sim', ComOTSimState.setRecv, ComOTSimState.setCoinR]
      · simp only [sim', ComOTSimState.setRecv, ComOTSimState.setCoinR, Function.update_self,
          Function.update_of_ne hpe]
        rw [hR0.sentCoinRDom p, hCoin0]
        apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_iff, decide_eq_true_iff]; omega)
    ⟨fun p hp => by
      rw [hTrCoin] at hp
      by_cases hpe : p = idx
      · subst p; simp [sim', ComOTSimState.setRecv, ComOTSimState.setCoinR, d']
      · simp only [sim', ComOTSimState.setRecv, ComOTSimState.setCoinR, Function.update_self,
          Function.update_of_ne hpe, d']
        exact hT0.1 p (by rw [hCoin0]; omega),
     fun hC p hp => by
      rw [hTrCoin] at hp; rw [hTrDef]; simp only [hC, ↓reduceIte]
      by_cases hpe : p = idx
      · subst p; simp [d']
      · simp only [d', Function.update_of_ne hpe]; exact hT0.2.1 hC p (by rw [hCoin0]; omega),
     fun _ h => by dsimp only [next] at h; split_ifs at h <;>
       simp [recvAudSideCond, SimRecvPhase.stage] at h,
     fun _ h => by rw [hTrR.2.1] at h; omega,
     fun _ _ h => by dsimp only [next] at h; split_ifs at h <;>
       simp [recvAlignCond, SimRecvPhase.stage] at h,
     fun h => by dsimp only [next] at h; split_ifs at h⟩
    hNoEsc
    (fun j hj k hk side _ => hR0.afterRotRecv j hj k hk side (Or.inl (by simp [hph,
      SimRecvPhase.stage])))
    hR0.recvScratchHasSender
    (fun hC j hj k hk _ => hR0.afterWaitCoinS hC j hj k hk (Or.inl (by simp [hph,
      SimRecvPhase.stage])))
    (fun hC p hp => by
      rw [hTrCoin] at hp; dsimp only; rw [hTrDef]; simp only [hC, ↓reduceIte]
      by_cases hpe : p = idx
      · subst p
        refine ⟨fun hNF => by
            simp only [Function.update_self, Bool.or_eq_false_iff] at hNF ⊢; exact hNF.2,
          fun hNB => by
            simp only [Function.update_self]
            by_contra hBad
            have hnb : (!sideConsistent sim (cap κ) κ sender otId (idx / privRep κ) (idx % privRep
                κ)
                !(((sim.simHCom.hcom.bank sender).bits (cSSlot (cap κ) κ otId (idx / privRep κ)
                  (idx % privRep κ))).getD false ^^ cR)) = true := by
              simpa using Bool.eq_false_iff.mpr hBad
            rw [ite_eq_left hnb, Function.update_self] at hNB; cases hNB⟩
      · have hOld := hR0.corruptSendCoinTrack hC p (by rw [hCoin0]; omega)
        simp only [Function.update_of_ne hpe]
        refine ⟨fun hNF => hOld.1 (Bool.or_eq_false_iff.mp hNF).1, fun hNB => hOld.2 ?_⟩
        split_ifs at hNB with hBad
        · by_cases hjE : p / privRep κ = idx / privRep κ
          · rw [hjE, Function.update_self] at hNB; cases hNB
          · rwa [Function.update_of_ne hjE] at hNB
        · exact hNB)
    (fun hC hF => by
      rw [hTrDef] at hF; simp only [hC, ↓reduceIte, Bool.or_eq_true] at hF
      rcases hF with hOld | hNew
      · obtain ⟨p, hp, hw⟩ := hR0.sFailedAnyWitness hC hOld
        rw [hCoin0] at hp
        refine ⟨p, by rw [hTrCoin]; omega, ?_⟩
        dsimp only; rw [hTrDef]
        simp only [hC, ↓reduceIte]; update_simp using hw
      · refine ⟨idx, by rw [hTrCoin]; omega, ?_⟩
        dsimp only; rw [hTrDef]; simp only [hC, ↓reduceIte]; update_simp using hNew)
    (fun _ _ _ h => by dsimp only [next] at h; split_ifs at h <;>
      simp [recvAudPassCond, SimRecvPhase.stage] at h)
    (fun _ h => by dsimp only [next] at h; split_ifs at h <;> simp [SimRecvPhase.stage] at h)
    (fun hC _ => hR0.corruptSenderNoEarlySub hC (by simp [hph, SimRecvPhase.stage]))
    (fun _ _ h => by dsimp only [next] at h; split_ifs at h <;>
      simp [recvAudSideCond, SimRecvPhase.stage] at h)
    (fun _ h => by rw [hTrR.2.1] at h; omega)
    (fun j hj k hk side v hv => by
      have h1 := (hR0.rDeltaOpenDom j hj k hk side v hv).1; omega)
    (fun h => by rw [hTrR.2.2.1] at h; cases h)
    (fun sc hsc v hv => by have h1 := (hR0.rDOpenDom sc hsc v hv).1; rw [hD0] at h1; cases h1)
    (fun sOut sC e0 e1 hlt => hR0.noEarlyFinalOpen sOut sC e0 e1 hlt (Or.inl fun _ _ _ =>
      by simp [hph]))

/-! ### Receiver phases `auditStep`, `stage1Init`, `stage1Delta`, `stage2Z`, `stage2Circ`,
  `stage6OpenD` -/

private theorem goodInv_recvStep_auditStep {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ} {cSVal a0Val a1Val bAud yAud :
      Bool}
    (hph : sim.simRecv sender otId = .auditStep d idx)
    (hCSOp : (sim.simHCom.hcom.bank sender).opened
      [cSSlot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2] = some cSVal)
    (hA0Op : (sim.simHCom.hcom.bank sender).opened
      [a0Slot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2
        (cSVal ^^ d.cRBits idx)] = some a0Val)
    (hA1Op : (sim.simHCom.hcom.bank sender).opened
      [a1Slot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2
        (cSVal ^^ d.cRBits idx)] = some a1Val)
    (hAudInfo : sender ∈ C → bAud = d.audBBits idx ∧
      yAud = match ((sim.simFOT sender ⟨otId, (decodePair κ idx).1, (decodePair κ idx).2,
        cSVal ^^ d.cRBits idx⟩).getD {}).senderMsgs with
        | some msgs => msgs.select bAud
        | none => false)
    (hMatch : yAud = if bAud then a1Val else a0Val) :
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let cBit := cSVal ^^ d.cRBits idx
    let s1 := (sim.openSlot (1 - sender) [bSlot (cap κ) κ otId j k cBit] bAud).openSlot
      (1 - sender) [ySlot (cap κ) κ otId j k cBit] yAud
    let d' : SimRecvData := { d with cSBits := Function.update d.cSBits idx cSVal }
    let next := if idx + 1 < numPairs κ then .auditStep d' (idx + 1) else .stage1Init d'
    let sim' := s1.setRecv sender otId next
    let tr' := updateTrackRecvStep C (cap κ) κ sender otId sim sim' (track sender otId)
    GoodInv C cap otCap κ sim' ideal (track.set sender otId tr') := by
  intro j k cBit s1 d' next sim' tr'
  have hR0 := hInv.recvSlot sender hr otId hot
  have hidx : idx < numPairs κ := by simpa [hph] using hR0.idxBounds
  have hdec := decodePair_lt hidx
  have hCoin : (track sender otId).rCoinSent = numPairs κ := by simpa [hph] using hR0.rCoinSentEq
  have hDel0 : (track sender otId).rOpenedDelta = 0 := by simpa [hph] using hR0.rOpenedDeltaEq
  have hD0 : (track sender otId).rOpenedD = false := by simpa [hph] using hR0.rOpenedDEq
  have hT0 := hR0.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  have hbyNe : [ySlot (cap κ) κ otId j k cBit] ≠ [bSlot (cap κ) κ otId j k cBit] := fun h => by
    have h1 := (List.cons.inj h).1; unfold ySlot bSlot at h1; omega
  let op' := Function.update (Function.update (sim.simHCom.hcom.bank (1 - sender)).opened
    [bSlot (cap κ) κ otId j k cBit] (some bAud)) [ySlot (cap κ) κ otId j k cBit] (some yAud)
  have hBankSelf : sim'.simHCom.hcom.bank (1 - sender) =
      { sim.simHCom.hcom.bank (1 - sender) with opened := op' } := by
    simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank, op']
  have hSB : sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender := by
    simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank,
      Function.update_of_ne (show sender ≠ 1 - sender by omega)]
  have hOpLen2 : ∀ l : List ℕ,
      l.length ≠ 1 → op' l = (sim.simHCom.hcom.bank (1 - sender)).opened l :=
    fun l hlen => by
      have hne : ∀ x, l ≠ [x] := fun x h => hlen (by rw [h]; rfl)
      simp only [op', Function.update_of_ne (hne _)]
  have hRng : ∀ l, (l = [bSlot (cap κ) κ otId j k cBit] ∨ l = [ySlot (cap κ) κ otId j k cBit]) →
      ∀ x ∈ l, x < cap κ ∨
        (otBase (cap κ) κ otId + 5 * numPairs κ ≤ x ∧
          x < otBase (cap κ) κ otId + comOTStride κ) := by
    intro l hl x hx
    have hrt : rotIdx κ j k cBit < 2 * numPairs κ := by
      simpa [numRots] using rotIdx_lt hdec.1 hdec.2 cBit
    rcases hl with rfl | rfl <;> simp only [List.mem_singleton] at hx <;> subst hx
    · exact Or.inr ⟨by unfold bSlot; omega, by unfold bSlot comOTStride; omega⟩
    · exact Or.inr ⟨by unfold ySlot; omega, by unfold ySlot comOTStride; omega⟩
  have hTrDef : tr' =
      if sender ∈ C then track sender otId
      else { track sender otId with
        rAudited := idx + 1
        rAudSide := Function.update (track sender otId).rAudSide idx cBit
        rAudB := Function.update (track sender otId).rAudB idx bAud } := by
    have hOpB : op' [bSlot (cap κ) κ otId (idx / privRep κ) (idx % privRep κ) cBit] =
        some bAud := by
      change op' [bSlot (cap κ) κ otId j k cBit] = some bAud
      simp only [op', Function.update_of_ne hbyNe.symm, Function.update_self]
    dsimp only [tr', updateTrackRecvStep]; rw [hph, hBankSelf]
    by_cases hs : sender ∈ C
    · simp [hs]
    · simp only [hs, not_false_eq_true, ↓reduceIte, sim', ComOTSimState.setRecv,
        Function.update_self]
      dsimp only [next]; split_ifs <;>
        simp [hCSOp, hOpB, cBit]
  have hTrKeep : sameSenderTrack tr' (track sender otId) := by
    rw [hTrDef]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hTrR : tr'.rCoinSent = numPairs κ ∧ tr'.rOpenedDelta = 0 ∧ tr'.rOpenedD = false ∧
      tr'.rDelta = (track sender otId).rDelta ∧ tr'.rAlign0 = (track sender otId).rAlign0 ∧
      tr'.rAlign1 = (track sender otId).rAlign1 ∧ tr'.rDBit = (track sender otId).rDBit := by
    rw [hTrDef]; split_ifs <;> exact ⟨hCoin, hDel0, hD0, rfl, rfl, rfl, rfl⟩
  have hCorPassIdx : sender ∈ C →
      (track sender otId).rAudSide idx = cBit ∧
      sideDisagree sim (cap κ) κ sender otId j k ((track sender otId).rAudSide idx)
        ((track sender otId).rAudB idx) = false := fun hC => by
    obtain ⟨hca, hcx⟩ := (hInv.bankRel sender).corruptOpenedXor hC _ _ hCSOp
    obtain ⟨ha0a, ha0x⟩ := (hInv.bankRel sender).corruptOpenedXor hC _ _ hA0Op
    obtain ⟨ha1a, ha1x⟩ := (hInv.bankRel sender).corruptOpenedXor hC _ _ hA1Op
    simp only [xorBits, List.foldl_cons, List.foldl_nil, Bool.false_xor] at hcx ha0x
    simp only [xorBits, List.foldl_cons, List.foldl_nil, Bool.false_xor] at ha1x
    obtain ⟨hAS, hAB⟩ := hT0.2.1 hC idx (hCoin ▸ hidx)
    have hcBitEq : (track sender otId).rAudSide idx = cBit := by
      dsimp only [cBit, j, k]; rw [hAS, ← hcx]
    obtain ⟨hbEq, hyEq⟩ := hAudInfo hC
    refine ⟨hcBitEq, ?_⟩
    unfold sideDisagree; dsimp only [j, k, decodePair] at hyEq ⊢
    rw [hcBitEq, hAB, ← hbEq]; dsimp only [cBit]
    cases hsm : ((sim.simFOT sender ⟨otId, idx / privRep κ, idx % privRep κ,
        cSVal ^^ d.cRBits idx⟩).getD {}).senderMsgs <;>
      (simp only [hsm] at hyEq; rw [bne_eq_false_iff_eq];
       cases bAud <;> simp only [↓reduceIte, Bool.false_eq_true, aSlot] at hMatch ⊢ <;>
         [exact hyEq.symm.trans (hMatch.trans ha0x); exact hyEq.symm.trans (hMatch.trans ha1x)])
  refine goodInv_recv_frame hInv hr hot (tr' := tr')
    ⟨rfl, rfl, rfl, rfl, hSB, rfl⟩
    (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' next hne)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ => by rw [hBankSelf]) (fun _ _ _ _ _ h => by rw [hBankSelf] at h; exact h)
    (fun ot' hne ids hRec => by
      rw [hBankSelf]; dsimp only [op']
      rw [Function.update_of_ne (isRecvList_ne_of_range (hRng _ (Or.inr rfl)) hRec hne.symm),
        Function.update_of_ne (isRecvList_ne_of_range (hRng _ (Or.inl rfl)) hRec hne.symm)])
    (fun ot' ids hSnd => by
      rw [hBankSelf]; dsimp only [op']
      rw [Function.update_of_ne (isSenderList_ne_of_recvRange (hRng _ (Or.inr rfl)) hSnd),
        Function.update_of_ne (isSenderList_ne_of_recvRange (hRng _ (Or.inl rfl)) hSnd)])
    ((hInv.bankRel (1 - sender)).of_recv_openStep hr (by simp [hph])
      (by simp only [sim', ComOTSimState.setRecv, Function.update_self]; dsimp only [next]
          split_ifs <;> simp)
      (by simp only [sim', ComOTSimState.setRecv, Function.update_self, hph]; dsimp only [next]
          split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩)
      (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' next hne) ⟨rfl, rfl⟩
      ⟨op', hBankSelf,
        fun l hl => by
          dsimp only [op']
          rw [Function.update_of_ne (allUser_ne_of_exists_ge hl ⟨_, List.mem_singleton_self _,
            by unfold ySlot otBase; omega⟩),
            Function.update_of_ne (allUser_ne_of_exists_ge hl ⟨_, List.mem_singleton_self _,
              by unfold bSlot otBase; omega⟩)],
        fun l hl => by
          dsimp only [op']
          by_cases h1 : l = [ySlot (cap κ) κ otId j k cBit]
          · simp [h1]
          · rw [Function.update_of_ne h1]
            by_cases h0 : l = [bSlot (cap κ) κ otId j k cBit]
            · simp [h0]
            · rw [Function.update_of_ne h0]; exact hl⟩)
    (hInv.fotRel.of_recv_sameBLim hr (by simp [hph])
      (by simp only [sim', ComOTSimState.setRecv, Function.update_self]; dsimp only [next]
          split_ifs <;> simp)
      (by simp only [sim', ComOTSimState.setRecv, Function.update_self, hph]; dsimp only [next]
          split_ifs <;> rfl)
      (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' next hne)
      ⟨rfl, rfl, rfl, hSB⟩ ⟨hTrKeep.1, hTrKeep.2.2.2.1, hTrKeep.2.2.2.2.1⟩)
    (fun hs => (hInv.senderSlot sender hs otId hot).of_recv_step hr ⟨rfl, rfl, rfl, hSB⟩ hTrKeep
      (fun _ _ _ h => h)
      (fun _ _ _ _ _ _ h => by rw [hBankSelf]; dsimp only; rw [hOpLen2 _ (by simp)]; exact h)
      (fun _ _ _ h => by rw [hBankSelf]; dsimp only; rw [hOpLen2 _ (by simp [dOpenList])]; exact h)
      (fun _ _ e0 e1 _ => by
        rw [hBankSelf]; dsimp only
        exact hOpLen2 _ (by unfold finalCheckList; split_ifs <;> simp))) ?_
  refine hR0.of_step (d := d) (d' := d') (next := next) (tr' := tr')
    (by simp [hph, SimRecvPhase.data?]) (by simp [sim', ComOTSimState.setRecv])
    (by dsimp only [next]; split_ifs <;> rfl) ⟨rfl, rfl, hSB, fun _ _ _ => rfl⟩ ⟨rfl, rfl⟩
    (by dsimp only [next]; split_ifs with hlt <;> [exact hlt; trivial])
    (by dsimp only [next]; split_ifs <;> exact hTrR.1)
    (fun hNC => by
      have hA : tr'.rAudited = idx + 1 := by rw [hTrDef]; simp [hNC]
      dsimp only [next]; split_ifs with hlt <;> (dsimp only [recvAuditedCond]; omega))
    (by dsimp only [next]; split_ifs <;> exact hTrR.2.1)
    (by dsimp only [next]; split_ifs <;> exact hTrR.2.2.1)
    ⟨by rw [hTrR.2.2.2.2.1]; exact hR0.rAlignZero.1,
     by rw [hTrR.2.2.2.2.2.1]; exact hR0.rAlignZero.2⟩
    (fun p => by rw [hTrR.1, ← hCoin]; exact hR0.sentCoinRDom p)
    ⟨fun p hp => by rw [hTrR.1, ← hCoin] at hp; exact hT0.1 p hp,
     fun hC p hp => by
      rw [hTrDef] at hp ⊢; simp only [hC, ↓reduceIte] at hp ⊢; exact hT0.2.1 hC p hp,
     fun p hp => by
      have hlt : p < idx + 1 := by
        dsimp only [next] at hp; split_ifs at hp with h1 <;>
          simp only [recvAudSideCond] at hp <;> omega
      by_cases hpe : p = idx
      · subst p; simp only [d', Function.update_self]
        rw [hTrDef]; by_cases hC : sender ∈ C
        · simp only [hC, ↓reduceIte]; exact (hCorPassIdx hC).1
        · simp [hC, cBit]
      · simp only [d', Function.update_of_ne hpe]
        have hEq : tr'.rAudSide p = (track sender otId).rAudSide p := by
          rw [hTrDef]; split_ifs
          · rfl
          · update_simp
        rw [hEq]; exact hT0.2.2.1 p (by simp [hph]; omega),
     fun _ h => by rw [hTrR.2.1] at h; omega,
     fun _ _ h => by dsimp only [next] at h; split_ifs at h <;>
       simp [recvAlignCond, SimRecvPhase.stage] at h,
     fun h => by dsimp only [next] at h; split_ifs at h⟩
    (fun hC => by rw [hTrDef]; simp only [hC, ↓reduceIte]; exact hR0.noEscapeSend hC)
    (fun j' hj' k' hk' side' _ => hR0.afterRotRecv j' hj' k' hk' side' (Or.inl (by simp [hph,
      SimRecvPhase.stage])))
    (by rw [hBankSelf]; exact hR0.recvScratchHasSender)
    (fun hC j' hj' k' hk' _ => hR0.afterWaitCoinS hC j' hj' k' hk' (Or.inl (by simp [hph,
      SimRecvPhase.stage])))
    (fun hC p hp => by rw [hTrDef] at hp ⊢; simp only [hC,
      ↓reduceIte] at hp ⊢; exact hR0.corruptSendCoinTrack hC p hp)
    (fun hC hF => by rw [hTrDef] at hF ⊢; simp only [hC,
      ↓reduceIte] at hF ⊢; exact hR0.sFailedAnyWitness hC hF)
    (fun hC p hp hSt => by
      rw [hTrDef]; simp only [hC, ↓reduceIte]
      have hlt : p < idx + 1 := by
        dsimp only [next] at hSt
        split_ifs at hSt with h1 <;> simp only [recvAudPassCond] at hSt <;> omega
      by_cases hpe : p = idx
      · subst p; exact (hCorPassIdx hC).2
      · exact hR0.corruptSendAudPassed hC p hp (by simp [hph]; omega))
    (fun hC hSt _ => by
      rw [hTrDef]; simp only [hC, ↓reduceIte]
      have hEnd : ¬(idx + 1 < numPairs κ) := by
        dsimp only [next] at hSt; split_ifs at hSt with h1 <;> simp [SimRecvPhase.stage] at hSt
        exact h1
      by_contra hF
      have hF' := Bool.eq_true_of_not_eq_false hF
      obtain ⟨p, hp, hW⟩ := hR0.sFailedAnyWitness hC hF'
      rw [hCoin] at hp
      by_cases hpe : p = idx
      · subst p; dsimp only [decodePair] at hW; rw [(hCorPassIdx hC).2] at hW; cases hW
      · have hP := hR0.corruptSendAudPassed hC p hp (by simp [hph]; omega)
        dsimp only [decodePair] at hW hP; rw [hP] at hW; cases hW)
    (fun hC _ => hR0.corruptSenderNoEarlySub hC (by simp [hph, SimRecvPhase.stage]))
    (fun hNC p hp => by
      have hlt : p < idx + 1 := by
        dsimp only [next] at hp
        split_ifs at hp with h1 <;> simp only [recvAudSideCond] at hp <;> omega
      rw [hTrKeep.1, hTrKeep.2.2.2.1, hTrKeep.2.2.2.2.1]
      by_cases hpe : p = idx
      · subst p; simp only [d', Function.update_self]
        have hS0 := hInv.senderSlot sender hNC otId hot
        obtain ⟨hltS, hcsEq⟩ := hS0.honestCSOpenDom idx hidx cSVal hCSOp
        refine ⟨hltS, hcsEq, fun dS hdS hSt5 => ?_⟩
        have hcrS := hS0.honestCRSync hr idx hidx (by
          cases h0 : sim.simSender sender otId <;>
            simp only [h0, SimSenderPhase.data?, SimSenderPhase.stage] at hdS hSt5 ⊢ <;>
            first | (cases hdS; done) | omega)
        have hcrR := hT0.1 idx (hCoin ▸ hidx)
        rw [hcrR] at hcrS; exact Option.some.inj hcrS
      · simp only [d', Function.update_of_ne hpe]
        exact hR0.honestPairSync hNC d (by simp [hph, SimRecvPhase.data?]) p (by simp [hph]; omega))
    (fun _ h => by rw [hTrR.2.1] at h; omega)
    (fun j' hj' k' hk' side' v hv => by
      rw [hBankSelf] at hv; dsimp only at hv; rw [hOpLen2 _ (by simp)] at hv
      have h1 := (hR0.rDeltaOpenDom j' hj' k' hk' side' v hv).1; omega)
    (fun h => by rw [hTrR.2.2.1] at h; cases h)
    (fun sc hsc v hv => by
      rw [hBankSelf] at hv; dsimp only at hv; rw [hOpLen2 _ (by simp [dOpenList])] at hv
      have h1 := (hR0.rDOpenDom sc hsc v hv).1; rw [hD0] at h1; cases h1)
    (fun sOut sC e0 e1 hlt => by
      rw [hBankSelf]; dsimp only
      rw [hOpLen2 _ (by unfold finalCheckList; split_ifs <;> simp)]
      exact hR0.noEarlyFinalOpen sOut sC e0 e1 hlt (Or.inl fun _ _ _ => by simp [hph]))

private theorem goodInv_recvStep_stage1Init {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData}
    (hph : sim.simRecv sender otId = .stage1Init d) :
    let s1 := sim.commitSlot (1 - sender) (uSlot (cap κ) κ otId) false
    GoodInv C cap otCap κ (s1.setRecv sender otId (.stage1Delta d 0)) ideal track := by
  intro s1
  let sim' := s1.setRecv sender otId (.stage1Delta d 0)
  have hR0 := hInv.recvSlot sender hr otId hot
  have hCoin : (track sender otId).rCoinSent = numPairs κ := by simpa [hph] using hR0.rCoinSentEq
  have hDel0 : (track sender otId).rOpenedDelta = 0 := by simpa [hph] using hR0.rOpenedDeltaEq
  have hD0 : (track sender otId).rOpenedD = false := by simpa [hph] using hR0.rOpenedDEq
  have hT0 := hR0.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  have hOff : 9 * numPairs κ < comOTStride κ := by unfold comOTStride; omega
  have huEq : uSlot (cap κ) κ otId = otBase (cap κ) κ otId + 9 * numPairs κ := rfl
  have huNone : (sim.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId) = none := by
    rw [huEq]; apply (hInv.bankRel (1 - sender)).scratch_bit_none hr hot hOff
    rw [fin2_sub_self, hph]; unfold scratchOcc
    have h1 : ¬(9 * numPairs κ < 4 * numPairs κ) := by omega
    have h2 : ¬(9 * numPairs κ < 5 * numPairs κ) := by omega
    have h3 : ¬(9 * numPairs κ < 9 * numPairs κ) := by omega
    simp [h1, h2, recvULim]
  have hSB : sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender := by
    simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank,
      Function.update_of_ne (show sender ≠ 1 - sender by omega)]
  have hBankR : BankRel C (cap κ) (otCap κ) κ (1 - sender) sim' ideal := by
    refine (hInv.bankRel (1 - sender)).of_recv_commit_single hr hot hOff (huEq ▸ huNone)
      (by simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.commitSlot,
        ComOTSimState.setBank, huEq]) rfl rfl
      (fun ot' hne => setRecv_ne s1 sender sender otId ot' _ (Or.inr hne)) fun off _ exp hexp => by
      simp only [sim', ComOTSimState.setRecv, Function.update_self] at hexp; rw [hph]
      unfold scratchOcc at hexp ⊢
      by_cases h4 : off < 4 * numPairs κ
      · simp only [h4, ↓reduceIte] at hexp ⊢; exact ⟨fun h => by omega, fun _ => hexp⟩
      · by_cases h5 : off < 5 * numPairs κ
        · simp only [h4, h5, ↓reduceIte] at hexp ⊢; exact ⟨fun h => by omega, fun _ => hexp⟩
        · by_cases h9 : off < 9 * numPairs κ
          · simp only [h4, h5, h9, ↓reduceIte, recvBLim, recvYLim] at hexp ⊢
            exact ⟨fun h => by omega, fun _ => hexp⟩
          · simp only [h4, h5, h9, ↓reduceIte] at hexp ⊢
            by_cases hu : off = 9 * numPairs κ
            · simp only [hu, ↓reduceIte, recvULim] at hexp ⊢
              exact ⟨fun _ => by cases hexp; rfl, fun hne => absurd rfl hne⟩
            · simp only [hu, ↓reduceIte, recvWireLim] at hexp ⊢
              exact ⟨fun h => h.elim, fun _ => hexp⟩
  have hOpEq : (sim'.simHCom.hcom.bank (1 - sender)).opened =
      (sim.simHCom.hcom.bank (1 - sender)).opened := by
    simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank]
  rw [← MidTrack.set_self_eq track sender otId]
  refine goodInv_recv_frame hInv hr hot (tr' := track sender otId)
    ⟨rfl, rfl, rfl, rfl, hSB, rfl⟩
    (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' _ hne)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun id hid => by
      simp only [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot,
        ComOTSimState.setBank, Function.update_self]
      exact Function.update_of_ne (fun h => by subst h; simp [huNone] at hid) _ _)
    (fun ot' hne off _ hhi hb => by
      simp only [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot,
        ComOTSimState.setBank, Function.update_self] at hb
      have hneSlot : otBase (cap κ) κ ot' + off ≠ uSlot (cap κ) κ otId := by
        rw [huEq]; intro hEq; exact hne (otBase_add_inj hhi hOff hEq).1
      rwa [Function.update_of_ne hneSlot] at hb)
    (fun _ _ _ _ => by rw [hOpEq]) (fun _ _ _ => by rw [hOpEq]) hBankR
    (hInv.fotRel.of_recv_sameBLim hr (by simp [hph]) (by simp [ComOTSimState.setRecv])
      (by simp [ComOTSimState.setRecv, hph, recvBLim])
      (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' _ hne)
      ⟨rfl, rfl, rfl, hSB⟩ ⟨rfl, rfl, rfl⟩)
    (fun hs => (hInv.senderSlot sender hs otId hot).of_recv_step hr ⟨rfl, rfl, rfl, hSB⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => by rw [hOpEq]; exact h)
      (fun _ _ _ h => by rw [hOpEq]; exact h) (fun _ _ _ _ _ => by rw [hOpEq])) ?_
  have hPA := hR0.postAudit_carry (d := d) (d' := d) (next := .stage1Delta d 0)
    (tr' := track sender otId) (by simp [hph, SimRecvPhase.data?])
    (by simp [hph, SimRecvPhase.stage])
    (by simp [hph]) ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ hp => hp.2)
  refine hR0.of_step (d := d) (d' := d) (next := .stage1Delta d 0) (tr' := track sender otId)
    (by simp [hph, SimRecvPhase.data?]) (by simp [ComOTSimState.setRecv]) rfl
    ⟨rfl, rfl, hSB, fun _ _ _ => rfl⟩ ⟨rfl, rfl⟩ (numPairs_pos κ) hCoin
    (fun hNC => by simpa [hph,
      recvAuditedCond] using hR0.rAuditedEq hNC) hDel0 hD0 hR0.rAlignZero hR0.sentCoinRDom
    ⟨hT0.1, hT0.2.1, fun p hp => hT0.2.2.1 p (by simp [hph, SimRecvPhase.stage, hp.2]),
      hT0.2.2.2.1, fun _ _ h => by simp [recvAlignCond, SimRecvPhase.stage] at h,
      fun h => by cases h⟩
    hR0.noEscapeSend
    (fun j hj k hk side _ => hR0.afterRotRecv j hj k hk side (Or.inl (by simp [hph,
      SimRecvPhase.stage])))
    ⟨fun j hj k hk side hy => by
      simp only [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot,
        ComOTSimState.setBank, Function.update_self] at hy
      have hrLt : rotIdx κ j k side < 2 * numPairs κ := by
        simpa [numRots] using rotIdx_lt hj hk side
      have hne : ySlot (cap κ) κ otId j k side ≠ uSlot (cap κ) κ otId := by
        unfold ySlot uSlot; omega
      rw [Function.update_of_ne hne] at hy; exact hR0.recvScratchHasSender.1 j hj k hk side hy,
     fun ⟨off, hlo, hhi, hb⟩ => by
      simp only [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot,
        ComOTSimState.setBank, Function.update_self] at hb
      have hne : otBase (cap κ) κ otId + off ≠ uSlot (cap κ) κ otId := by rw [huEq]; omega
      rw [Function.update_of_ne hne] at hb; exact hR0.recvScratchHasSender.2 ⟨off, hlo, hhi, hb⟩⟩
    hPA.1 hPA.2.1 hPA.2.2.1 hPA.2.2.2.1 hPA.2.2.2.2.1 hPA.2.2.2.2.2.1 hPA.2.2.2.2.2.2
    (fun p hp => by rw [hOpEq]; exact hR0.rDeltaOpened p hp)
    (fun j' hj' k' hk' side' v hv =>
      by rw [hOpEq] at hv; exact hR0.rDeltaOpenDom j' hj' k' hk' side' v hv)
    (fun h => by rw [hD0] at h; cases h)
    (fun sc hsc v hv => by rw [hOpEq] at hv; exact hR0.rDOpenDom sc hsc v hv)
    (fun sOut sC e0 e1 hlt => by
      rw [hOpEq]; exact hR0.noEarlyFinalOpen sOut sC e0 e1 hlt (Or.inl fun _ _ _ => by simp [hph]))

private theorem goodInv_recvStep_stage1Delta {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ} (deltaVal : Bool)
    (hph : sim.simRecv sender otId = .stage1Delta d idx) :
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let sSide := !(d.cSBits idx ^^ d.cRBits idx)
    let s1 := sim.openSlot (1 - sender) [bSlot (cap κ) κ otId j k sSide,
        uSlot (cap κ) κ otId] deltaVal
    let d' : SimRecvData := { d with deltaBits := Function.update d.deltaBits idx deltaVal }
    let next := if idx + 1 < numPairs κ then .stage1Delta d' (idx + 1) else .stage2Z d' 0
    let tr' := { track sender otId with
      rOpenedDelta := idx + 1, rDelta := Function.update (track sender otId).rDelta idx deltaVal }
    GoodInv C cap otCap κ (s1.setRecv sender otId next) ideal (track.set sender otId tr') := by
  intro j k sSide s1 d' next tr'
  let sim' := s1.setRecv sender otId next
  have hR0 := hInv.recvSlot sender hr otId hot
  have hidx : idx < numPairs κ := by simpa [hph] using hR0.idxBounds
  have hdec := decodePair_lt hidx
  have hCoin : (track sender otId).rCoinSent = numPairs κ := by simpa [hph] using hR0.rCoinSentEq
  have hDel0 : (track sender otId).rOpenedDelta = idx := by simpa [hph] using hR0.rOpenedDeltaEq
  have hD0 : (track sender otId).rOpenedD = false := by simpa [hph] using hR0.rOpenedDEq
  have hT0 := hR0.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  have hAudIdx : (track sender otId).rAudSide idx = (d.cSBits idx ^^ d.cRBits idx) :=
    hT0.2.2.1 idx (by simp [hph, SimRecvPhase.stage, hidx])
  let l0 := [bSlot (cap κ) κ otId j k sSide, uSlot (cap κ) κ otId]
  let op' := Function.update (sim.simHCom.hcom.bank (1 - sender)).opened l0 (some deltaVal)
  have hBankSelf : sim'.simHCom.hcom.bank (1 - sender) =
      { sim.simHCom.hcom.bank (1 - sender) with opened := op' } := by
    simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank, op', l0]
  have hSB : sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender := by
    simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank,
      Function.update_of_ne (show sender ≠ 1 - sender by omega)]
  have hRng : ∀ x ∈ l0, x < cap κ ∨
      (otBase (cap κ) κ otId + 5 * numPairs κ ≤ x ∧ x < otBase (cap κ) κ otId + comOTStride κ) := by
    intro x hx
    have hrt : rotIdx κ j k sSide < 2 * numPairs κ := by
      simpa [numRots] using rotIdx_lt hdec.1 hdec.2 sSide
    simp only [l0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inr ⟨by unfold bSlot; omega, by unfold bSlot comOTStride; omega⟩
    · exact Or.inr ⟨by unfold uSlot; omega, by unfold uSlot comOTStride; omega⟩
  have hL0None : (sim.simHCom.hcom.bank (1 - sender)).opened l0 = none := by
    cases h : (sim.simHCom.hcom.bank (1 - sender)).opened l0 with
    | none => rfl
    | some v =>
      have h1 := (hR0.rDeltaOpenDom j hdec.1 k hdec.2 sSide v h).1
      rw [pairIdx_decodePair, hDel0] at h1; omega
  refine goodInv_recv_frame hInv hr hot (tr' := tr')
    ⟨rfl, rfl, rfl, rfl, hSB, rfl⟩
    (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' next hne)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ => by rw [hBankSelf]) (fun _ _ _ _ _ h => by rw [hBankSelf] at h; exact h)
    (fun ot' hne ids hRec => by
      rw [hBankSelf]; dsimp only [op']
      exact Function.update_of_ne (isRecvList_ne_of_range hRng hRec hne.symm) _ _)
    (fun ot' ids hSnd => by
      rw [hBankSelf]; dsimp only [op']
      exact Function.update_of_ne (isSenderList_ne_of_recvRange hRng hSnd) _ _)
    ((hInv.bankRel (1 - sender)).of_recv_openStep hr (by simp [hph])
      (by simp only [ComOTSimState.setRecv, Function.update_self]; dsimp only [next]
          split_ifs <;> simp)
      (by simp only [ComOTSimState.setRecv, Function.update_self, hph]; dsimp only [next]
          split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩)
      (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' next hne) ⟨rfl, rfl⟩
      ⟨op', hBankSelf,
        fun l hl => Function.update_of_ne (allUser_ne_of_exists_ge hl
          ⟨_, List.mem_cons_self .., by unfold bSlot otBase; omega⟩) _ _,
        fun l hl => by
          dsimp only [op']; by_cases h1 : l = l0
          · simp [h1]
          · rw [Function.update_of_ne h1]; exact hl⟩)
    (hInv.fotRel.of_recv_sameBLim hr (by simp [hph])
      (by simp only [ComOTSimState.setRecv, Function.update_self]; dsimp only [next]
          split_ifs <;> simp)
      (by simp only [ComOTSimState.setRecv, Function.update_self, hph]; dsimp only [next]
          split_ifs <;> rfl)
      (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' next hne)
      ⟨rfl, rfl, rfl, hSB⟩ ⟨rfl, rfl, rfl⟩)
    (fun hs => (hInv.senderSlot sender hs otId hot).of_recv_step hr ⟨rfl, rfl, rfl, hSB⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ _ h => h)
      (fun j' _ k' _ side' v hv => by
        rw [hBankSelf]; dsimp only [op']
        have hne : [bSlot (cap κ) κ otId j' k' side', uSlot (cap κ) κ otId] ≠ l0 := fun hEq => by
          rw [hEq, hL0None] at hv; cases hv
        rw [Function.update_of_ne hne]; exact hv)
      (fun sc hsc v hv => by
        rw [hBankSelf]; dsimp only [op']
        rw [Function.update_of_ne (dOpenList_ne_delta (cap κ) κ otId sc j k hsc sSide).symm]
        exact hv)
      (fun sOut sC e0 e1 hlt => by
        rw [hBankSelf]; dsimp only [op']
        exact Function.update_of_ne (list_ne_of_head_lt hlt fun x hx => by
          simp only [l0, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · unfold bSlot otBase; omega
          · unfold uSlot otBase; omega) _ _)) ?_
  have hPA := hR0.postAudit_carry (d := d) (d' := d') (next := next) (tr' := tr')
    (by simp [hph, SimRecvPhase.data?]) (by simp [hph, SimRecvPhase.stage]) (by simp [hph])
    ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun _ hp => by dsimp only [next] at hp; split_ifs at hp <;> exact hp.2)
  refine hR0.of_step (d := d) (d' := d') (next := next) (tr' := tr')
    (by simp [hph, SimRecvPhase.data?]) (by simp [ComOTSimState.setRecv])
    (by dsimp only [next]; split_ifs <;> rfl) ⟨rfl, rfl, hSB, fun _ _ _ => rfl⟩ ⟨rfl, rfl⟩
    (by dsimp only [next]; split_ifs with hlt
        · exact hlt
        · dsimp only [recvIdxOk]; unfold majWidth; omega)
    (by dsimp only [next]; split_ifs <;> exact hCoin)
    (fun hNC => by
      have hA : (track sender otId).rAudited = numPairs κ := by simpa [hph] using hR0.rAuditedEq hNC
      dsimp only [next]; split_ifs <;> exact hA)
    (by dsimp only [next]; split_ifs with hlt
        · rfl
        · dsimp only [recvOpenedDeltaCond, tr']; omega)
    (by dsimp only [next]; split_ifs <;> exact hD0) hR0.rAlignZero hR0.sentCoinRDom
    ⟨hT0.1, hT0.2.1, fun p hp => by
        have hpLt : p < numPairs κ := by
          dsimp only [next] at hp
          split_ifs at hp <;> (simp only [recvAudSideCond] at hp; exact hp.2)
        exact hT0.2.2.1 p (by simp [hph, SimRecvPhase.stage, hpLt]),
      fun p hp => by
        dsimp only [tr'] at hp ⊢
        by_cases hpe : p = idx
        · subst p; simp [d']
        · simp only [d', Function.update_of_ne hpe]; exact hT0.2.2.2.1 p (by rw [hDel0]; omega),
      fun _ _ h => by dsimp only [next] at h; split_ifs at h <;>
        simp [recvAlignCond, SimRecvPhase.stage] at h,
      fun h => by dsimp only [next] at h; split_ifs at h⟩
    hR0.noEscapeSend
    (fun j' hj' k' hk' side' _ => hR0.afterRotRecv j' hj' k' hk' side' (Or.inl (by simp [hph,
      SimRecvPhase.stage])))
    (by rw [hBankSelf]; exact hR0.recvScratchHasSender)
    hPA.1 hPA.2.1 hPA.2.2.1 hPA.2.2.2.1 hPA.2.2.2.2.1 hPA.2.2.2.2.2.1 hPA.2.2.2.2.2.2
    (fun p hp => by
      rw [hBankSelf]; dsimp only [op', tr', decodePair] at hp ⊢
      by_cases hpe : p = idx
      · subst p; simp only [Function.update_self, hAudIdx]
        change Function.update (sim.simHCom.hcom.bank (1 - sender)).opened l0 (some deltaVal) l0 =
          some deltaVal
        rw [Function.update_self]
      · simp only [Function.update_of_ne hpe]
        have hOld := hR0.rDeltaOpened p (by rw [hDel0]; omega)
        dsimp only [decodePair] at hOld
        have hne : [bSlot (cap κ) κ otId (p / privRep κ) (p % privRep κ)
            !(track sender otId).rAudSide p, uSlot (cap κ) κ otId] ≠ l0 := fun hEq => by
          rw [hEq, hL0None] at hOld; cases hOld
        rw [Function.update_of_ne hne]; exact hOld)
    (fun j' hj' k' hk' side' v hv => by
      rw [hBankSelf] at hv; dsimp only [op', tr'] at hv ⊢
      by_cases hEq : [bSlot (cap κ) κ otId j' k' side', uSlot (cap κ) κ otId] = l0
      · rw [hEq, Function.update_self, Option.some.injEq] at hv; subst hv
        obtain ⟨_, hjE, hkE, hsE⟩ := bSlot_inj hj' hk' hdec.1 hdec.2 (List.cons.inj hEq).1
        have hpEq : pairIdx κ j' k' = idx := by rw [hjE, hkE]; exact pairIdx_decodePair κ idx
        refine ⟨by omega, by rw [hpEq, hAudIdx, hsE], by rw [hpEq]; update_simp⟩
      · rw [Function.update_of_ne hEq] at hv
        obtain ⟨h1, h2, h3⟩ := hR0.rDeltaOpenDom j' hj' k' hk' side' v hv
        rw [hDel0] at h1
        exact ⟨by omega, h2, by update_simp using h3⟩)
    (fun h => by dsimp only [tr'] at h; rw [hD0] at h; cases h)
    (fun sc hsc v hv => by
      rw [hBankSelf] at hv; dsimp only [op'] at hv
      rw [Function.update_of_ne (dOpenList_ne_delta (cap κ) κ otId sc j k hsc sSide).symm] at hv
      have h1 := (hR0.rDOpenDom sc hsc v hv).1; rw [hD0] at h1; cases h1)
    (fun sOut sC e0 e1 hlt => by
      rw [hBankSelf]; dsimp only [op']
      rw [Function.update_of_ne (list_ne_of_exists_lt ⟨sOut, by simp [finalCheckList],
        hlt⟩ fun x hx => by
        simp only [l0, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · unfold bSlot otBase; omega
        · unfold uSlot otBase; omega)]
      exact hR0.noEarlyFinalOpen sOut sC e0 e1 hlt (Or.inl fun _ _ _ => by simp [hph]))

private theorem goodInv_recvStep_stage2Z {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {j : ℕ} (d0 d1 : Bool)
    (hph : sim.simRecv sender otId = .stage2Z d j)
    (_hZero : j = 0 → d0 = false ∧ d1 = false)
    (hAlign : 1 ≤ j →
      let surv := survSide κ d.cSBits d.cRBits
      let delta := fun j' k' => d.deltaBits (pairIdx κ j' k')
      (sim.simHCom.hcom.bank sender).opened (alignList (cap κ) κ otId surv delta false j) =
        some d0 ∧
      (sim.simHCom.hcom.bank sender).opened (alignList (cap κ) κ otId surv delta true j) =
        some d1) :
    let surv := survSide κ d.cSBits d.cRBits
    let s1 := (sim.commitSlot (1 - sender) (zSlot (cap κ) κ otId j) false).openSlot
      (1 - sender) (zCheckList (cap κ) κ otId (surv j) j d0 d1) d0
    let next := if j + 1 < majWidth κ then .stage2Z d (j + 1) else .stage2Circ d 0
    let tr' := if j = 0 then track sender otId else
      { track sender otId with
        rAlign0 := Function.update (track sender otId).rAlign0 j d0
        rAlign1 := Function.update (track sender otId).rAlign1 j d1 }
    GoodInv C cap otCap κ (s1.setRecv sender otId next) ideal (track.set sender otId tr') := by
  intro surv s1 next tr'
  let sim' := s1.setRecv sender otId next
  have hR0 := hInv.recvSlot sender hr otId hot
  have hjLt : j < majWidth κ := by simpa [hph] using hR0.idxBounds
  have hCoin : (track sender otId).rCoinSent = numPairs κ := by simpa [hph] using hR0.rCoinSentEq
  have hDel : (track sender otId).rOpenedDelta = numPairs κ := by
    simpa [hph] using hR0.rOpenedDeltaEq
  have hD0 : (track sender otId).rOpenedD = false := by simpa [hph] using hR0.rOpenedDEq
  have hT0 := hR0.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  have hOff : 9 * numPairs κ + 1 + j < comOTStride κ := by unfold comOTStride; omega
  have hzEq : zSlot (cap κ) κ otId j = otBase (cap κ) κ otId + (9 * numPairs κ + 1 + j) := by
    unfold zSlot; omega
  have hzNone : (sim.simHCom.hcom.bank (1 - sender)).bits (zSlot (cap κ) κ otId j) = none := by
    rw [hzEq]; apply (hInv.bankRel (1 - sender)).scratch_bit_none hr hot hOff
    rw [fin2_sub_self, hph]; unfold scratchOcc
    have h1 : ¬(9 * numPairs κ + 1 + j < 4 * numPairs κ) := by omega
    have h2 : ¬(9 * numPairs κ + 1 + j < 5 * numPairs κ) := by omega
    have h3 : ¬(9 * numPairs κ + 1 + j < 9 * numPairs κ) := by omega
    have h4 : 9 * numPairs κ + 1 + j ≠ 9 * numPairs κ := by omega
    simp [h1, h2, h3, h4, recvWireLim]
  let l0 := zCheckList (cap κ) κ otId (surv j) j d0 d1
  have hRng : ∀ x ∈ l0, x < cap κ ∨
      (otBase (cap κ) κ otId + 5 * numPairs κ ≤ x ∧ x < otBase (cap κ) κ otId + comOTStride κ) := by
    intro x hx
    simp only [l0, zCheckList, List.mem_cons, List.mem_append, blockYSlots, List.mem_map,
      List.mem_range] at hx
    rcases hx with rfl | ⟨k, hk, rfl⟩ | hu
    · exact Or.inr ⟨by unfold zSlot; omega, by unfold zSlot comOTStride; omega⟩
    · have hrt : rotIdx κ j k (surv j k) < 2 * numPairs κ := by
        simpa [numRots] using rotIdx_lt hjLt hk (surv j k)
      exact Or.inr ⟨by unfold ySlot; omega, by unfold ySlot comOTStride; omega⟩
    · split_ifs at hu
      · simp only [List.mem_singleton] at hu; subst hu
        exact Or.inr ⟨by unfold uSlot; omega, by unfold uSlot comOTStride; omega⟩
      · simp at hu
  have hSB : sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender := by
    simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
      ComOTSimState.setBank, Function.update_of_ne (show sender ≠ 1 - sender by omega)]
  let sMid := (sim.commitSlot (1 - sender) (zSlot (cap κ) κ otId j) false).setRecv sender otId next
  have hBankMid : BankRel C (cap κ) (otCap κ) κ (1 - sender) sMid ideal :=
    (hInv.bankRel (1 - sender)).of_recv_commit_wire hr hot hOff hzEq hzNone (by simp [hph])
      (by dsimp only [next]; split_ifs <;> simp)
      ⟨by dsimp only [next]; split_ifs <;> simp [hph, recvBLim],
       by dsimp only [next]; split_ifs <;> simp [hph, recvYLim],
       by dsimp only [next]; split_ifs <;> simp [hph, recvULim],
       by simp [hph, recvWireLim],
       by dsimp only [next]; split_ifs with hlt <;> simp only [recvWireLim, Nat.add_zero]; omega⟩
  have hBankR : BankRel C (cap κ) (otCap κ) κ (1 - sender) sim' ideal := by
    refine hBankMid.of_open_scratch hr ⟨Function.update (sMid.simHCom.hcom.bank (1 - sender)).opened
      l0 (some d0),
      by simp [sim', s1, sMid, ComOTSimState.setRecv, ComOTSimState.openSlot,
        ComOTSimState.commitSlot, ComOTSimState.setBank, l0],
      fun l hl => Function.update_of_ne (allUser_ne_of_exists_ge hl
        ⟨_, List.mem_cons_self .., by unfold zSlot otBase; omega⟩) _ _,
      fun l hl => by
        by_cases h1 : l = l0
        · simp [h1]
        · rw [Function.update_of_ne h1]; exact hl⟩
      rfl (fun _ _ => rfl)
  have hTrKeep : sameSenderTrack tr' (track sender otId) := by
    dsimp only [tr']; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hTrR : tr'.rCoinSent = numPairs κ ∧ tr'.rAudited = (track sender otId).rAudited ∧
      tr'.rOpenedDelta = numPairs κ ∧ tr'.rOpenedD = false ∧
      tr'.rAudSide = (track sender otId).rAudSide ∧ tr'.rAudB = (track sender otId).rAudB ∧
      tr'.rDelta = (track sender otId).rDelta ∧ tr'.rDBit = (track sender otId).rDBit ∧
      tr'.sFailedAny = (track sender otId).sFailedAny ∧
      tr'.sBadBlock = (track sender otId).sBadBlock := by
    dsimp only [tr']; split_ifs <;> exact ⟨hCoin, rfl, hDel, hD0, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hOpenGe : ∀ x ∈ l0, cap κ ≤ x := fun x hx => by
    rcases hRng x hx with h1 | ⟨h1, _⟩
    · exfalso; simp only [l0, zCheckList, List.mem_cons, List.mem_append, blockYSlots,
        List.mem_map, List.mem_range] at hx
      rcases hx with rfl | ⟨_, _, rfl⟩ | hu
      · unfold zSlot otBase at h1; omega
      · unfold ySlot otBase at h1; omega
      · split_ifs at hu
        · simp only [List.mem_singleton] at hu; subst hu; unfold uSlot otBase at h1; omega
        · simp at hu
    · unfold otBase at h1; omega
  have hRBOpen : (sim'.simHCom.hcom.bank (1 - sender)).opened =
      Function.update (sim.simHCom.hcom.bank (1 - sender)).opened l0 (some d0) := by
    simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
      ComOTSimState.setBank, l0]
  refine goodInv_recv_frame hInv hr hot (tr' := tr') ⟨rfl, rfl, rfl, rfl, hSB, rfl⟩
    (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' next hne)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun id hid => by
      simp only [s1, ComOTSimState.setRecv, ComOTSimState.openSlot,
        ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_self]
      exact Function.update_of_ne (fun h => by subst h; simp [hzNone] at hid) _ _)
    (fun ot' hne off _ hhi hb => by
      simp only [s1, ComOTSimState.setRecv, ComOTSimState.openSlot,
        ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_self] at hb
      have hneSlot : otBase (cap κ) κ ot' + off ≠ zSlot (cap κ) κ otId j := by
        rw [hzEq]; intro hEq; exact hne (otBase_add_inj hhi hOff hEq).1
      rwa [Function.update_of_ne hneSlot] at hb)
    (fun ot' hne ids hRec => by
      rw [hRBOpen]; exact Function.update_of_ne (isRecvList_ne_of_range hRng hRec hne.symm) _ _)
    (fun ot' ids hSnd => by
      rw [hRBOpen]; exact Function.update_of_ne (isSenderList_ne_of_recvRange hRng hSnd) _ _)
    hBankR
    (hInv.fotRel.of_recv_sameBLim hr (by simp [hph])
      (by simp only [ComOTSimState.setRecv, Function.update_self]; dsimp only [next]
          split_ifs <;> simp)
      (by simp only [ComOTSimState.setRecv, Function.update_self, hph]; dsimp only [next]
          split_ifs <;> rfl)
      (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' next hne)
      ⟨rfl, rfl, rfl, hSB⟩ ⟨hTrKeep.1, hTrKeep.2.2.2.1, hTrKeep.2.2.2.2.1⟩)
    (fun hs => (hInv.senderSlot sender hs otId hot).of_recv_step hr ⟨rfl, rfl, rfl, hSB⟩ hTrKeep
      (fun _ _ _ h => h)
      (fun j' _ k' _ side' v hv => by
        rw [hRBOpen]; dsimp only [l0]
        rw [Function.update_of_ne (zCheckList_ne_delta (cap κ) κ otId (surv j) j j' k' d0 d1 side')]
        exact hv)
      (fun sc hsc v hv => by
        rw [hRBOpen, Function.update_of_ne (list_ne_of_exists_lt ⟨sc, by simp [dOpenList],
          hsc⟩ hOpenGe)]
        exact hv)
      (fun sOut sC e0 e1 hlt => by
        rw [hRBOpen]
        exact Function.update_of_ne (list_ne_of_exists_lt ⟨sOut, by simp [finalCheckList],
          hlt⟩ hOpenGe) _ _)) ?_
  refine hR0.of_step (d := d) (d' := d) (next := next) (tr' := tr')
    (by simp [hph, SimRecvPhase.data?]) (by simp [ComOTSimState.setRecv])
    (by dsimp only [next]; split_ifs <;> rfl) ⟨rfl, rfl, hSB, fun _ _ _ => rfl⟩ ⟨rfl, rfl⟩
    (by dsimp only [next]; split_ifs with hlt <;> [exact hlt; exact majCircuit_gates_pos κ])
    (by dsimp only [next]; split_ifs <;> exact hTrR.1)
    (fun hNC => by
      have hA : (track sender otId).rAudited = numPairs κ := by simpa [hph] using hR0.rAuditedEq hNC
      dsimp only [next]; split_ifs <;> (dsimp only [recvAuditedCond]; rw [hTrR.2.1, hA]))
    (by dsimp only [next]; split_ifs <;> exact hTrR.2.2.1)
    (by dsimp only [next]; split_ifs <;> exact hTrR.2.2.2.1)
    (by dsimp only [tr']; split_ifs with hj0
        · exact hR0.rAlignZero
        · exact ⟨by simp [Function.update_of_ne (Ne.symm hj0), hR0.rAlignZero.1],
            by simp [Function.update_of_ne (Ne.symm hj0), hR0.rAlignZero.2]⟩)
    (fun p => by rw [hTrR.1, ← hCoin]; exact hR0.sentCoinRDom p)
    ⟨fun p hp => by rw [hTrR.1, ← hCoin] at hp; exact hT0.1 p hp,
     fun hC p hp => by
      rw [hTrR.1, ← hCoin] at hp; rw [hTrR.2.2.2.2.1, hTrR.2.2.2.2.2.1]; exact hT0.2.1 hC p hp,
     fun p hp => by
      have hpLt : p < numPairs κ := by
        dsimp only [next] at hp; split_ifs at hp <;> (simp only [recvAudSideCond] at hp; exact hp.2)
      rw [hTrR.2.2.2.2.1]; exact hT0.2.2.1 p (by simp [hph, SimRecvPhase.stage, hpLt]),
     fun p hp => by rw [hTrR.2.2.1, ← hDel] at hp; rw [hTrR.2.2.2.2.2.2.1]; exact hT0.2.2.2.1 p hp,
     fun j' hj1 hj2 => by
      have hlt : j' < j + 1 := by
        dsimp only [next] at hj2; split_ifs at hj2 with h1 <;>
          simp only [recvAlignCond] at hj2 <;> omega
      by_cases hje : j' = j
      · subst j'; have hjne : j ≠ 0 := by omega
        dsimp only [tr']; simp only [hjne, ↓reduceIte, Function.update_self]; exact hAlign hj1
      · have hEq : tr'.rAlign0 j' = (track sender otId).rAlign0 j' ∧
            tr'.rAlign1 j' = (track sender otId).rAlign1 j' := by
          dsimp only [tr']; refine ⟨by update_simp, by update_simp⟩
        rw [hEq.1, hEq.2]; exact hT0.2.2.2.2.2.2.1 j' hj1 (by simp [hph]; omega),
     fun h => by dsimp only [next] at h; split_ifs at h⟩
    (fun hC => by
      have : escapeSend κ tr' = escapeSend κ (track sender otId) := by
        simp only [escapeSend, sBadCount, hTrR.2.2.2.2.2.2.2.2.1, hTrR.2.2.2.2.2.2.2.2.2]; rfl
      rw [this]; exact hR0.noEscapeSend hC)
    (fun j' hj' k' hk' side' _ => hR0.afterRotRecv j' hj' k' hk' side' (Or.inl (by simp [hph,
      SimRecvPhase.stage])))
    ⟨fun j' hj' k' hk' side' _ => (hR0.afterRotRecv j' hj' k' hk' side' (Or.inl (by simp [hph,
      SimRecvPhase.stage]))).2.2,
     fun _ j' hj' k' hk' side' => (hR0.afterRotRecv j' hj' k' hk' side' (Or.inl (by simp [hph,
       SimRecvPhase.stage]))).2.2⟩
    (fun hC j' hj' k' hk' _ => hR0.afterWaitCoinS hC j' hj' k' hk' (Or.inl (by simp [hph,
      SimRecvPhase.stage])))
    (fun hC p hp => by
      rw [hTrR.1, ← hCoin] at hp
      rw [hTrR.2.2.2.2.1, hTrR.2.2.2.2.2.1, hTrR.2.2.2.2.2.2.2.2.1, hTrR.2.2.2.2.2.2.2.2.2]
      exact hR0.corruptSendCoinTrack hC p hp)
    (fun hC hF => by
      rw [hTrR.2.2.2.2.2.2.2.2.1] at hF
      rw [hTrR.1, ← hCoin, hTrR.2.2.2.2.1, hTrR.2.2.2.2.2.1]
      exact hR0.sFailedAnyWitness hC hF)
    (fun hC p hp _ => by
      rw [hTrR.2.2.2.2.1, hTrR.2.2.2.2.2.1]
      exact hR0.corruptSendAudPassed hC p hp (by simp [hph, SimRecvPhase.stage]))
    (fun hC _ _ => by
      rw [hTrR.2.2.2.2.2.2.2.2.1]
      exact hR0.corruptSendNoFailAfterAudit hC (by simp [hph, SimRecvPhase.stage]) (by simp [hph]))
    (fun hC _ => hR0.corruptSenderNoEarlySub hC (by simp [hph, SimRecvPhase.stage]))
    (fun hNC p hp => by
      have hpLt : p < numPairs κ := by
        dsimp only [next] at hp; split_ifs at hp <;> (simp only [recvAudSideCond] at hp; exact hp.2)
      rw [hTrKeep.1, hTrKeep.2.2.2.1, hTrKeep.2.2.2.2.1]
      exact hR0.honestPairSync hNC d (by simp [hph, SimRecvPhase.data?]) p
        (by simp [hph, SimRecvPhase.stage, hpLt]))
    (fun p hp => by
      rw [hTrR.2.2.1, ← hDel] at hp; rw [hRBOpen, hTrR.2.2.2.2.1, hTrR.2.2.2.2.2.2.1]
      dsimp only [l0, decodePair]
      rw [Function.update_of_ne (zCheckList_ne_delta (cap κ) κ otId (surv j) j _ _ d0 d1 _)]
      exact hR0.rDeltaOpened p hp)
    (fun j' hj' k' hk' side' v hv => by
      rw [hRBOpen] at hv; dsimp only [l0] at hv
      rw [Function.update_of_ne (zCheckList_ne_delta (cap κ) κ otId (surv j) j j' k' d0 d1 side')]
        at hv
      rw [hTrR.2.2.1, ← hDel, hTrR.2.2.2.2.1, hTrR.2.2.2.2.2.2.1]
      exact hR0.rDeltaOpenDom j' hj' k' hk' side' v hv)
    (fun h => by rw [hTrR.2.2.2.1] at h; cases h)
    (fun sc hsc v hv => by
      rw [hRBOpen, Function.update_of_ne (list_ne_of_exists_lt ⟨sc, by simp [dOpenList],
        hsc⟩ hOpenGe)] at hv
      have h1 := (hR0.rDOpenDom sc hsc v hv).1; rw [hD0] at h1; cases h1)
    (fun sOut sC e0 e1 hlt => by
      rw [hRBOpen, Function.update_of_ne (list_ne_of_exists_lt ⟨sOut, by simp [finalCheckList],
        hlt⟩ hOpenGe)]
      exact hR0.noEarlyFinalOpen sOut sC e0 e1 hlt (Or.inl fun _ _ _ => by simp [hph]))

private theorem goodInv_recvStep_stage2Circ {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {g : ℕ}
    (hph : sim.simRecv sender otId = .stage2Circ d g)
    (hg : g < (majCircuit κ).gates.length) :
    let gate := (majCircuit κ).gates[g]'hg
    let dstSlot := majWireSlot (cap κ) κ otId gate.dst
    let s1 := sim.commitSlot (1 - sender) dstSlot false
    let s2 := match gate with
      | .xor dst srcs const => s1.openSlot (1 - sender) (circXorList (cap κ) κ otId dst srcs) const
      | .and _ a b =>
        if s1.simHCom.andSlots (1 - sender) dstSlot = AndSlotState.idle then
          { s1 with
            simHCom := s1.simHCom.setAnd (1 - sender) dstSlot
              (.pending (majWireSlot (cap κ) κ otId a) (majWireSlot (cap κ) κ otId b)) }
        else s1
    let next :=
        if g + 1 < (majCircuit κ).gates.length then .stage2Circ d (g + 1) else .stage6OpenD d
    GoodInv C cap otCap κ (s2.setRecv sender otId next) ideal track := by
  intro gate dstSlot s1 s2 next
  let sim' := s2.setRecv sender otId next
  have hR0 := hInv.recvSlot sender hr otId hot
  have hCoin : (track sender otId).rCoinSent = numPairs κ := by simpa [hph] using hR0.rCoinSentEq
  have hDel : (track sender otId).rOpenedDelta = numPairs κ := by
    simpa [hph] using hR0.rOpenedDeltaEq
  have hD0 : (track sender otId).rOpenedD = false := by simpa [hph] using hR0.rOpenedDEq
  have hT0 := hR0.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  have hWF := (majCircuit_wf κ).2.1 g hg
  have hDstEq : gate.dst = majWidth κ + g := by
    have hNI : (majCircuit κ).numInputs = majWidth κ := (majCircuit_wf κ).1
    simpa [gate, hNI] using hWF.1
  have hMaxG : (majCircuit κ).gates.length ≤ majCircuitMaxGates κ := majCircuit_gates_le κ
  have hOff : 9 * numPairs κ + 1 + (majWidth κ + g) < comOTStride κ := by
    unfold comOTStride; omega
  have hSlotEq : dstSlot = otBase (cap κ) κ otId + (9 * numPairs κ + 1 + (majWidth κ + g)) := by
    dsimp only [dstSlot]; rw [hDstEq]; unfold majWireSlot circWireSlot
    have hng : ¬(majWidth κ + g < majWidth κ) := by omega
    simp only [hng, ↓reduceIte]; omega
  have hDstNone : (sim.simHCom.hcom.bank (1 - sender)).bits dstSlot = none := by
    rw [hSlotEq]; apply (hInv.bankRel (1 - sender)).scratch_bit_none hr hot hOff
    rw [fin2_sub_self, hph]; unfold scratchOcc
    have h1 : ¬(9 * numPairs κ + 1 + (majWidth κ + g) < 4 * numPairs κ) := by omega
    have h2 : ¬(9 * numPairs κ + 1 + (majWidth κ + g) < 5 * numPairs κ) := by omega
    have h3 : ¬(9 * numPairs κ + 1 + (majWidth κ + g) < 9 * numPairs κ) := by omega
    have h4 : 9 * numPairs κ + 1 + (majWidth κ + g) ≠ 9 * numPairs κ := by omega
    simp [h1, h2, h3, h4, recvWireLim]
  have hSB : sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender := by
    cases hgt : gate with
    | xor dst srcs const =>
      simp [sim', s2, s1, hgt, ComOTSimState.setRecv, ComOTSimState.openSlot,
        ComOTSimState.commitSlot, ComOTSimState.setBank,
          Function.update_of_ne (show sender ≠ 1 - sender by omega)]
    | and dst a b =>
      dsimp only [sim', s2]; rw [hgt]; split_ifs <;>
        simp [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank,
          HComAndState.setAnd, Function.update_of_ne (show sender ≠ 1 - sender by omega)]
  have hSAnd : sim'.simHCom.andSlots sender = sim.simHCom.andSlots sender := by
    cases hgt : gate with
    | xor dst srcs const => dsimp only [sim', s2]; rw [hgt]; rfl
    | and dst a b =>
      dsimp only [sim', s2]; rw [hgt]; split_ifs <;>
        simp [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank,
          HComAndState.setAnd, Function.update_of_ne (show sender ≠ 1 - sender by omega)]
  have hS2Fields : s2.simRecv = sim.simRecv ∧ s2.simSender = sim.simSender ∧
      s2.simSenderAnn = sim.simSenderAnn ∧ s2.simRecvAnn = sim.simRecvAnn ∧
      s2.simSentCoinR = sim.simSentCoinR ∧ s2.simABits = sim.simABits ∧
      s2.simFOT = sim.simFOT := by
    cases hgt : gate with
    | xor dst srcs const => dsimp only [s2]; rw [hgt]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | and dst a b =>
      dsimp only [s2]; rw [hgt]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hBitsR : (sim'.simHCom.hcom.bank (1 - sender)).bits =
      Function.update (sim.simHCom.hcom.bank (1 - sender)).bits dstSlot (some false) := by
    cases hgt : gate with
    | xor dst srcs const =>
      simp [sim', s2, s1, hgt, ComOTSimState.setRecv, ComOTSimState.openSlot,
        ComOTSimState.commitSlot, ComOTSimState.setBank]
    | and dst a b =>
      dsimp only [sim', s2]; rw [hgt]; split_ifs <;>
        simp [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank,
          HComAndState.setAnd]
  let sMid := (sim.commitSlot (1 - sender) dstSlot false).setRecv sender otId next
  have hBankMid : BankRel C (cap κ) (otCap κ) κ (1 - sender) sMid ideal :=
    (hInv.bankRel (1 - sender)).of_recv_commit_wire hr hot hOff hSlotEq hDstNone (by simp [hph])
      (by dsimp only [next]; split_ifs <;> simp)
      ⟨by dsimp only [next]; split_ifs <;> simp [hph, recvBLim],
       by dsimp only [next]; split_ifs <;> simp [hph, recvYLim],
       by dsimp only [next]; split_ifs <;> simp [hph, recvULim],
       by simp [hph, recvWireLim],
       by dsimp only [next]; split_ifs with hlt <;> simp only [recvWireLim] <;> omega⟩
  have hXorRng : ∀ dst srcs const, gate = .xor dst srcs const →
      ∀ x ∈ circXorList (cap κ) κ otId dst srcs,
        otBase (cap κ) κ otId + 5 * numPairs κ ≤ x ∧ x < otBase (cap κ) κ otId + comOTStride κ := by
    intro dst srcs const hgt x hx
    simp only [circXorList, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨w, hw, rfl⟩
    · have hdLt : dst < majWidth κ + majCircuitMaxGates κ := by
        have : dst = gate.dst := by rw [hgt]; rfl
        omega
      exact majWireSlot_in_recvWindow hdLt
    · have hwLt : w < majWidth κ + g := by
        have hNI : (majCircuit κ).numInputs = majWidth κ := (majCircuit_wf κ).1
        have hIn := hWF.2 w (by change w ∈ gate.inputs; rw [hgt]; exact hw)
        simpa [hNI] using hIn
      exact majWireSlot_in_recvWindow (by omega)
  have hBankR : BankRel C (cap κ) (otCap κ) κ (1 - sender) sim' ideal := by
    cases hgt : gate with
    | xor dst srcs const =>
      refine hBankMid.of_open_scratch hr
        ⟨Function.update (sMid.simHCom.hcom.bank (1 - sender)).opened
          (circXorList (cap κ) κ otId dst srcs) (some const),
        by simp [sim', s2, s1, sMid, hgt, ComOTSimState.setRecv, ComOTSimState.openSlot,
          ComOTSimState.commitSlot, ComOTSimState.setBank],
        fun l hl => Function.update_of_ne (allUser_ne_of_exists_ge hl
          ⟨_, List.mem_cons_self .., by
            have := (hXorRng dst srcs const hgt _ (List.mem_cons_self ..)).1
            unfold otBase at this; omega⟩) _ _,
        fun l hl => by
          by_cases h1 : l = circXorList (cap κ) κ otId dst srcs
          · simp [h1]
          · rw [Function.update_of_ne h1]; exact hl⟩
        (by dsimp only [sim', s2, sMid]; rw [hgt]; rfl)
        (fun _ _ => by dsimp only [sim', s2, sMid]; rw [hgt]; rfl)
    | and dst a b =>
      have hneUser : ∀ idD < cap κ, idD ≠ dstSlot := fun idD hid h => by
        rw [hSlotEq] at h; unfold otBase at h; omega
      exact { hBankMid with
        simCap := by dsimp only [sim', s2]; rw [hgt]; split_ifs <;> exact hBankMid.simCap
        abortedEq := by dsimp only [sim', s2]; rw [hgt]; split_ifs <;> exact hBankMid.abortedEq
        comDelUser := fun id hid => by
          dsimp only [sim', s2]; rw [hgt]; split_ifs <;> exact hBankMid.comDelUser id hid
        openDelUser := fun ids h => by
          dsimp only [sim', s2]; rw [hgt]; split_ifs <;> exact hBankMid.openDelUser ids h
        simBitsLt := fun id h => by
          dsimp only [sim', s2] at h; rw [hgt] at h
          split_ifs at h <;> exact hBankMid.simBitsLt id h
        comDelBits := fun id h => by
          dsimp only [sim', s2] at h ⊢; rw [hgt] at h ⊢
          split_ifs at h ⊢ <;> exact hBankMid.comDelBits id h
        openDelOpened := fun ids h => by
          dsimp only [sim', s2] at h ⊢; rw [hgt] at h ⊢
          split_ifs at h ⊢ <;> exact hBankMid.openDelOpened ids h
        corruptBits := fun hC => absurd hC hr, corruptOpened := fun hC => absurd hC hr
        corruptOpenedXor := fun hC => absurd hC hr, corruptAndHolds := fun hC => absurd hC hr
        corruptAndUser := fun hC => absurd hC hr
        honestBitsSub := fun hq id hid h => by
          dsimp only [sim', s2] at h; rw [hgt] at h
          split_ifs at h <;> exact hBankMid.honestBitsSub hq id hid h
        honestOpenedSub := fun hq ids v hall h => by
          dsimp only [sim', s2] at h; rw [hgt] at h
          split_ifs at h <;> exact hBankMid.honestOpenedSub hq ids v hall h
        honestAndUser := fun hq idD hidD => by
          dsimp only [sim', s2]; rw [hgt]; split_ifs
          · simp only [ComOTSimState.setRecv, HComAndState.setAnd, Function.update_self,
              Function.update_of_ne (hneUser idD hidD)]
            exact hBankMid.honestAndUser hq idD hidD
          · exact hBankMid.honestAndUser hq idD hidD
        honestScratchBits := fun hq x hge hlt exp hexp => by
          dsimp only [sim', s2] at hexp ⊢; rw [hgt] at hexp ⊢; split_ifs at hexp ⊢ <;>
            exact hBankMid.honestScratchBits hq x hge hlt exp hexp }
  have hOpenPres : ∀ l, (∀ dst srcs const, gate = .xor dst srcs const →
      l ≠ circXorList (cap κ) κ otId dst srcs) →
      (sim'.simHCom.hcom.bank (1 - sender)).opened l =
        (sim.simHCom.hcom.bank (1 - sender)).opened l := fun l hne => by
    cases hgt : gate with
    | xor dst srcs const =>
      simp only [sim', s2, s1, hgt, ComOTSimState.setRecv, ComOTSimState.openSlot,
        ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_self]
      exact Function.update_of_ne (hne dst srcs const hgt) _ _
    | and dst a b =>
      dsimp only [sim', s2]; rw [hgt]; split_ifs <;>
        simp [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank,
          HComAndState.setAnd]
  have hPhNeS2 : ∀ s' ot', s' ≠ sender ∨ ot' ≠ otId → sim'.simRecv s' ot' = sim.simRecv s' ot' :=
    fun s' ot' hne => by
      change (s2.setRecv sender otId next).simRecv s' ot' = sim.simRecv s' ot'
      rw [setRecv_ne s2 sender s' otId ot' next hne, hS2Fields.1]
  rw [← MidTrack.set_self_eq track sender otId]
  refine goodInv_recv_frame hInv hr hot (tr' := track sender otId)
    ⟨hS2Fields.2.1, hS2Fields.2.2.1, hS2Fields.2.2.2.1, hS2Fields.2.2.2.2.2.1, hSB, hSAnd⟩
    hPhNeS2 (fun s' ot' _ => by change s2.simSentCoinR s' ot' = _; rw [hS2Fields.2.2.2.2.1])
    (fun s' ot' _ j k side => by change s2.simFOT s' _ = _; rw [hS2Fields.2.2.2.2.2.2])
    (fun id hid => by rw [hBitsR]; exact Function.update_of_ne (fun h =>
      by subst h; simp [hDstNone] at hid) _ _)
    (fun ot' hne off _ hhi hb => by
      rw [hBitsR] at hb
      have hneSlot : otBase (cap κ) κ ot' + off ≠ dstSlot := by
        rw [hSlotEq]; intro hEq; exact hne (otBase_add_inj hhi hOff hEq).1
      rwa [Function.update_of_ne hneSlot] at hb)
    (fun ot' hne ids hRec => hOpenPres ids fun dst srcs const hgt =>
      isRecvList_ne_of_range (fun x hx =>
        Or.inr (hXorRng dst srcs const hgt x hx)) hRec hne.symm)
    (fun ot' ids hSnd => hOpenPres ids fun dst srcs const hgt =>
      isSenderList_ne_of_recvRange (fun x hx => Or.inr (hXorRng dst srcs const hgt x hx)) hSnd)
    hBankR
    (hInv.fotRel.of_recv_sameBLim hr (by simp [hph])
      (by simp only [ComOTSimState.setRecv, Function.update_self]; dsimp only [next]
          split_ifs <;> simp)
      (by simp only [ComOTSimState.setRecv, Function.update_self, hph]; dsimp only [next]
          split_ifs <;> rfl)
      hPhNeS2 ⟨hS2Fields.2.2.2.2.2.2, hS2Fields.2.1, hS2Fields.2.2.2.2.2.1, hSB⟩ ⟨rfl, rfl, rfl⟩)
    (fun hs => (hInv.senderSlot sender hs otId hot).of_recv_step hr
      ⟨by change s2.simSender sender otId = _; rw [hS2Fields.2.1],
       by change s2.simSenderAnn sender otId = _; rw [hS2Fields.2.2.1],
       by change s2.simABits sender otId = _; rw [hS2Fields.2.2.2.2.2.1], hSB⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun _ _ _ h => by change s2.simSentCoinR _ _ _ = _; rw [hS2Fields.2.2.2.2.1]; exact h)
      (fun j' hj' k' hk' side' v hv => by
        rw [hOpenPres _ fun dst srcs _ _ => circXorList_ne_delta _ _ _ dst srcs j' k' hj' hk' side']
        exact hv)
      (fun sc hsc v hv => by
        rw [hOpenPres _ fun dst srcs const hgt => list_ne_of_exists_lt ⟨sc, by simp [dOpenList],
          hsc⟩
          fun x hx =>
            by have := (hXorRng dst srcs const hgt x hx).1; unfold otBase at this; omega]; exact hv)
      (fun sOut sC e0 e1 hlt => hOpenPres _ fun dst srcs const hgt =>
        list_ne_of_exists_lt ⟨sOut, by simp [finalCheckList], hlt⟩ fun x hx => by
          have := (hXorRng dst srcs const hgt x hx).1; unfold otBase at this; omega)) ?_
  have hPA := hR0.postAudit_carry (d := d) (d' := d) (next := next) (tr' := track sender otId)
    (by simp [hph, SimRecvPhase.data?]) (by simp [hph, SimRecvPhase.stage]) (by simp [hph])
    ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun _ hp => by dsimp only [next] at hp; split_ifs at hp <;> exact hp.2)
  refine hR0.of_step (d := d) (d' := d) (next := next) (tr' := track sender otId)
    (by simp [hph, SimRecvPhase.data?]) (by simp [ComOTSimState.setRecv])
    (by dsimp only [next]; split_ifs <;> rfl)
    ⟨hS2Fields.2.1, hS2Fields.2.2.2.1, hSB,
      fun _ _ _ => by change ((s2.simFOT _ _).getD _).senderMsgs = _; rw [hS2Fields.2.2.2.2.2.2]⟩
    ⟨rfl, rfl⟩
    (by dsimp only [next]; split_ifs with hlt <;> [exact hlt; trivial])
    (by dsimp only [next]; split_ifs <;> exact hCoin)
    (fun hNC => by
      have hA : (track sender otId).rAudited = numPairs κ := by simpa [hph] using hR0.rAuditedEq hNC
      dsimp only [next]; split_ifs <;> exact hA)
    (by dsimp only [next]; split_ifs <;> exact hDel)
    (by dsimp only [next]; split_ifs <;> exact hD0) hR0.rAlignZero
    (fun p =>
      by change (s2.simSentCoinR sender otId p).isSome =
        _; rw [hS2Fields.2.2.2.2.1]; exact hR0.sentCoinRDom p)
    ⟨fun p hp =>
      by change s2.simSentCoinR sender otId p = _; rw [hS2Fields.2.2.2.2.1]; exact hT0.1 p hp,
     hT0.2.1,
     fun p hp => by
      have hpLt : p < numPairs κ := by
        dsimp only [next] at hp; split_ifs at hp <;> (simp only [recvAudSideCond] at hp; exact hp.2)
      exact hT0.2.2.1 p (by simp [hph, SimRecvPhase.stage, hpLt]),
     hT0.2.2.2.1,
     fun j' hj1 hj2 => by
      have hjLt : j' < majWidth κ := by
        dsimp only [next] at hj2
        split_ifs at hj2 <;> (simp only [recvAlignCond] at hj2; exact hj2.2)
      exact hT0.2.2.2.2.2.2.1 j' hj1 (by simp [hph, SimRecvPhase.stage, hjLt]),
     fun h => by dsimp only [next] at h; split_ifs at h⟩
    hR0.noEscapeSend
    (fun j' hj' k' hk' side' _ => hR0.afterRotRecv j' hj' k' hk' side' (Or.inl (by simp [hph,
      SimRecvPhase.stage])))
    ⟨fun j' hj' k' hk' side' _ => (hR0.afterRotRecv j' hj' k' hk' side' (Or.inl (by simp [hph,
      SimRecvPhase.stage]))).2.2,
     fun _ j' hj' k' hk' side' => (hR0.afterRotRecv j' hj' k' hk' side' (Or.inl (by simp [hph,
       SimRecvPhase.stage]))).2.2⟩
    hPA.1 hPA.2.1 hPA.2.2.1 hPA.2.2.2.1 hPA.2.2.2.2.1 hPA.2.2.2.2.2.1 hPA.2.2.2.2.2.2
    (fun p hp => by
      have hdec := decodePair_lt (hDel ▸ hp)
      dsimp only [decodePair]
      rw [hOpenPres _ fun dst srcs _ _ => circXorList_ne_delta _ _ _ dst srcs _ _ hdec.1 hdec.2 _]
      exact hR0.rDeltaOpened p hp)
    (fun j' hj' k' hk' side' v hv => by
      rw [hOpenPres _ fun dst srcs _ _ =>
        circXorList_ne_delta _ _ _ dst srcs j' k' hj' hk' side'] at hv
      exact hR0.rDeltaOpenDom j' hj' k' hk' side' v hv)
    (fun h => by rw [hD0] at h; cases h)
    (fun sc hsc v hv => by
      rw [hOpenPres _ fun dst srcs const hgt => list_ne_of_exists_lt ⟨sc, by simp [dOpenList], hsc⟩
        fun x hx =>
          by have := (hXorRng dst srcs const hgt x hx).1; unfold otBase at this; omega] at hv
      have h1 := (hR0.rDOpenDom sc hsc v hv).1; rw [hD0] at h1; cases h1)
    (fun sOut sC e0 e1 hlt => by
      rw [hOpenPres _ fun dst srcs const hgt => list_ne_of_exists_lt ⟨sOut,
        by simp [finalCheckList], hlt⟩
        fun x hx => by have := (hXorRng dst srcs const hgt x hx).1; unfold otBase at this; omega]
      exact hR0.noEarlyFinalOpen sOut sC e0 e1 hlt (Or.inl fun _ _ _ => by simp [hph]))

private theorem goodInv_recvStep_stage6OpenD {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} (dBit : Bool)
    (hph : sim.simRecv sender otId = .stage6OpenD d) :
    let s1 := sim.openSlot (1 - sender) (dOpenList (cap κ) κ otId d.slotC) dBit
    let d' : SimRecvData := { d with dBit := dBit }
    let tr' := { track sender otId with rOpenedD := true, rDBit := dBit }
    GoodInv C cap otCap κ (s1.setRecv sender otId (.stage6Finish d')) ideal
      (track.set sender otId tr') := by
  intro s1 d' tr'
  let sim' := s1.setRecv sender otId (.stage6Finish d')
  have hR0 := hInv.recvSlot sender hr otId hot
  have hSub := hR0.dataSub d (by simp [hph, SimRecvPhase.data?])
  have hSlotC : d.slotC < cap κ := (hR0.idealSubValid _ hSub).1
  have hCoin : (track sender otId).rCoinSent = numPairs κ := by simpa [hph] using hR0.rCoinSentEq
  have hDel : (track sender otId).rOpenedDelta = numPairs κ := by
    simpa [hph] using hR0.rOpenedDeltaEq
  have hD0 : (track sender otId).rOpenedD = false := by simpa [hph] using hR0.rOpenedDEq
  have hT0 := hR0.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  let l0 := dOpenList (cap κ) κ otId d.slotC
  let op' := Function.update (sim.simHCom.hcom.bank (1 - sender)).opened l0 (some dBit)
  have hBankSelf : sim'.simHCom.hcom.bank (1 - sender) =
      { sim.simHCom.hcom.bank (1 - sender) with opened := op' } := by
    simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank, op', l0]
  have hSB : sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender := by
    simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank,
      Function.update_of_ne (show sender ≠ 1 - sender by omega)]
  have hRng : ∀ x ∈ l0, x < cap κ ∨
      (otBase (cap κ) κ otId + 5 * numPairs κ ≤ x ∧ x < otBase (cap κ) κ otId + comOTStride κ) := by
    intro x hx
    simp only [l0, dOpenList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inr ⟨by unfold uSlot; omega, by unfold uSlot comOTStride; omega⟩
    · exact Or.inl hSlotC
  refine goodInv_recv_frame hInv hr hot (tr' := tr') ⟨rfl, rfl, rfl, rfl, hSB, rfl⟩
    (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' _ hne)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ => by rw [hBankSelf]) (fun _ _ _ _ _ h => by rw [hBankSelf] at h; exact h)
    (fun ot' hne ids hRec => by
      rw [hBankSelf]; dsimp only [op']
      exact Function.update_of_ne (isRecvList_ne_of_range hRng hRec hne.symm) _ _)
    (fun ot' ids hSnd => by
      rw [hBankSelf]; dsimp only [op']
      exact Function.update_of_ne (isSenderList_ne_of_recvRange hRng hSnd) _ _)
    ((hInv.bankRel (1 - sender)).of_recv_openStep hr (by simp [hph])
      (by simp [ComOTSimState.setRecv])
      (by simp [ComOTSimState.setRecv, hph, recvBLim, recvYLim, recvULim, recvWireLim])
      (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' _ hne) ⟨rfl, rfl⟩
      ⟨op', hBankSelf,
        fun l hl => Function.update_of_ne (allUser_ne_of_exists_ge hl
          ⟨uSlot (cap κ) κ otId, by simp [l0, dOpenList], by unfold uSlot otBase; omega⟩) _ _,
        fun l hl => by
          dsimp only [op']; by_cases h1 : l = l0
          · simp [h1]
          · rw [Function.update_of_ne h1]; exact hl⟩)
    (hInv.fotRel.of_recv_sameBLim hr (by simp [hph]) (by simp [ComOTSimState.setRecv])
      (by simp [ComOTSimState.setRecv, hph, recvBLim])
      (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' _ hne)
      ⟨rfl, rfl, rfl, hSB⟩ ⟨rfl, rfl, rfl⟩)
    (fun hs => (hInv.senderSlot sender hs otId hot).of_recv_step hr ⟨rfl, rfl, rfl, hSB⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ _ h => h)
      (fun j' _ k' _ side' v hv => by
        rw [hBankSelf]; dsimp only [op']
        rw [Function.update_of_ne (dOpenList_ne_delta (cap κ) κ otId d.slotC j' k' hSlotC side')]
        exact hv)
      (fun sc hsc v hv => by
        have h1 := (hR0.rDOpenDom sc hsc v hv).1; rw [hD0] at h1; cases h1)
      (fun sOut sC e0 e1 hlt => by
        rw [hBankSelf]; dsimp only [op']
        exact Function.update_of_ne (dOpenList_ne_finalCheck hlt e0 e1) _ _)) ?_
  have hPA := hR0.postAudit_carry (d := d) (d' := d') (next := .stage6Finish d') (tr' := tr')
    (by simp [hph, SimRecvPhase.data?]) (by simp [hph, SimRecvPhase.stage]) (by simp [hph])
    ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ hp => hp.2)
  refine hR0.of_step (d := d) (d' := d') (next := .stage6Finish d') (tr' := tr')
    (by simp [hph, SimRecvPhase.data?]) (by simp [ComOTSimState.setRecv]) rfl
    ⟨rfl, rfl, hSB, fun _ _ _ => rfl⟩ ⟨rfl, rfl⟩ trivial hCoin
    (fun hNC => by simpa [hph,
      recvAuditedCond] using hR0.rAuditedEq hNC) hDel rfl hR0.rAlignZero hR0.sentCoinRDom
    ⟨hT0.1, hT0.2.1, fun p hp => hT0.2.2.1 p (by simp [hph, SimRecvPhase.stage, hp.2]),
      hT0.2.2.2.1,
      fun j' hj1 hj2 => hT0.2.2.2.2.2.2.1 j' hj1 (by simp [hph, SimRecvPhase.stage, hj2.2]),
      fun _ => rfl⟩
    hR0.noEscapeSend
    (fun j' hj' k' hk' side' _ => hR0.afterRotRecv j' hj' k' hk' side' (Or.inl (by simp [hph,
      SimRecvPhase.stage])))
    (by rw [hBankSelf]; exact hR0.recvScratchHasSender)
    hPA.1 hPA.2.1 hPA.2.2.1 hPA.2.2.2.1 hPA.2.2.2.2.1 hPA.2.2.2.2.2.1 hPA.2.2.2.2.2.2
    (fun p hp => by
      rw [hBankSelf]; dsimp only [op']
      rw [Function.update_of_ne (dOpenList_ne_delta (cap κ) κ otId d.slotC _ _ hSlotC _)]
      exact hR0.rDeltaOpened p hp)
    (fun j' hj' k' hk' side' v hv => by
      rw [hBankSelf] at hv; dsimp only [op'] at hv
      rw [Function.update_of_ne (dOpenList_ne_delta (cap κ) κ otId d.slotC j' k' hSlotC side')]
        at hv
      exact hR0.rDeltaOpenDom j' hj' k' hk' side' v hv)
    (fun _ => by rw [hBankSelf]; dsimp only [op', tr', l0, d']; rw [Function.update_self])
    (fun sc hsc v hv => by
      rw [hBankSelf] at hv; dsimp only [op', tr'] at hv ⊢
      by_cases hEq : dOpenList (cap κ) κ otId sc = l0
      · rw [hEq, Function.update_self, Option.some.injEq] at hv; exact ⟨rfl, hv.symm⟩
      · rw [Function.update_of_ne hEq] at hv
        have h1 := (hR0.rDOpenDom sc hsc v hv).1; rw [hD0] at h1; cases h1)
    (fun sOut sC e0 e1 hlt => by
      rw [hBankSelf]; dsimp only [op']
      rw [Function.update_of_ne (dOpenList_ne_finalCheck hlt e0 e1)]
      exact hR0.noEarlyFinalOpen sOut sC e0 e1 hlt (Or.inl fun _ _ _ => by simp [hph]))

end Cslib.Crypto.Protocols.UC
