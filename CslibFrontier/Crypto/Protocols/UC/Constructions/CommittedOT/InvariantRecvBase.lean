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
    unfold comOTStride
    omega
  have ho2 : 5 * numPairs κ + 2 * rotIdx κ j2 k2 s2 < comOTStride κ := by
    unfold comOTStride
    omega
  have h' : otBase c κ ot1 + (5 * numPairs κ + 2 * rotIdx κ j1 k1 s1) =
      otBase c κ ot2 + (5 * numPairs κ + 2 * rotIdx κ j2 k2 s2) := by
    unfold bSlot at h
    omega
  obtain ⟨hot, hoff⟩ := otBase_add_inj ho1 ho2 h'
  have hrot : rotIdx κ j1 k1 s1 = rotIdx κ j2 k2 s2 := by omega
  have hdec := congrArg (decodeRot κ) hrot
  rw [decodeRot_rotIdx hk1, decodeRot_rotIdx hk2] at hdec
  cases hdec
  exact ⟨hot, rfl, rfl, rfl⟩

private theorem list_ne_of_head_lt {c x0 : ℕ} {xs l0 : List ℕ}
    (hx0 : x0 < c) (h0 : ∀ x ∈ l0, c ≤ x) : x0 :: xs ≠ l0 := by
  intro hEq
  have := h0 x0 (hEq ▸ List.mem_cons_self ..)
  omega

private theorem list_ne_of_exists_lt {c : ℕ} {l l0 : List ℕ}
    (h1 : ∃ x ∈ l, x < c) (h0 : ∀ y ∈ l0, c ≤ y) : l ≠ l0 := by
  intro hEq
  subst hEq
  obtain ⟨x, hx, hlt⟩ := h1
  have := h0 x hx
  omega

/-- The final Beaver opening list starts at `slotOut < c`, so it never collides with `dOpenList`. -/
theorem dOpenList_ne_finalCheck {c κ ot sc sOut sC : ℕ} (hsOut : sOut < c) (e0 e1 : Bool) :
    finalCheckList c κ ot sOut sC e0 e1 ≠ dOpenList c κ ot sc := by
  intro h
  have h0 := (List.cons.inj h).1
  unfold uSlot otBase at h0
  omega

private theorem zCheckList_ne_delta (c κ ot : ℕ) (surv : ℕ → Bool) (j j' k' : ℕ)
    (d0 d1 side : Bool) :
    [bSlot c κ ot j' k' side, uSlot c κ ot] ≠ zCheckList c κ ot surv j d0 d1 := by
  intro h
  have hlen := congrArg List.length h
  have hpr : 4 ≤ privRep κ := by
    unfold privRep
    omega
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
  unfold uSlot otBase at h1
  omega

private theorem allUser_ne_of_exists_ge {c : ℕ} {l l0 : List ℕ}
    (hl : l.all (· < c) = true) (h0 : ∃ x ∈ l0, c ≤ x) : l ≠ l0 := by
  intro hEq
  subst hEq
  obtain ⟨x, hx, hge⟩ := h0
  simp only [List.all_eq_true, decide_eq_true_eq] at hl
  have := hl x hx
  omega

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
    { annMatch := fun sub h => by
        rw [hKeep.2.1] at h
        exact hS.annMatch sub h
      idealSubValid := hS.idealSubValid
      idleIff := by simpa only [hKeep.1, hKeep.2.1] using hS.idleIff
      dataSub := fun d h => by
        rw [hKeep.1] at h
        exact hS.dataSub d h
      doneIff := fun sc sl => by simpa only [hKeep.1] using hS.doneIff sc sl
      delHasSub := hS.delHasSub
      abortedIff := by simpa only [hKeep.1] using hS.abortedIff
      notBothDoneAborted := hS.notBothDoneAborted
      idxBounds := by simpa only [hKeep.1] using hS.idxBounds
      sOpenedCoinEq := by
        dsimp only
        rw [hKeep.1, hTrSelf, hTr.1]
        exact hS.sOpenedCoinEq
      sOpenedAlignEq := by
        dsimp only
        rw [hKeep.1, hTrSelf, hTr.2.1]
        exact hS.sOpenedAlignEq
      sOpenedEEq := by
        dsimp only
        rw [hKeep.1, hTrSelf, hTr.2.2.1]
        exact hS.sOpenedEEq
      sAlignZero := by
        rw [hTrSelf, hTr.2.2.2.2.2.2.1, hTr.2.2.2.2.2.2.2.1]
        exact hS.sAlignZero
      trackDataMatch := fun d hd => by
        rw [hKeep.1] at hd ⊢
        dsimp only
        rw [hTrSelf]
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
        dsimp only [trSurv]
        rw [hTr.2.2.2.1, hTr.2.2.2.2.1, hTr.2.2.2.2.2.1]
        exact hDelta _ hdec.1 _ hdec.2 _ _ hd2
      waitFinalMatch := fun d sc e0 e1 hph => by
        rw [hKeep.1] at hph
        dsimp only
        rw [hTrSelf]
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
        rw [hTrSelf, hTr.1] at hp
        dsimp only
        rw [hTrSelf, hTr.2.2.2.1, hTr.2.2.2.2.1, hKeep.2.2.1, hKeep.2.2.2]
        exact hS.honestAudOpened hr p hp
      honestCSOpenDom := fun p hp v hv => by
        rw [hKeep.2.2.2] at hv
        rw [hTrSelf, hTr.1, hTr.2.2.2.1]
        exact hS.honestCSOpenDom p hp v hv
      honestCRSync := fun _ p hp hSt => by
        rw [hKeep.1, hTrSelf, hTr.1] at hSt
        rw [hTrSelf, hTr.2.2.2.2.1]
        exact hCR p hp _ (hS.honestCRSync hr p hp hSt)
      noEarlyEOpen := fun s0 d0 br sl hsl hSt => by
        rw [hKeep.1] at hSt
        rw [hKeep.2.2.2]
        exact hS.noEarlyEOpen s0 d0 br sl hsl hSt
      honestEOpened := fun d sc e0 e1 hph => by
        rw [hKeep.1] at hph
        rw [hKeep.2.2.2, hTrSelf, hTr.2.2.2.2.2.2.2.2.1]
        exact hS.honestEOpened d sc e0 e1 hph
      honestAlignOpenDom := fun _ sA dA br j hj1 hj2 v hv => by
        rw [hKeep.2.2.2] at hv
        dsimp only
        unfold trSurv
        rw [hTrSelf, hTr.2.1, hTr.2.2.2.1, hTr.2.2.2.2.1, hTr.2.2.2.2.2.1,
          hTr.2.2.2.2.2.2.1, hTr.2.2.2.2.2.2.2.1]
        exact hS.honestAlignOpenDom hr sA dA br j hj1 hj2 v hv
      honestEOpenDom := fun _ s0 d0 br sl hsl v hv => by
        rw [hKeep.2.2.2] at hv
        dsimp only
        unfold trSurv
        rw [hTrSelf, hTr.2.2.1, hTr.2.2.2.1, hTr.2.2.2.2.1, hTr.2.2.2.2.2.1,
          hTr.2.2.2.2.2.2.2.2.1, hTr.2.2.2.2.2.2.2.2.2.1, hTr.2.2.2.2.2.2.2.2.2.2]
        exact hS.honestEOpenDom hr s0 d0 br sl hsl v hv }

private theorem scratchOcc_recv_ne_aborted (κ : ℕ) (sPh : SimSenderPhase) (rPh : SimRecvPhase)
    (hAb : rPh ≠ .aborted) (off : ℕ) :
    (off < 5 * numPairs κ → scratchOcc κ sPh rPh off = scratchOcc κ sPh .idle off) ∧
    (5 * numPairs κ ≤ off → off < 9 * numPairs κ → (off - 5 * numPairs κ) % 2 = 0 →
      scratchOcc κ sPh rPh off = some (decide ((off - 5 * numPairs κ) / 2 < recvBLim κ rPh))) ∧
    (5 * numPairs κ ≤ off → off < 9 * numPairs κ → (off - 5 * numPairs κ) % 2 ≠ 0 →
      scratchOcc κ sPh rPh off = some (decide ((off - 5 * numPairs κ) / 2 < recvYLim κ rPh))) ∧
    (off = 9 * numPairs κ → scratchOcc κ sPh rPh off = some (recvULim rPh)) ∧
    (9 * numPairs κ < off →
      scratchOcc κ sPh rPh off = some (decide (off - (9 * numPairs κ + 1) < recvWireLim κ rPh))) :=
  by
  cases rPh with
  | aborted => exact absurd rfl hAb
  | _ =>
    refine ⟨fun h => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_, fun h => ?_, fun h => ?_⟩
    · unfold scratchOcc
      by_cases h4 : off < 4 * numPairs κ <;> simp [h4, h]
    · simp [scratchOcc, show ¬(off < 4 * numPairs κ) by omega,
        show ¬(off < 5 * numPairs κ) by omega, h2, h3]
    · simp [scratchOcc, show ¬(off < 4 * numPairs κ) by omega,
        show ¬(off < 5 * numPairs κ) by omega, h2, h3]
    · simp [scratchOcc, h, show ¬(9 * numPairs κ < 4 * numPairs κ) by omega,
        show ¬(9 * numPairs κ < 5 * numPairs κ) by omega]
    · simp [scratchOcc, show ¬(off < 4 * numPairs κ) by omega,
        show ¬(off < 5 * numPairs κ) by omega, show ¬(off < 9 * numPairs κ) by omega,
        show off ≠ 9 * numPairs κ by omega]

private theorem BankRel.of_honest_bits_unchanged {C : Finset (Fin 2)} {c oc κ : ℕ} {p : Fin 2}
    {sim sim' : ComOTSimState} {ideal ideal' : ComOTState}
    (hb0 : BankRel C c oc κ p sim ideal) (hp : p ∉ C)
    (hHCom : ideal'.hcomAnd = ideal.hcomAnd)
    (hCap : (sim'.simHCom.hcom.bank p).cap = (sim.simHCom.hcom.bank p).cap)
    (hAb : (sim'.simHCom.hcom.bank p).aborted = (sim.simHCom.hcom.bank p).aborted)
    (hBits : (sim'.simHCom.hcom.bank p).bits = (sim.simHCom.hcom.bank p).bits)
    (hComDel : (sim'.simHCom.hcom.bank p).comDelivered = (sim.simHCom.hcom.bank p).comDelivered)
    (hOpenDel : (sim'.simHCom.hcom.bank p).openDelivered = (sim.simHCom.hcom.bank p).openDelivered)
    (hOpUser : ∀ l, l.all (· < c) = true →
      (sim'.simHCom.hcom.bank p).opened l = (sim.simHCom.hcom.bank p).opened l)
    (hOpExt : ∀ l, ((sim.simHCom.hcom.bank p).opened l).isSome = true →
      ((sim'.simHCom.hcom.bank p).opened l).isSome = true)
    (hAndUser : ∀ idD < c, sim'.simHCom.andSlots p idD = sim.simHCom.andSlots p idD)
    (hScratch : ∀ x, c ≤ x → x < c + oc * comOTStride κ → ∀ exp,
      scratchOcc κ (sim'.simSender p (slotOTId c κ x)) (sim'.simRecv (1 - p) (slotOTId c κ x))
        (slotOff c κ x) = some exp →
      scratchOcc κ (sim.simSender p (slotOTId c κ x)) (sim.simRecv (1 - p) (slotOTId c κ x))
        (slotOff c κ x) = some exp) :
    BankRel C c oc κ p sim' ideal' where
  simCap := hCap.trans hb0.simCap
  idealCap := (congrArg (fun h => (h.hcom.bank p).cap) hHCom).trans hb0.idealCap
  abortedEq := hAb.trans
    (hb0.abortedEq.trans (congrArg (fun h => (h.hcom.bank p).aborted) hHCom).symm)
  comDelUser id hid :=
    (congrFun hComDel id).trans
      ((hb0.comDelUser id hid).trans
        (congrArg (fun h => (h.hcom.bank p).comDelivered id) hHCom).symm)
  openDelUser ids h :=
    (congrFun hOpenDel ids).trans
      ((hb0.openDelUser ids h).trans
        (congrArg (fun h => (h.hcom.bank p).openDelivered ids) hHCom).symm)
  simBitsLt id h := hb0.simBitsLt id (by simpa only [hBits] using h)
  idealBitsLt id h := hb0.idealBitsLt id (by simpa only [hHCom] using h)
  comDelBits id h := by simpa only [hBits] using hb0.comDelBits id (by simpa only [hComDel] using h)
  openDelOpened ids h := hOpExt ids (hb0.openDelOpened ids (by simpa only [hOpenDel] using h))
  idealComDelBits id h := by
    simpa only [hHCom] using hb0.idealComDelBits id (by simpa only [hHCom] using h)
  idealOpenDelOpened ids h := by
    simpa only [hHCom] using hb0.idealOpenDelOpened ids (by simpa only [hHCom] using h)
  idealOpenedXor ids v h := by
    simpa only [hHCom] using hb0.idealOpenedXor ids v (by simpa only [hHCom] using h)
  corruptBits hC := absurd hC hp
  corruptOpened hC := absurd hC hp
  corruptOpenedXor hC := absurd hC hp
  corruptAndHolds hC := absurd hC hp
  corruptAndUser hC := absurd hC hp
  honestBitsSub hq id hid h := by
    simpa only [hHCom] using hb0.honestBitsSub hq id hid (by simpa only [hBits] using h)
  honestOpenedSub hq ids v hall h := by
    simpa only [hHCom] using
      hb0.honestOpenedSub hq ids v hall (by simpa only [hOpUser ids hall] using h)
  honestAndUser hq idD hidD := by
    simpa only [hAndUser idD hidD, hHCom] using hb0.honestAndUser hq idD hidD
  honestScratchBits hq x hge hlt exp hexp := by
    simpa only [hBits] using hb0.honestScratchBits hq x hge hlt exp (hScratch x hge hlt exp hexp)

private theorem FotRel.of_recv_unchanged {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {sim sim' : ComOTSimState} {track : MidTrack} {tr' : SlotTrack}
    (hf : FotRel C c oc κ sim track) (hr : (1 - sender) ∉ C)
    (hPhNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → sim'.simRecv s1 ot1 = sim.simRecv s1 ot1)
    (hKeep : sim'.simFOT = sim.simFOT ∧ sim'.simSender = sim.simSender ∧
      sim'.simABits = sim.simABits ∧
      sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender)
    (hTrS : tr'.sOpenedCoin = (track sender otId).sOpenedCoin ∧
      tr'.sCS = (track sender otId).sCS ∧ tr'.sCR = (track sender otId).sCR)
    (hHonRecvSelf : ∀ sid : ComOTSid, sid.otId = otId → sid.otId < oc →
      sid.block < majWidth κ → sid.idx < privRep κ → sim'.simRecv sender otId ≠ .aborted →
      ((sim.simFOT sender sid).getD {}).receiverChoice.isSome =
        decide (rotIdx κ sid.block sid.idx sid.side < recvBLim κ (sim'.simRecv sender otId)) ∧
      (rotIdx κ sid.block sid.idx sid.side < recvBLim κ (sim'.simRecv sender otId) →
        (sim.simFOT sender sid).isSome = true)) :
    FotRel C c oc κ sim' (track.set sender otId tr') where
  delNotAborted d' sid' h := by
    simpa only [hKeep.1] using hf.delNotAborted d' sid' (by simpa only [hKeep.1] using h)
  delHasBoth d' sid' h := by
    simpa only [hKeep.1] using hf.delHasBoth d' sid' (by simpa only [hKeep.1] using h)
  honestSenderInRange d' hd' sid' h1 h2 h3 hab := by
    rw [hKeep.2.1] at hab ⊢
    simpa only [hKeep.1] using hf.honestSenderInRange d' hd' sid' h1 h2 h3 hab
  honestSenderOutOfRange d' hd' sid' h := by
    simpa only [hKeep.1] using hf.honestSenderOutOfRange d' hd' sid' h
  honestRecvInRange d' hd' sid' h1 h2 h3 hab := by
    rw [hKeep.1]
    by_cases hEq : d' = sender ∧ sid'.otId = otId
    · rcases hEq with ⟨rfl, h2'⟩
      rw [h2'] at hab ⊢
      exact hHonRecvSelf sid' h2' (h2'.symm ▸ h1) h2 h3 hab
    · rw [hPhNe d' sid'.otId (not_and_or.mp hEq)] at hab ⊢
      exact hf.honestRecvInRange d' hd' sid' h1 h2 h3 hab
  honestRecvOutOfRange d' hd' sid' h := by
    simpa only [hKeep.1] using hf.honestRecvOutOfRange d' hd' sid' h
  corruptRecvDeliveredABit d' hd' hC' sid' h1 h2 h3 msgs β hDel hSM hRC := by
    rw [hKeep.1] at hDel hSM hRC
    simpa only [hKeep.2.2.1] using
      hf.corruptRecvDeliveredABit d' hd' hC' sid' h1 h2 h3 msgs β hDel hSM hRC
  simABitsKnown d' hd' ot' hot' j' hj' k' hk' side' β hSome := by
    rw [hKeep.2.2.1] at hSome
    rcases hf.simABitsKnown d' hd' ot' hot' j' hj' k' hk' side' β hSome with
      ⟨hC', hRC⟩ | ⟨h2, h3⟩
    · exact Or.inl ⟨hC', by simpa only [hKeep.1] using hRC⟩
    · have hTrEq : (track.set sender otId tr' d' ot').sOpenedCoin = (track d' ot').sOpenedCoin ∧
          (track.set sender otId tr' d' ot').sCS = (track d' ot').sCS ∧
          (track.set sender otId tr' d' ot').sCR = (track d' ot').sCR := by
        by_cases hEq : d' = sender ∧ ot' = otId
        · rcases hEq with ⟨rfl, rfl⟩
          simp [MidTrack.set, hTrS]
        · rw [MidTrack.set_ne track sender d' otId ot' tr' (not_and_or.mp hEq)]
          exact ⟨rfl, rfl, rfl⟩
      dsimp only
      rw [hTrEq.1, hTrEq.2.1, hTrEq.2.2]
      refine Or.inr ⟨h2, h3.imp id fun ⟨hC', hSide, hβ⟩ => ⟨hC', hSide, ?_⟩⟩
      have hqs : 1 - d' = sender := by fin_cases sender <;> fin_cases d' <;> simp_all
      rw [hqs] at hβ ⊢
      simpa only [hKeep.2.2.2] using hβ

/-! ### Shared honest-receiver abort (`goodInv_recv_abort`) -/

private theorem finalCheckList_length_ne_one {c κ otId sOut sC : ℕ} {e0 e1 : Bool} :
    (finalCheckList c κ otId sOut sC e0 e1).length ≠ 1 := by
  unfold finalCheckList
  split_ifs <;> simp

private theorem bSlot_in_recvWindow {c κ otId j k : ℕ} (hj : j < majWidth κ) (hk : k < privRep κ)
    (side : Bool) :
    otBase c κ otId + 5 * numPairs κ ≤ bSlot c κ otId j k side ∧
      bSlot c κ otId j k side < otBase c κ otId + comOTStride κ := by
  have hrt : rotIdx κ j k side < 2 * numPairs κ := by simpa [numRots] using rotIdx_lt hj hk side
  exact ⟨by unfold bSlot; omega, by unfold bSlot comOTStride; omega⟩

private theorem ySlot_in_recvWindow {c κ otId j k : ℕ} (hj : j < majWidth κ) (hk : k < privRep κ)
    (side : Bool) :
    otBase c κ otId + 5 * numPairs κ ≤ ySlot c κ otId j k side ∧
      ySlot c κ otId j k side < otBase c κ otId + comOTStride κ := by
  have hrt : rotIdx κ j k side < 2 * numPairs κ := by simpa [numRots] using rotIdx_lt hj hk side
  exact ⟨by unfold ySlot; omega, by unfold ySlot comOTStride; omega⟩

private theorem uSlot_in_recvWindow (c κ otId : ℕ) :
    otBase c κ otId + 5 * numPairs κ ≤ uSlot c κ otId ∧
      uSlot c κ otId < otBase c κ otId + comOTStride κ :=
  ⟨by unfold uSlot; omega, by unfold uSlot comOTStride; omega⟩

private theorem zSlot_in_recvWindow {c κ otId j : ℕ} (hj : j < majWidth κ) :
    otBase c κ otId + 5 * numPairs κ ≤ zSlot c κ otId j ∧
      zSlot c κ otId j < otBase c κ otId + comOTStride κ :=
  ⟨by unfold zSlot; omega, by unfold zSlot comOTStride; omega⟩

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
  have hNeS : 1 - sender ≠ sender := by omega
  have hOT : ideal'.otSlots sender otId = { ideal.otSlots sender otId with recvAborted := true } ∧
      (∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → ideal'.otSlots s1 ot1 = ideal.otSlots s1 ot1) ∧
      ideal'.hcomAnd = ideal.hcomAnd ∧ ideal'.otCap = otCap κ :=
    ⟨by simp [ideal', ComOTState.stepBackdoor, hInv.otCapEq, hNeS, hDelF, ComOTState.setOT],
     fun s1 ot1 hne => by
       simp only [ideal', ComOTState.stepBackdoor, hNeS, ↓reduceIte, hDelF]
       exact setOT_ne ideal sender s1 otId ot1 _ hne,
     by simp [ideal', ComOTState.stepBackdoor, hInv.otCapEq, hNeS, hDelF, ComOTState.setOT],
     by simp [ideal', ComOTState.stepBackdoor, hInv.otCapEq, hNeS, hDelF, ComOTState.setOT]⟩
  obtain ⟨hOTSelf, hOTNe, hHCom, hCapEq⟩ := hOT
  dsimp only [ideal'] at hOTSelf hOTNe hHCom hCapEq
  have hLe : (track sender otId).rCoinSent ≤ numPairs κ ∧
      (sender ∉ C → (track sender otId).rAudited ≤ numPairs κ) ∧
      (track sender otId).rOpenedDelta ≤ numPairs κ := by
    have h1 := hR0.rCoinSentEq
    have h2 := hR0.rAuditedEq
    have h3 := hR0.rOpenedDeltaEq
    have hBd := hR0.idxBounds
    cases h0 : sim.simRecv sender otId <;> simp only [h0] at h1 h2 h3 hBd <;>
      exact ⟨by omega, fun hNC => by
        have := h2 hNC
        omega, by omega⟩
  have hSB : sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender :=
    hBankOther sender (show sender ≠ 1 - sender by omega)
  have hOp2 : ∀ l : List ℕ, l.length ≠ 1 →
      (sim'.simHCom.hcom.bank (1 - sender)).opened l =
        (sim.simHCom.hcom.bank (1 - sender)).opened l := fun l hl => hBankSelf ▸ hOpLen2 l hl
  have hBitsEq : ∀ q, (sim'.simHCom.hcom.bank q).bits = (sim.simHCom.hcom.bank q).bits := fun q =>
    if hqr : q = 1 - sender then by rw [hqr, hBankSelf] else by rw [hBankOther q hqr]
  have hOpS : ∀ q ot' ids, isSenderList (cap κ) κ ot' ids →
      (sim'.simHCom.hcom.bank q).opened ids = (sim.simHCom.hcom.bank q).opened ids :=
    fun q ot' ids hSnd =>
      if hqr : q = 1 - sender then by
        rw [hqr, hBankSelf]
        exact hOpOtherS ot' ids hSnd
      else by rw [hBankOther q hqr]
  have hOpR : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → ∀ ids, isRecvList (cap κ) κ ot1 ids →
      (sim'.simHCom.hcom.bank (1 - s1)).opened ids =
        (sim.simHCom.hcom.bank (1 - s1)).opened ids := fun s1 ot1 hne ids hRec => by
    by_cases hqr : 1 - s1 = 1 - sender
    · have hsEq : s1 = sender := by rw [← fin2_sub_self s1, hqr, fin2_sub_self]
      subst hsEq
      rw [hBankSelf]
      exact hOpOtherR ot1 (hne.resolve_left (not_not.mpr rfl)) ids hRec
    · rw [hBankOther _ hqr]
  refine
    { otCapEq := hCapEq
      bankRel := fun q => by
        by_cases hqr : q = 1 - sender
        · subst hqr
          exact (hInv.bankRel (1 - sender)).of_honest_bits_unchanged hr hHCom
            (by rw [hBankSelf]) (by rw [hBankSelf]) (by rw [hBankSelf]) (by rw [hBankSelf])
            (by rw [hBankSelf]) (fun l hl => hBankSelf ▸ hOpUser l hl)
            (fun l hl => hBankSelf ▸ hOpExt l hl)
            (fun _ _ => by rw [hAux.2.2.2.2.2.2])
            (fun x _ _ exp hexp => by
              rw [hAux.1] at hexp
              rw [fin2_sub_self] at hexp ⊢
              by_cases hotEq : slotOTId (cap κ) κ x = otId
              · rw [hotEq, hPhSelf] at hexp
                rw [hotEq]
                have h5 : slotOff (cap κ) κ x < 5 * numPairs κ := by
                  by_contra hge
                  unfold scratchOcc at hexp
                  simp only [show ¬(slotOff (cap κ) κ x < 4 * numPairs κ) by omega, hge,
                    ↓reduceIte] at hexp
                  split_ifs at hexp
                rw [(scratchOcc_recv_ne_aborted κ (sim.simSender (1 - sender) otId)
                  (sim.simRecv sender otId) hNeAb (slotOff (cap κ) κ x)).1 h5]
                unfold scratchOcc at hexp ⊢
                by_cases h4 : slotOff (cap κ) κ x < 4 * numPairs κ <;>
                  simpa only [h4, h5, ↓reduceIte] using hexp
              · simpa only [hPhNe sender _ (Or.inr hotEq)] using hexp)
        · exact (hInv.bankRel q).congr (hBankOther q hqr) (by rw [hHCom])
            (by rw [hAux.2.2.2.2.2.2]) (by rw [hHCom]) (by rw [hAux.1])
            (funext fun ot => hPhNe (1 - q) ot (Or.inl fun h => hqr (by rw [← h, fin2_sub_self])))
      fotRel := by
        rw [← MidTrack.set_self_eq track sender otId]
        exact hInv.fotRel.of_recv_unchanged hr hPhNe
          ⟨hAux.2.2.2.2.2.1, hAux.1, hAux.2.2.2.2.1, hSB⟩ ⟨rfl, rfl, rfl⟩
          (fun _ _ _ _ _ hab => absurd hPhSelf hab)
      senderSlot := fun s1 hs1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩
          have hS1 := (hInv.senderSlot s1 hs1 ot1 hot1).of_recv_step hr
            ⟨by rw [hAux.1], by rw [hAux.2.1], by rw [hAux.2.2.2.2.1], hSB⟩
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (fun _ _ _ h => by simpa only [hAux.2.2.2.1] using h)
            (fun _ _ _ _ _ _ h => (hOp2 _ (by simp)).trans h)
            (fun _ _ _ h => (hOp2 _ (by simp [dOpenList])).trans h)
            (fun _ _ e0 e1 _ => hOp2 _ finalCheckList_length_ne_one)
          rw [MidTrack.set_self_eq] at hS1
          exact { hS1 with
            annMatch := fun sub h => by simpa only [hOTSelf, hHCom] using hS1.annMatch sub h
            idealSubValid := fun sub h => by
              simpa only [hHCom] using hS1.idealSubValid sub (by simpa only [hOTSelf] using h)
            dataSub := fun d h => by simpa only [hOTSelf] using hS1.dataSub d h
            doneIff := fun sc sl => by simpa only [hOTSelf] using hS1.doneIff sc sl
            delHasSub := by simpa only [hOTSelf] using hS1.delHasSub
            abortedIff := by simpa only [hOTSelf] using hS1.abortedIff
            notBothDoneAborted := by simpa only [hOTSelf] using hS1.notBothDoneAborted
            waitFinalMatch := fun d sc e0 e1 hph => by
              obtain ⟨a, b, c, _, d2⟩ := hS1.waitFinalMatch d sc e0 e1 hph
              exact ⟨a, b, c, fun hC => absurd hC hr,
                fun hNC => by simpa only [hOTSelf, hHCom] using d2 hNC⟩
            corruptRecvNoEarlySub := fun hC => absurd hC hr
            honestEOpenDom := fun hNC s0 d0 br sl hsl v hv => by
              simpa only [hOTSelf] using hS1.honestEOpenDom hNC s0 d0 br sl hsl v hv }
        · exact (hInv.senderSlot s1 hs1 ot1 hot1).of_other_open
            (by rw [hAux.1]) (by rw [hAux.2.1]) (by rw [hAux.2.2.2.1]) (by rw [hAux.2.2.2.2.1])
            (fun _ _ _ => by rw [hAux.2.2.2.2.2.1]) (hOTNe s1 ot1 (not_and_or.mp hEq)) rfl
            (fun _ _ => by rw [hHCom]) (fun _ _ => by rw [hHCom])
            (fun _ _ => by rw [hBitsEq]) (hOpR s1 ot1 (not_and_or.mp hEq)) (hOpS s1 ot1)
            (fun _ _ _ _ h => by simpa only [hAux.2.2.2.2.2.2] using h)
            (fun hC hPast => corruptRecv_uSlot_isSome hInv hs1 hC hot1 hPast)
      recvSlot := fun s1 hr1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩
          exact
            { annMatch := fun sub h => by
                simpa only [hOTSelf, hHCom] using
                  hR0.annMatch sub (by simpa only [hAux.2.2.1] using h)
              idealSubValid := fun sub h => by
                simpa only [hHCom] using hR0.idealSubValid sub (by simpa only [hOTSelf] using h)
              idleIff := by
                rw [hPhSelf, hAux.2.2.1]
                simp [hR0.annSome_of_ne_idle hNeIdle]
              dataSub := fun _ h => by simp [hPhSelf, SimRecvPhase.data?] at h
              doneIff := fun _ _ _ => by simp [hPhSelf, hOTSelf, hDelF]
              doneHasOut := fun _ _ _ h => by simp [hPhSelf] at h
              delHasSub := fun h => by simp [hOTSelf, hDelF] at h
              abortedIff := by simp [hPhSelf, hOTSelf]
              notBothDoneAborted := fun h => by simp [hOTSelf, hDelF] at h
              idxBounds := by simp [hPhSelf]
              rCoinSentEq := by simp [hPhSelf, hLe.1]
              rAuditedEq := fun hNC => by simp [hPhSelf, hLe.2.1 hNC]
              rOpenedDeltaEq := by simp [hPhSelf, hLe.2.2]
              rOpenedDEq := by simp [hPhSelf]
              rAlignZero := hR0.rAlignZero
              sentCoinRDom := fun p => by simpa only [hAux.2.2.2.1] using hR0.sentCoinRDom p
              trackDataMatch := fun _ h => by simp [hPhSelf, SimRecvPhase.data?] at h
              noEscapeSend := hR0.noEscapeSend
              afterRotRecv := fun j hj k hk side h => by
                simp only [hPhSelf, SimRecvPhase.stage, ne_eq, not_true_eq_false, and_false,
                  false_or] at h
                simpa only [hSB, hAux.2.2.2.2.2.1] using hR0.afterRotRecv j hj k hk side (Or.inr h)
              recvScratchHasSender := by
                simpa only [hBankSelf, hAux.2.2.2.2.2.1] using hR0.recvScratchHasSender
              afterWaitCoinS := fun hC j hj k hk h => by
                simp only [hPhSelf, SimRecvPhase.stage, ne_eq, not_true_eq_false, and_false,
                  false_or] at h
                simpa only [hSB] using hR0.afterWaitCoinS hC j hj k hk (Or.inr h)
              corruptSendCoinTrack := fun hC p hp => by
                simpa only [sideDisagree, sideConsistent, hSB, hAux.2.2.2.2.2.1] using
                  hR0.corruptSendCoinTrack hC p hp
              sFailedAnyWitness := fun hC hF => by
                simpa only [sideDisagree, hSB, hAux.2.2.2.2.2.1] using hR0.sFailedAnyWitness hC hF
              corruptSendAudPassed := fun _ _ _ h => by simp [hPhSelf] at h
              corruptSendNoFailAfterAudit := fun _ _ h => absurd hPhSelf h
              corruptSenderNoEarlySub := fun _ h => by simp [hPhSelf, SimRecvPhase.stage] at h
              honestPairSync := fun _ _ h => by simp [hPhSelf, SimRecvPhase.data?] at h
              rDeltaOpened := fun p hp => (hOp2 _ (by simp)).trans (hR0.rDeltaOpened p hp)
              rDeltaOpenDom := fun j hj k hk side v hv =>
                hR0.rDeltaOpenDom j hj k hk side v ((hOp2 _ (by simp)).symm.trans hv)
              rDBitOpened := fun _ _ h => by simp [hPhSelf, SimRecvPhase.data?] at h
              rDOpenDom := fun sc hsc v hv =>
                hR0.rDOpenDom sc hsc v ((hOp2 _ (by simp [dOpenList])).symm.trans hv)
              noEarlyFinalOpen := fun sOut sC e0 e1 hlt _ =>
                (hOp2 _ finalCheckList_length_ne_one).trans
                  (hR0.noEarlyFinalOpen sOut sC e0 e1 hlt (Or.inl hNeDone)) }
        · exact (hInv.recvSlot s1 hr1 ot1 hot1).of_other_open
            (hPhNe s1 ot1 (not_and_or.mp hEq)) (by rw [hAux.2.2.1]) (by rw [hAux.1])
            (by rw [hAux.2.2.2.1]) (fun _ _ _ _ => by rw [hAux.2.2.2.2.2.1])
            (hOTNe s1 ot1 (not_and_or.mp hEq)) rfl (fun _ _ => by rw [hHCom])
            (fun _ _ => by rw [hBitsEq]) (hOpS s1 ot1) (hOpR s1 ot1 (not_and_or.mp hEq))
            (fun _ _ _ h => by simpa only [hBitsEq] using h)
      corruptSenderIdle := fun s1 hC ot1 => by
        simpa only [hAux.1, hAux.2.1] using hInv.corruptSenderIdle s1 hC ot1
      corruptRecvIdle := fun s1 hC ot1 => by
        simpa only [hPhNe s1 ot1 (Or.inl fun h => hr (h ▸ hC)), hAux.2.2.1, hAux.2.2.2.1] using
          hInv.corruptRecvIdle s1 hC ot1
      outOfRangeIdle := fun s1 ot1 hge => by
        simpa only [hAux.1, hPhNe s1 ot1 (Or.inr (by omega)), hAux.2.1, hAux.2.2.1,
          hOTNe s1 ot1 (Or.inr (by omega)), hAux.2.2.2.1] using hInv.outOfRangeIdle s1 ot1 hge }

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
  have hBitsMono : ∀ q id, ((sim.simHCom.hcom.bank q).bits id).isSome = true →
      (sim'.simHCom.hcom.bank q).bits id = (sim.simHCom.hcom.bank q).bits id := fun q id hid => by
    by_cases hqr : q = 1 - sender
    · subst hqr
      exact hRBBitsMono id hid
    · have hqs : q = sender := by fin_cases sender <;> fin_cases q <;> simp_all
      rw [hqs, hAux.2.2.2.2.1]
  have hOpS : ∀ q ot1 ids, isSenderList (cap κ) κ ot1 ids →
      (sim'.simHCom.hcom.bank q).opened ids = (sim.simHCom.hcom.bank q).opened ids :=
    fun q ot1 ids hSnd => by
      by_cases hqr : q = 1 - sender
      · subst hqr
        exact hRBOtherS ot1 ids hSnd
      · have hqs : q = sender := by fin_cases sender <;> fin_cases q <;> simp_all
        rw [hqs, hAux.2.2.2.2.1]
  have hOpR : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → ∀ ids, isRecvList (cap κ) κ ot1 ids →
      (sim'.simHCom.hcom.bank (1 - s1)).opened ids =
        (sim.simHCom.hcom.bank (1 - s1)).opened ids := fun s1 ot1 hne ids hRec => by
    by_cases hqr : 1 - s1 = 1 - sender
    · have hsEq : s1 = sender := by rw [← fin2_sub_self s1, hqr, fin2_sub_self]
      subst hsEq
      exact hRBOtherR ot1 (hne.resolve_left (not_not.mpr rfl)) ids hRec
    · have hqs : 1 - s1 = sender := by fin_cases sender <;> fin_cases s1 <;> simp_all
      rw [hqs, hAux.2.2.2.2.1]
  refine
    { otCapEq := hInv.otCapEq
      bankRel := fun q => by
        by_cases hqr : q = 1 - sender
        · subst hqr
          exact hBankR
        · have hqs : q = sender := by fin_cases sender <;> fin_cases q <;> simp_all
          rw [hqs]
          exact (hInv.bankRel sender).congr hAux.2.2.2.2.1 rfl hAux.2.2.2.2.2 rfl
            (congrFun hAux.1 sender)
            (funext fun ot => hPhNe (1 - sender) ot (Or.inl (show 1 - sender ≠ sender by omega)))
      fotRel := hFot
      senderSlot := fun s1 hs1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩
          exact hSOwn hs1
        · exact (hInv.senderSlot s1 hs1 ot1 hot1).of_other_open
            (by rw [hAux.1]) (by rw [hAux.2.1]) (hCRNe s1 ot1 (not_and_or.mp hEq))
            (by rw [hAux.2.2.2.1]) (hFOTNe s1 ot1 (not_and_or.mp hEq)) rfl
            (MidTrack.set_ne track sender s1 otId ot1 tr' (not_and_or.mp hEq))
            (fun _ _ => rfl) (fun _ _ => rfl) (hBitsMono (1 - s1))
            (hOpR s1 ot1 (not_and_or.mp hEq)) (hOpS s1 ot1)
            (fun hC1 _ _ _ h => by
              have hqs : 1 - s1 = sender := by fin_cases sender <;> fin_cases s1 <;> simp_all
              rw [hqs] at h ⊢
              simpa only [hAux.2.2.2.2.2] using h)
            (fun hC1 hPast => corruptRecv_uSlot_isSome hInv hs1 hC1 hot1 hPast)
      recvSlot := fun s1 hr1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩
          exact hRNew
        · exact (hInv.recvSlot s1 hr1 ot1 hot1).of_other_open
            (hPhNe s1 ot1 (not_and_or.mp hEq)) (by rw [hAux.2.2.1]) (by rw [hAux.1])
            (hCRNe s1 ot1 (not_and_or.mp hEq))
            (fun j k side _ => by rw [hFOTNe s1 ot1 (not_and_or.mp hEq) j k side]) rfl
            (MidTrack.set_ne track sender s1 otId ot1 tr' (not_and_or.mp hEq))
            (fun _ _ => rfl) (hBitsMono s1) (hOpS s1 ot1) (hOpR s1 ot1 (not_and_or.mp hEq))
            (fun off hlo hhi hb => by
              by_cases hqr : 1 - s1 = 1 - sender
              · have hsEq : s1 = sender := by rw [← fin2_sub_self s1, hqr, fin2_sub_self]
                subst hsEq
                exact hRBOtherScr ot1 ((not_and_or.mp hEq).resolve_left (not_not.mpr rfl))
                  off hlo hhi hb
              · have hqs : 1 - s1 = sender := by fin_cases sender <;> fin_cases s1 <;> simp_all
                rw [hqs, hAux.2.2.2.2.1] at hb
                simpa only [hqs] using hb)
      corruptSenderIdle := fun s1 hC ot1 => by
        simpa only [hAux.1, hAux.2.1] using hInv.corruptSenderIdle s1 hC ot1
      corruptRecvIdle := fun s1 hC ot1 => by
        have hne : s1 ≠ sender := fun h => hr (h ▸ hC)
        simpa only [hPhNe s1 ot1 (Or.inl hne), hAux.2.2.1, hCRNe s1 ot1 (Or.inl hne)] using
          hInv.corruptRecvIdle s1 hC ot1
      outOfRangeIdle := fun s1 ot1 hge => by
        have hne : ot1 ≠ otId := by omega
        simpa only [hAux.1, hPhNe s1 ot1 (Or.inr hne), hAux.2.1, hAux.2.2.1,
          hCRNe s1 ot1 (Or.inr hne)] using hInv.outOfRangeIdle s1 ot1 hge }

/-- Helper for `FotRel` when `simFOT`, `simSender`, `simABits`, `bank sender`, and sender-side
track fields are unchanged, and `recvBLim κ next = recvBLim κ old` (all phases except
`rotChoose`). -/
private theorem FotRel.of_recv_sameBLim {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {sim sim' : ComOTSimState} {track : MidTrack} {tr' : SlotTrack}
    (hf : FotRel C c oc κ sim track) (hr : (1 - sender) ∉ C)
    (hOldNotAb : sim.simRecv sender otId ≠ .aborted)
    (_hNextNotAb : sim'.simRecv sender otId ≠ .aborted)
    (hBLim : recvBLim κ (sim'.simRecv sender otId) = recvBLim κ (sim.simRecv sender otId))
    (hPhNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → sim'.simRecv s1 ot1 = sim.simRecv s1 ot1)
    (hKeep : sim'.simFOT = sim.simFOT ∧ sim'.simSender = sim.simSender ∧
      sim'.simABits = sim.simABits ∧
      sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender)
    (hTrS : tr'.sOpenedCoin = (track sender otId).sOpenedCoin ∧
      tr'.sCS = (track sender otId).sCS ∧ tr'.sCR = (track sender otId).sCR) :
    FotRel C c oc κ sim' (track.set sender otId tr') :=
  hf.of_recv_unchanged hr hPhNe hKeep hTrS fun sid h2' h1 h2 h3 _ => by
    rw [hBLim]
    simpa only [h2'] using hf.honestRecvInRange sender hr sid h1 h2 h3 (h2'.symm ▸ hOldNotAb)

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
    (fun x hx => by
      unfold otBase
      update_simp)
    (fun x hx => Function.update_of_ne (fun h => by
      subst h
      simp [hnone] at hx) _ _)
    (fun x hx => by
      by_cases hEq : x = otBase c κ otId + off
      · subst hEq
        exact otBase_add_lt hot hoff
      · rw [Function.update_of_ne hEq] at hx
        exact hb.simBitsLt x hx)
    (fun x hge hlt hne => by
      have hDecomp : otBase c κ (slotOTId c κ x) + slotOff c κ x = x := by
        unfold otBase slotOTId slotOff
        have := Nat.div_add_mod (x - c) (comOTStride κ)
        rw [Nat.mul_comm] at this
        omega
      have hOffX : slotOff c κ x < comOTStride κ :=
        Nat.mod_lt _ (by unfold comOTStride; omega)
      have hneX : x ≠ otBase c κ otId + off := fun h => by
        rw [← hDecomp] at h
        exact hne (otBase_add_inj hOffX hoff h).1
      rw [Function.update_of_ne hneX, hSameS, fin2_sub_self, hPhNe _ hne]
      exact ⟨rfl, rfl⟩)
    (fun x _ _ _ hDecomp exp hexp => by
      rw [fin2_sub_self] at hexp ⊢
      have hOffX : slotOff c κ x < comOTStride κ :=
        Nat.mod_lt _ (by unfold comOTStride; omega)
      obtain ⟨hOn, hOff⟩ := hSelfOcc (slotOff c κ x) hOffX exp hexp
      by_cases he : slotOff c κ x = off
      · left
        rw [← hDecomp, he, Function.update_self, hOn he]
        rfl
      · right
        have hneX : x ≠ otBase c κ otId + off := fun h => by
          rw [← hDecomp] at h
          exact he (otBase_add_inj hOffX hoff h).2
        rw [Function.update_of_ne hneX]
        exact ⟨rfl, hOff he⟩)

/-- `SlotTrack` equality on all 11 sender-owned fields (preserved across receiver steps). -/
private def sameSenderTrack (t1 t2 : SlotTrack) : Prop :=
  t1.sOpenedCoin = t2.sOpenedCoin ∧ t1.sOpenedAlign = t2.sOpenedAlign ∧
  t1.sOpenedE = t2.sOpenedE ∧ t1.sCS = t2.sCS ∧ t1.sCR = t2.sCR ∧
  t1.sDelta = t2.sDelta ∧ t1.sAlign0 = t2.sAlign0 ∧ t1.sAlign1 = t2.sAlign1 ∧
  t1.sDBit = t2.sDBit ∧ t1.sE0 = t2.sE0 ∧ t1.sE1 = t2.sE1

/-- Shared preservation properties for updating a bank's `opened` table at one non-user receiver
list `l0` (`auditStep`, `stage1Delta`, `stage2Z`, `stage2Circ`, `stage6OpenD`). -/
private theorem openUpdate_meta {c κ otId : ℕ} {op : List ℕ → Option Bool} {l0 : List ℕ} {v : Bool}
    (hGe : ∃ x ∈ l0, c ≤ x)
    (hRng : ∀ x ∈ l0, x < c ∨
      (otBase c κ otId + 5 * numPairs κ ≤ x ∧ x < otBase c κ otId + comOTStride κ)) :
    (∀ l, l.all (· < c) = true → Function.update op l0 (some v) l = op l) ∧
    (∀ l, (op l).isSome = true → (Function.update op l0 (some v) l).isSome = true) ∧
    (∀ ot' ≠ otId, ∀ ids, isRecvList c κ ot' ids → Function.update op l0 (some v) ids = op ids) ∧
    (∀ ot', ∀ ids, isSenderList c κ ot' ids → Function.update op l0 (some v) ids = op ids) :=
  ⟨fun l hl => by
     have hne := allUser_ne_of_exists_ge hl hGe
     update_simp,
   fun l hl => by
     by_cases h1 : l = l0
     · subst h1
       simp
     · update_simp using hl,
   fun _ hne _ hRec => by
     have hne' := isRecvList_ne_of_range hRng hRec hne.symm
     update_simp,
   fun _ _ hSnd => by
     have hne' := isSenderList_ne_of_recvRange hRng hSnd
     update_simp⟩

private theorem openUpdate_meta_recvWindow {c κ otId : ℕ} {op : List ℕ → Option Bool}
    {l0 : List ℕ} {v : Bool} (hMem : ∃ x, x ∈ l0)
    (hRng : ∀ x ∈ l0, otBase c κ otId + 5 * numPairs κ ≤ x ∧ x < otBase c κ otId + comOTStride κ) :
    (∀ l, l.all (· < c) = true → Function.update op l0 (some v) l = op l) ∧
    (∀ l, (op l).isSome = true → (Function.update op l0 (some v) l).isSome = true) ∧
    (∀ ot' ≠ otId, ∀ ids, isRecvList c κ ot' ids → Function.update op l0 (some v) ids = op ids) ∧
    (∀ ot', ∀ ids, isSenderList c κ ot' ids → Function.update op l0 (some v) ids = op ids) :=
  openUpdate_meta (let ⟨x, hx⟩ := hMem; ⟨x, hx, by
    have := (hRng x hx).1
    unfold otBase at this
    omega⟩) (fun x hx => Or.inr (hRng x hx))

/-- Shared helper for `BankRel` on honest `r = 1 - sender ∉ C` when committing one scratch slot
`otBase c κ otId + off` inside `otId` and advancing the corresponding occupancy limit while
preserving the other three limits (`rotChoose`, `rotRecv`, `stage1Init`, `stage2Z`,
`stage2Circ`). -/
private theorem BankRel.of_recv_commit_limits {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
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
    (hOldNotAb : sim.simRecv sender otId ≠ .aborted)
    (hNextNotAb : sim'.simRecv sender otId ≠ .aborted)
    (hOffLo : 5 * numPairs κ ≤ off)
    (hLimB : ∀ off' < 9 * numPairs κ, 5 * numPairs κ ≤ off' → (off' - 5 * numPairs κ) % 2 = 0 →
      (off' = off → (off' - 5 * numPairs κ) / 2 < recvBLim κ (sim'.simRecv sender otId)) ∧
      (off' ≠ off → ((off' - 5 * numPairs κ) / 2 < recvBLim κ (sim'.simRecv sender otId) ↔
        (off' - 5 * numPairs κ) / 2 < recvBLim κ (sim.simRecv sender otId))))
    (hLimY : ∀ off' < 9 * numPairs κ, 5 * numPairs κ ≤ off' → (off' - 5 * numPairs κ) % 2 ≠ 0 →
      (off' = off → (off' - 5 * numPairs κ) / 2 < recvYLim κ (sim'.simRecv sender otId)) ∧
      (off' ≠ off → ((off' - 5 * numPairs κ) / 2 < recvYLim κ (sim'.simRecv sender otId) ↔
        (off' - 5 * numPairs κ) / 2 < recvYLim κ (sim.simRecv sender otId))))
    (hLimU : (9 * numPairs κ = off → recvULim (sim'.simRecv sender otId) = true) ∧
      (9 * numPairs κ ≠ off →
        recvULim (sim'.simRecv sender otId) = recvULim (sim.simRecv sender otId)))
    (hLimW : ∀ off' < comOTStride κ, 9 * numPairs κ < off' →
      (off' = off → off' - (9 * numPairs κ + 1) < recvWireLim κ (sim'.simRecv sender otId)) ∧
      (off' ≠ off → (off' - (9 * numPairs κ + 1) < recvWireLim κ (sim'.simRecv sender otId) ↔
        off' - (9 * numPairs κ + 1) < recvWireLim κ (sim.simRecv sender otId)))) :
    BankRel C c oc κ (1 - sender) sim' ideal := by
  refine hb.of_recv_commit_single hr hot hoff hnone hBEq hAnd hSameS hPhNe fun off' hlt exp hexp =>
    by
    rw [hSameS] at hexp
    have hNew := scratchOcc_recv_ne_aborted κ (sim.simSender (1 - sender) otId)
      (sim'.simRecv sender otId) hNextNotAb off'
    have hOld := scratchOcc_recv_ne_aborted κ (sim.simSender (1 - sender) otId)
      (sim.simRecv sender otId) hOldNotAb off'
    by_cases h5 : off' < 5 * numPairs κ
    · exact ⟨fun h => by omega, fun _ => by rw [hOld.1 h5, ← hNew.1 h5]; exact hexp⟩
    · by_cases h9 : off' < 9 * numPairs κ
      · by_cases hm : (off' - 5 * numPairs κ) % 2 = 0
        · rw [hNew.2.1 (by omega) h9 hm, Option.some.injEq] at hexp
          obtain ⟨hEq, hNe⟩ := hLimB off' h9 (by omega) hm
          refine ⟨fun h => by rw [← hexp, decide_eq_true_iff]; exact hEq h, fun h => ?_⟩
          rw [hOld.2.1 (by omega) h9 hm, ← hexp]
          exact congrArg some (Bool.decide_congr (hNe h).symm)
        · rw [hNew.2.2.1 (by omega) h9 hm, Option.some.injEq] at hexp
          obtain ⟨hEq, hNe⟩ := hLimY off' h9 (by omega) hm
          refine ⟨fun h => by rw [← hexp, decide_eq_true_iff]; exact hEq h, fun h => ?_⟩
          rw [hOld.2.2.1 (by omega) h9 hm, ← hexp]
          exact congrArg some (Bool.decide_congr (hNe h).symm)
      · by_cases hu : off' = 9 * numPairs κ
        · rw [hNew.2.2.2.1 hu, Option.some.injEq] at hexp
          refine ⟨fun h => by rw [← hexp]; exact hLimU.1 (hu ▸ h), fun h => ?_⟩
          rw [hOld.2.2.2.1 hu, ← hLimU.2 (hu ▸ h), hexp]
        · rw [hNew.2.2.2.2 (by omega), Option.some.injEq] at hexp
          obtain ⟨hEq, hNe⟩ := hLimW off' hlt (by omega)
          refine ⟨fun h => by rw [← hexp, decide_eq_true_iff]; exact hEq h, fun h => ?_⟩
          rw [hOld.2.2.2.2 (by omega), ← hexp]
          exact congrArg some (Bool.decide_congr (hNe h).symm)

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
  refine hb.of_recv_commit_limits hr hot hOff (hSlotEq ▸ hNone)
    (by simp [ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank, hSlotEq])
    rfl rfl (fun ot' hne => setRecv_ne _ sender sender otId ot' next (Or.inr hne))
    hOldNotAb (by simpa [ComOTSimState.setRecv] using hNextNotAb) (by omega)
    (fun _ h9 _ _ => ⟨fun h => by omega, fun _ => by simp [ComOTSimState.setRecv, hLims.1]⟩)
    (fun _ h9 _ _ => ⟨fun h => by omega, fun _ => by simp [ComOTSimState.setRecv, hLims.2.1]⟩)
    ⟨fun h => by omega, fun _ => by simp [ComOTSimState.setRecv, hLims.2.2.1]⟩
    (fun off' _ hgt => by
      simp only [ComOTSimState.setRecv, Function.update_self, hLims.2.2.2.1, hLims.2.2.2.2]
      exact ⟨fun h => by omega, fun h => by constructor <;> intro h1 <;> omega⟩)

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
  · subst hotEq
    have hNew := scratchOcc_recv_ne_aborted κ (sim.simSender (1 - sender) ot)
      (sim'.simRecv sender ot) hNextNotAb off
    have hOld := scratchOcc_recv_ne_aborted κ (sim.simSender (1 - sender) ot)
      (sim.simRecv sender ot) hOldNotAb off
    by_cases h5 : off < 5 * numPairs κ
    · exact (hNew.1 h5).trans (hOld.1 h5).symm
    · by_cases h9 : off < 9 * numPairs κ
      · by_cases hm : (off - 5 * numPairs κ) % 2 = 0
        · rw [hNew.2.1 (by omega) h9 hm, hOld.2.1 (by omega) h9 hm, hLims.1]
        · rw [hNew.2.2.1 (by omega) h9 hm, hOld.2.2.1 (by omega) h9 hm, hLims.2.1]
      · by_cases hu : off = 9 * numPairs κ
        · rw [hNew.2.2.2.1 hu, hOld.2.2.2.1 hu, hLims.2.2.1]
        · rw [hNew.2.2.2.2 (by omega), hOld.2.2.2.2 (by omega), hLims.2.2.2]
  · rw [hPhNe sender ot (Or.inr hotEq)]

/-- Combined `GoodInv` frame for non-committing honest-receiver steps (`waitCoinS`, `coinSend`,
`auditStep`, `stage1Delta`, `stage6OpenD`) where occupancy limits, `simFOT`, `andSlots`, and
`bank sender` are unchanged and `bank (1 - sender)` updates only non-user openings. -/
private theorem goodInv_recv_open_frame {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim sim' : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {tr' : SlotTrack}
    (hOldNotAb : sim.simRecv sender otId ≠ .aborted)
    (hNextNotAb : sim'.simRecv sender otId ≠ .aborted)
    (hLims : recvBLim κ (sim'.simRecv sender otId) = recvBLim κ (sim.simRecv sender otId) ∧
      recvYLim κ (sim'.simRecv sender otId) = recvYLim κ (sim.simRecv sender otId) ∧
      recvULim (sim'.simRecv sender otId) = recvULim (sim.simRecv sender otId) ∧
      recvWireLim κ (sim'.simRecv sender otId) = recvWireLim κ (sim.simRecv sender otId))
    (hAux : sim'.simSender = sim.simSender ∧ sim'.simSenderAnn = sim.simSenderAnn ∧
      sim'.simRecvAnn = sim.simRecvAnn ∧ sim'.simABits = sim.simABits ∧
      sim'.simFOT = sim.simFOT ∧
      sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender ∧
      sim'.simHCom.andSlots = sim.simHCom.andSlots)
    (hPhNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → sim'.simRecv s1 ot1 = sim.simRecv s1 ot1)
    (hCRNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId →
      sim'.simSentCoinR s1 ot1 = sim.simSentCoinR s1 ot1)
    (hTrS : sameSenderTrack tr' (track sender otId))
    (hCRSelf : ∀ p < numPairs κ, ∀ v,
      sim.simSentCoinR sender otId p = some v → sim'.simSentCoinR sender otId p = some v)
    (hOp : ∃ op', sim'.simHCom.hcom.bank (1 - sender) =
        { sim.simHCom.hcom.bank (1 - sender) with opened := op' } ∧
      (∀ l, l.all (· < cap κ) = true →
        op' l = (sim.simHCom.hcom.bank (1 - sender)).opened l) ∧
      (∀ l, ((sim.simHCom.hcom.bank (1 - sender)).opened l).isSome = true →
        (op' l).isSome = true))
    (hRBOtherR : ∀ ot' ≠ otId, ∀ ids, isRecvList (cap κ) κ ot' ids →
      (sim'.simHCom.hcom.bank (1 - sender)).opened ids =
        (sim.simHCom.hcom.bank (1 - sender)).opened ids)
    (hRBOtherS : ∀ ot', ∀ ids, isSenderList (cap κ) κ ot' ids →
      (sim'.simHCom.hcom.bank (1 - sender)).opened ids =
        (sim.simHCom.hcom.bank (1 - sender)).opened ids)
    (hDelta : ∀ j < majWidth κ, ∀ k < privRep κ, ∀ side v,
      (sim.simHCom.hcom.bank (1 - sender)).opened [bSlot (cap κ) κ otId j k side,
        uSlot (cap κ) κ otId] = some v →
      (sim'.simHCom.hcom.bank (1 - sender)).opened [bSlot (cap κ) κ otId j k side,
        uSlot (cap κ) κ otId] = some v)
    (hD : ∀ sc < cap κ, ∀ v,
      (sim.simHCom.hcom.bank (1 - sender)).opened (dOpenList (cap κ) κ otId sc) = some v →
      (sim'.simHCom.hcom.bank (1 - sender)).opened (dOpenList (cap κ) κ otId sc) = some v)
    (hFin : ∀ sOut sC e0 e1, sOut < cap κ →
      (sim'.simHCom.hcom.bank (1 - sender)).opened (finalCheckList (cap κ) κ otId sOut sC e0 e1) =
        (sim.simHCom.hcom.bank (1 - sender)).opened (finalCheckList (cap κ) κ otId sOut sC e0 e1))
    (hRNew : RecvSlotInv C (cap κ) (otCap κ) κ sender otId sim' ideal
      (track.set sender otId tr')) :
    GoodInv C cap otCap κ sim' ideal (track.set sender otId tr') := by
  rcases hOp with ⟨op', hBankSelf, hOpU, hOpE⟩
  exact goodInv_recv_frame hInv hr hot (tr' := tr')
    ⟨hAux.1, hAux.2.1, hAux.2.2.1, hAux.2.2.2.1, hAux.2.2.2.2.2.1,
      by rw [hAux.2.2.2.2.2.2]⟩
    hPhNe hCRNe (fun _ _ _ _ _ _ => by rw [hAux.2.2.2.2.1])
    (fun _ _ => by rw [hBankSelf]) (fun _ _ _ _ _ h => by simpa only [hBankSelf] using h)
    hRBOtherR hRBOtherS
    ((hInv.bankRel (1 - sender)).of_recv_openStep hr hOldNotAb hNextNotAb hLims hPhNe
      ⟨hAux.1, hAux.2.2.2.2.2.2⟩ ⟨op', hBankSelf, hOpU, hOpE⟩)
    (hInv.fotRel.of_recv_sameBLim hr hOldNotAb hNextNotAb hLims.1 hPhNe
      ⟨hAux.2.2.2.2.1, hAux.1, hAux.2.2.2.1, hAux.2.2.2.2.2.1⟩
      ⟨hTrS.1, hTrS.2.2.2.1, hTrS.2.2.2.2.1⟩)
    (fun hs => (hInv.senderSlot sender hs otId hot).of_recv_step hr
      ⟨by rw [hAux.1], by rw [hAux.2.1], by rw [hAux.2.2.2.1], hAux.2.2.2.2.2.1⟩ hTrS
      hCRSelf hDelta hD hFin)
    hRNew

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
    { annMatch := fun sub h => by
        rw [hAux.2.1] at h
        exact hR0.annMatch sub h
      idealSubValid := hR0.idealSubValid
      idleIff := by
        rw [hPh', hAux.2.1]
        simp only [hNextNe.1, false_iff]
        exact hR0.annSome_of_ne_idle hOldNe.1
      dataSub := fun d1 hd1 => by
        rw [hPh', hNextData, Option.some.injEq] at hd1
        subst hd1
        have hSub := hR0.dataSub d hOldData
        rwa [hSubEq.1, hSubEq.2]
      doneIff := fun s0 s1 sl => by
        rw [hPh']
        simp [hNextNe.2.2 s0 s1 sl, hR0.notDelivered_of_ne_done hOldNe.2.2]
      doneHasOut := fun s0 s1 sl h => by
        rw [hPh'] at h
        exact absurd h (hNextNe.2.2 s0 s1 sl)
      delHasSub := hR0.delHasSub
      abortedIff := by
        rw [hPh']
        simp [hNextNe.2.1, hR0.notAborted_of_ne_aborted hOldNe.2.1]
      notBothDoneAborted := hR0.notBothDoneAborted
      idxBounds := by
        rw [hPh']
        cases next <;> exact hIdx
      rCoinSentEq := by
        dsimp only
        rw [hPh', hTrSelf]
        cases next <;> exact hCoinEq
      rAuditedEq := fun hNC => by
        dsimp only
        rw [hPh', hTrSelf]
        cases next <;> exact hAudEq hNC
      rOpenedDeltaEq := by
        dsimp only
        rw [hPh', hTrSelf]
        cases next <;> exact hDelEq
      rOpenedDEq := by
        dsimp only
        rw [hPh', hTrSelf]
        cases next <;> exact hDEq
      rAlignZero := by simpa only [hTrSelf] using hAl0
      sentCoinRDom := fun p => by simpa only [hTrSelf] using hCRDom p
      trackDataMatch := fun d1 hd1 => by
        rw [hPh', hNextData, Option.some.injEq] at hd1
        subst hd1
        dsimp only
        rw [hPh', hTrSelf]
        exact ⟨hData.1, fun hC p hp => by rw [hAux.2.2.1]; exact hData.2.1 hC p hp,
          fun p hp => hData.2.2.1 p (by cases next <;> exact hp), hData.2.2.2.1, hAl0.1, hAl0.2,
          fun j hj1 hj2 => by rw [hAux.2.2.1]; exact hData.2.2.2.2.1 j hj1 (by cases next <;>
            exact hj2),
          hData.2.2.2.2.2⟩
      noEscapeSend := fun hC => by simpa only [hTrSelf] using hNoEsc hC
      afterRotRecv := fun j hj k hk side h => by
        rw [hPh', hTrSelf] at h
        rw [hAux.2.2.1, hAux.2.2.2]
        exact hAfterRot j hj k hk side (by cases next <;> exact h)
      recvScratchHasSender :=
        ⟨fun j hj k hk side hy => by rw [hAux.2.2.2]; exact hScrHasS.1 j hj k hk side hy,
         fun hex j hj k hk side => by rw [hAux.2.2.2]; exact hScrHasS.2 hex j hj k hk side⟩
      afterWaitCoinS := fun hC j hj k hk h => by
        rw [hPh', hTrSelf] at h
        rw [hAux.2.2.1]
        exact hAfterCS hC j hj k hk (by cases next <;> exact h)
      corruptSendCoinTrack := fun hC p hp => by
        rw [hTrSelf] at hp ⊢
        dsimp only [sideConsistent]
        simp only [hSideEq]
        exact hCorTrack hC p hp
      sFailedAnyWitness := fun hC hF => by
        rw [hTrSelf] at hF ⊢
        dsimp only
        simp only [hSideEq]
        exact hSFail hC hF
      corruptSendAudPassed := fun hC p hp h => by
        rw [hPh'] at h
        rw [hTrSelf]
        dsimp only
        simp only [hSideEq]
        exact hAudPass hC p hp (by cases next <;> exact h)
      corruptSendNoFailAfterAudit := fun hC hSt hAb => by
        rw [hPh'] at hSt hAb
        rw [hTrSelf]
        exact hNoFail hC hSt hAb
      corruptSenderNoEarlySub := fun hC hSt => by
        rw [hPh'] at hSt
        exact hNoEarlySub hC hSt
      honestPairSync := fun hNC d1 hd1 p hp => by
        rw [hPh', hNextData, Option.some.injEq] at hd1
        subst hd1
        rw [hPh'] at hp
        dsimp only
        rw [hTrSelf, hAux.1]
        exact hPairSync hNC p (by cases next <;> exact hp)
      rDeltaOpened := fun p hp => by
        rw [hTrSelf] at hp ⊢
        exact hRDelta p hp
      rDeltaOpenDom := fun j hj k hk side v hv =>
        by simpa only [hTrSelf] using hRDeltaDom j hj k hk side v hv
      rDBitOpened := fun hD d1 hd1 => by
        rw [hPh', hNextData, Option.some.injEq] at hd1
        subst hd1
        rw [hTrSelf] at hD ⊢
        exact hRDBit hD
      rDOpenDom := fun sc hsc v hv => by simpa only [hTrSelf] using hRDOpenDom sc hsc v hv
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

/-- Shared `RecvSlotInv` step builder for pre-audit phases (`rotChoose`, `rotRecv`, `waitCoinS`,
`coinSend`) where `bank (1 - sender).opened` is unchanged, `next.stage ≤ 5`, and audit/delta/align/d
fields remain at their initial values. -/
private theorem RecvSlotInv.of_preAudit_step {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {sim sim' : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hR0 : RecvSlotInv C c oc κ sender otId sim ideal track)
    {d d' : SimRecvData} {next : SimRecvPhase} {tr' : SlotTrack}
    (hOldData : (sim.simRecv sender otId).data? = some d)
    (hOldStage5 : (sim.simRecv sender otId).stage ≤ 5)
    (hPh' : sim'.simRecv sender otId = next) (hNextData : next.data? = some d')
    (hNextPre : next.stage ≤ 4 ∨ next = .auditStep d' 0)
    (hAux : sim'.simSender = sim.simSender ∧ sim'.simRecvAnn = sim.simRecvAnn ∧
      sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender ∧
      (∀ j k side, ((sim'.simFOT sender ⟨otId, j, k, side⟩).getD {}).senderMsgs =
        ((sim.simFOT sender ⟨otId, j, k, side⟩).getD {}).senderMsgs))
    (hOpEq : (sim'.simHCom.hcom.bank (1 - sender)).opened =
      (sim.simHCom.hcom.bank (1 - sender)).opened)
    (hSubEq : d'.slotC = d.slotC ∧ d'.slotOut = d.slotOut)
    (hTr0 : (sender ∉ C → tr'.rAudited = 0) ∧ tr'.rOpenedDelta = 0 ∧ tr'.rOpenedD = false ∧
      tr'.rAlign0 0 = false ∧ tr'.rAlign1 0 = false)
    (hIdx : recvIdxOk κ next) (hCoinEq : recvCoinSentCond κ tr' next)
    (hCRDom : ∀ p, (sim'.simSentCoinR sender otId p).isSome = decide (p < tr'.rCoinSent))
    (hCRData : (∀ p < tr'.rCoinSent, sim'.simSentCoinR sender otId p = some (d'.cRBits p)) ∧
      (sender ∈ C → ∀ p < tr'.rCoinSent, tr'.rAudSide p =
        (((sim.simHCom.hcom.bank sender).bits
          (cSSlot c κ otId (p / privRep κ) (p % privRep κ))).getD false ^^ d'.cRBits p) ∧
        tr'.rAudB p = d'.audBBits p))
    (hNoEsc : sender ∈ C → escapeSend κ tr' = false)
    (hAfterRot : ∀ j < majWidth κ, ∀ k < privRep κ, ∀ side,
      recvAfterRotCond κ j k side tr' next →
      ((sim.simHCom.hcom.bank sender).bits (a0Slot c κ otId j k side)).isSome = true ∧
      ((sim.simHCom.hcom.bank sender).bits (a1Slot c κ otId j k side)).isSome = true ∧
      ((sim.simFOT sender ⟨otId, j, k, side⟩).getD {}).senderMsgs.isSome = true)
    (hScrHasS : (∀ j < majWidth κ, ∀ k < privRep κ, ∀ side,
        ((sim'.simHCom.hcom.bank (1 - sender)).bits (ySlot c κ otId j k side)).isSome = true →
        ((sim.simFOT sender ⟨otId, j, k, side⟩).getD {}).senderMsgs.isSome = true) ∧
      ((∃ off, 9 * numPairs κ < off ∧ off < comOTStride κ ∧
        ((sim'.simHCom.hcom.bank (1 - sender)).bits (otBase c κ otId + off)).isSome = true) →
        ∀ j < majWidth κ, ∀ k < privRep κ, ∀ side,
          ((sim.simFOT sender ⟨otId, j, k, side⟩).getD {}).senderMsgs.isSome = true))
    (hAfterCS : sender ∈ C → ∀ j < majWidth κ, ∀ k < privRep κ,
      recvAfterWaitCSCond κ j k tr' next →
      ((sim.simHCom.hcom.bank sender).bits (cSSlot c κ otId j k)).isSome = true)
    (hCorTrack : sender ∈ C → ∀ pIdx < tr'.rCoinSent, let (j, k) := decodePair κ pIdx
      let aud := tr'.rAudSide pIdx; let surv := !aud
      (tr'.sFailedAny = false → sideDisagree sim c κ sender otId j k aud (tr'.rAudB pIdx) = false) ∧
      (tr'.sBadBlock j = false → sideConsistent sim c κ sender otId j k surv = true))
    (hSFail : sender ∈ C → tr'.sFailedAny = true → ∃ pIdx < tr'.rCoinSent,
      let (j, k) := decodePair κ pIdx
      sideDisagree sim c κ sender otId j k (tr'.rAudSide pIdx) (tr'.rAudB pIdx) = true) :
    RecvSlotInv C c oc κ sender otId sim' ideal (track.set sender otId tr') := by
  have hOldProps : (sim.simRecv sender otId).stage ≤ 11 ∧
      (∀ s0 s1 sl, sim.simRecv sender otId ≠ .done s0 s1 sl) ∧
      (track sender otId).rOpenedDelta = 0 ∧ (track sender otId).rOpenedD = false := by
    have hDel := hR0.rOpenedDeltaEq
    have hD := hR0.rOpenedDEq
    cases h0 : sim.simRecv sender otId <;>
      simp only [h0, SimRecvPhase.stage] at hOldStage5 hDel hD ⊢ <;>
      first | omega | exact ⟨by omega, fun _ _ _ => by simp, hDel, hD⟩
  have hNextProps : (sender ∉ C → recvAuditedCond κ tr' next) ∧ recvOpenedDeltaCond κ tr' next ∧
      recvOpenedDCond tr' next ∧ (∀ p, ¬recvAudSideCond κ p next) ∧
      (∀ j, ¬recvAlignCond κ j next) ∧ next ≠ .stage6Finish d' ∧
      (∀ p, ¬recvAudPassCond p next) ∧ ¬(6 ≤ next.stage) := by
    rcases hNextPre with hSt4 | rfl
    · cases h1 : next <;>
        simp only [h1, SimRecvPhase.stage, SimRecvPhase.data?, recvAuditedCond,
          recvOpenedDeltaCond, recvOpenedDCond, recvAudSideCond, recvAlignCond, recvAudPassCond,
          hTr0.2.1, hTr0.2.2.1] at hSt4 hNextData ⊢ <;>
        first
        | exact (Option.some_ne_none _ hNextData.symm).elim
        | omega
        | exact ⟨fun hNC => hTr0.1 hNC, trivial, trivial, fun _ => by omega, fun _ => by omega,
            by simp, fun _ => by omega, by omega⟩
    · exact ⟨fun hNC => hTr0.1 hNC, by simp [recvOpenedDeltaCond, hTr0.2.1],
        by simp [recvOpenedDCond, hTr0.2.2.1], fun _ => by simp [recvAudSideCond],
        fun _ => by simp [recvAlignCond, SimRecvPhase.stage], by simp,
        fun _ => by simp [recvAudPassCond], by simp [SimRecvPhase.stage]⟩
  exact hR0.of_step hOldData hPh' hNextData hAux hSubEq
    hIdx hCoinEq hNextProps.1 hNextProps.2.1 hNextProps.2.2.1
    ⟨hTr0.2.2.2.1, hTr0.2.2.2.2⟩ hCRDom
    ⟨hCRData.1, hCRData.2, fun p h => absurd h (hNextProps.2.2.2.1 p),
      fun _ h => by omega, fun j _ h => absurd h (hNextProps.2.2.2.2.1 j),
      fun h => absurd h hNextProps.2.2.2.2.2.1⟩
    hNoEsc hAfterRot hScrHasS hAfterCS hCorTrack hSFail
    (fun _ p _ h => absurd h (hNextProps.2.2.2.2.2.2.1 p))
    (fun _ h => absurd h hNextProps.2.2.2.2.2.2.2)
    (fun hC _ => hR0.corruptSenderNoEarlySub hC hOldProps.1)
    (fun _ p h => absurd h (hNextProps.2.2.2.1 p))
    (fun _ h => by omega)
    (fun j hj k hk side v hv => by
      rw [hOpEq] at hv
      have h1 := (hR0.rDeltaOpenDom j hj k hk side v hv).1
      omega)
    (fun h => by rw [hTr0.2.2.1] at h; cases h)
    (fun sc hsc v hv => by
      rw [hOpEq] at hv
      have h1 := (hR0.rDOpenDom sc hsc v hv).1
      rw [hOldProps.2.2.2] at h1
      cases h1)
    (fun sOut sC e0 e1 hlt => by
      rw [hOpEq]
      exact hR0.noEarlyFinalOpen sOut sC e0 e1 hlt (Or.inl hOldProps.2.1))

/-- Shared `RecvSlotInv` step builder for post-audit phases (`stage1Init`, `stage1Delta`,
`stage2Z`, `stage2Circ`) where `sim.simRecv sender otId` is already at stage `≥ 6` (non-aborted)
with `rOpenedD = false`, `simSentCoinR`/`simFOT` unchanged, and coin/audit track fields kept. -/
private theorem RecvSlotInv.of_postAudit_step {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {sim sim' : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hR0 : RecvSlotInv C c oc κ sender otId sim ideal track)
    {d d' : SimRecvData} {next : SimRecvPhase} {tr' : SlotTrack}
    (hOldData : (sim.simRecv sender otId).data? = some d)
    (hOldStage6 : 6 ≤ (sim.simRecv sender otId).stage)
    (hOldNeAb : sim.simRecv sender otId ≠ .aborted)
    (hOldD0 : (track sender otId).rOpenedD = false)
    (hPh' : sim'.simRecv sender otId = next) (hNextData : next.data? = some d')
    (hNextRange : 6 ≤ next.stage ∧ next.stage ≤ 10)
    (hAux : sim'.simSender = sim.simSender ∧ sim'.simRecvAnn = sim.simRecvAnn ∧
      sim'.simSentCoinR sender otId = sim.simSentCoinR sender otId ∧
      sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender ∧
      (∀ j k side, ((sim'.simFOT sender ⟨otId, j, k, side⟩).getD {}).senderMsgs =
        ((sim.simFOT sender ⟨otId, j, k, side⟩).getD {}).senderMsgs))
    (hSameD : d'.slotC = d.slotC ∧ d'.slotOut = d.slotOut ∧
      d'.cSBits = d.cSBits ∧ d'.cRBits = d.cRBits ∧ d'.audBBits = d.audBBits)
    (hSameTr : tr'.rCoinSent = (track sender otId).rCoinSent ∧
      tr'.rAudited = (track sender otId).rAudited ∧
      tr'.rOpenedD = false ∧
      tr'.rAudSide = (track sender otId).rAudSide ∧ tr'.rAudB = (track sender otId).rAudB ∧
      tr'.sFailedAny = (track sender otId).sFailedAny ∧
      tr'.sBadBlock = (track sender otId).sBadBlock ∧
      tr'.sOpenedCoin = (track sender otId).sOpenedCoin ∧
      tr'.sCS = (track sender otId).sCS ∧ tr'.sCR = (track sender otId).sCR)
    (hIdx : recvIdxOk κ next) (hDelEq : recvOpenedDeltaCond κ tr' next)
    (hAl0 : tr'.rAlign0 0 = false ∧ tr'.rAlign1 0 = false)
    (hDeltaData : ∀ p < tr'.rOpenedDelta, d'.deltaBits p = tr'.rDelta p)
    (hAlignData : ∀ j, 1 ≤ j → recvAlignCond κ j next →
      (sim.simHCom.hcom.bank sender).opened (alignList c κ otId (survSide κ d'.cSBits d'.cRBits)
        (fun j' k' => d'.deltaBits (pairIdx κ j' k')) false j) = some (tr'.rAlign0 j) ∧
      (sim.simHCom.hcom.bank sender).opened (alignList c κ otId (survSide κ d'.cSBits d'.cRBits)
        (fun j' k' => d'.deltaBits (pairIdx κ j' k')) true j) = some (tr'.rAlign1 j))
    (hRDelta : ∀ p < tr'.rOpenedDelta, let (j, k) := decodePair κ p
      (sim'.simHCom.hcom.bank (1 - sender)).opened [bSlot c κ otId j k !(tr'.rAudSide p),
        uSlot c κ otId] = some (tr'.rDelta p))
    (hRDeltaDom : ∀ j < majWidth κ, ∀ k < privRep κ, ∀ side v,
      (sim'.simHCom.hcom.bank (1 - sender)).opened [bSlot c κ otId j k side, uSlot c κ otId] =
        some v →
      pairIdx κ j k < tr'.rOpenedDelta ∧ side = !(tr'.rAudSide (pairIdx κ j k)) ∧
        v = tr'.rDelta (pairIdx κ j k))
    (hRDOpenEq : ∀ sc < c, (sim'.simHCom.hcom.bank (1 - sender)).opened (dOpenList c κ otId sc) =
      (sim.simHCom.hcom.bank (1 - sender)).opened (dOpenList c κ otId sc))
    (hNoFinEq : ∀ sOut sC e0 e1, sOut < c →
      (sim'.simHCom.hcom.bank (1 - sender)).opened (finalCheckList c κ otId sOut sC e0 e1) =
      (sim.simHCom.hcom.bank (1 - sender)).opened (finalCheckList c κ otId sOut sC e0 e1)) :
    RecvSlotInv C c oc κ sender otId sim' ideal (track.set sender otId tr') := by
  have hT0 := hR0.trackDataMatch d hOldData
  have hOldProps : (track sender otId).rCoinSent = numPairs κ ∧
      (sender ∉ C → (track sender otId).rAudited = numPairs κ) ∧
      (∀ s0 s1 sl, sim.simRecv sender otId ≠ .done s0 s1 sl) ∧
      (∀ j < majWidth κ, ∀ k < privRep κ, ∀ side,
        ((sim.simHCom.hcom.bank sender).bits (a0Slot c κ otId j k side)).isSome = true ∧
        ((sim.simHCom.hcom.bank sender).bits (a1Slot c κ otId j k side)).isSome = true ∧
        ((sim.simFOT sender ⟨otId, j, k, side⟩).getD {}).senderMsgs.isSome = true) ∧
      (∀ p < numPairs κ, (track sender otId).rAudSide p = (d.cSBits p ^^ d.cRBits p)) := by
    have h1 := hR0.rCoinSentEq
    have h2 := hR0.rAuditedEq
    cases h0 : sim.simRecv sender otId <;>
      simp only [h0, SimRecvPhase.data?, SimRecvPhase.stage]
        at hOldData hOldStage6 hOldNeAb h1 h2 ⊢ <;>
      first
      | exact (Option.some_ne_none _ hOldData.symm).elim
      | omega
      | exact ⟨h1, fun hNC => h2 hNC, fun _ _ _ => by simp,
          fun j hj k hk side => hR0.afterRotRecv j hj k hk side
            (Or.inl (by simp [h0, SimRecvPhase.stage])),
          fun p hp => hT0.2.2.1 p (by simp [h0, SimRecvPhase.stage, hp])⟩
  have hNextProps : recvCoinSentCond κ tr' next ∧ (sender ∉ C → recvAuditedCond κ tr' next) ∧
      recvOpenedDCond tr' next ∧ (∀ p, recvAudSideCond κ p next → p < numPairs κ) ∧
      next ≠ .stage6Finish d' := by
    cases h1 : next <;>
      simp only [h1, SimRecvPhase.stage, recvCoinSentCond, recvAuditedCond, recvOpenedDCond,
        recvAudSideCond, hSameTr.1, hSameTr.2.1, hSameTr.2.2.1, hOldProps.1]
        at hNextRange hNextData ⊢ <;>
      first
      | exact (Option.some_ne_none _ hNextData.symm).elim
      | omega
      | exact ⟨by simp, fun hNC => hOldProps.2.1 hNC, by simp, fun _ hp => hp.2, by simp⟩
  have hPA := hR0.postAudit_carry (d := d) (d' := d') (next := next) (tr' := tr')
    hOldData hOldStage6 hOldNeAb ⟨hSameD.2.2.1, hSameD.2.2.2.1⟩
    ⟨hSameTr.1, hSameTr.2.2.2.1, hSameTr.2.2.2.2.1, hSameTr.2.2.2.2.2.1, hSameTr.2.2.2.2.2.2.1,
      hSameTr.2.2.2.2.2.2.2.1, hSameTr.2.2.2.2.2.2.2.2.1, hSameTr.2.2.2.2.2.2.2.2.2⟩
    hNextProps.2.2.2.1
  exact hR0.of_step hOldData hPh' hNextData
    ⟨hAux.1, hAux.2.1, hAux.2.2.2.1, hAux.2.2.2.2⟩ ⟨hSameD.1, hSameD.2.1⟩
    hIdx hNextProps.1 hNextProps.2.1 hDelEq hNextProps.2.2.1 hAl0
    (fun p => by simpa only [hAux.2.2.1, hSameTr.1] using hR0.sentCoinRDom p)
    ⟨fun p hp => by
        simpa only [hAux.2.2.1, hSameD.2.2.2.1, hSameTr.1] using hT0.1 p (hSameTr.1 ▸ hp),
      fun hC p hp => by
        simpa only [hSameTr.2.2.2.1, hSameTr.2.2.2.2.1, hSameD.2.2.2.1, hSameD.2.2.2.2] using
          hT0.2.1 hC p (hSameTr.1 ▸ hp),
      fun p hp => by
        simpa only [hSameTr.2.2.2.1, hSameD.2.2.1, hSameD.2.2.2.1] using
          hOldProps.2.2.2.2 p (hNextProps.2.2.2.1 p hp),
      hDeltaData, hAlignData, fun h => absurd h hNextProps.2.2.2.2⟩
    (fun hC => by
      have hEsc : escapeSend κ tr' = escapeSend κ (track sender otId) := by
        simp only [escapeSend, sBadCount, hSameTr.2.2.2.2.2.1, hSameTr.2.2.2.2.2.2.1]
        rfl
      exact hEsc ▸ hR0.noEscapeSend hC)
    (fun j hj k hk side _ => hOldProps.2.2.2.1 j hj k hk side)
    ⟨fun j hj k hk side _ => (hOldProps.2.2.2.1 j hj k hk side).2.2,
     fun _ j hj k hk side => (hOldProps.2.2.2.1 j hj k hk side).2.2⟩
    hPA.1 hPA.2.1 hPA.2.2.1 hPA.2.2.2.1 hPA.2.2.2.2.1 hPA.2.2.2.2.2.1 hPA.2.2.2.2.2.2
    hRDelta hRDeltaDom
    (fun h => by rw [hSameTr.2.2.1] at h; cases h)
    (fun sc hsc v hv => by
      rw [hRDOpenEq sc hsc] at hv
      have h1 := (hR0.rDOpenDom sc hsc v hv).1
      rw [hOldD0] at h1
      cases h1)
    (fun sOut sC e0 e1 hlt => by
      rw [hNoFinEq sOut sC e0 e1 hlt]
      exact hR0.noEarlyFinalOpen sOut sC e0 e1 hlt (Or.inl hOldProps.2.2.1))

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
  have hidx2 : idx < 2 * numPairs κ := hidx
  have hdec := decodeRot_lt hidx
  have hRotEq : rotIdx κ rc.block rc.idx rc.side = idx := rotIdx_decodeRot κ idx
  have hOff : 5 * numPairs κ + 2 * idx < comOTStride κ := by
    unfold comOTStride
    omega
  have hbEq : bSlot (cap κ) κ otId rc.block rc.idx rc.side =
      otBase (cap κ) κ otId + (5 * numPairs κ + 2 * idx) := by
    unfold bSlot
    rw [hRotEq]
    omega
  have hNextProps : next ≠ .aborted ∧ next.data? = some d ∧
      (next.stage ≤ 4 ∨ next = .auditStep d 0) ∧ recvIdxOk κ next ∧ recvBLim κ next = idx + 1 ∧
      recvYLim κ next = 0 ∧ recvULim next = false ∧ recvWireLim κ next = 0 := by
    dsimp only [next]
    split_ifs with hlt
    · exact ⟨by simp, rfl, Or.inl (by simp [SimRecvPhase.stage]), hlt, rfl, rfl, rfl, rfl⟩
    · have hPos : 0 < numRots κ := Nat.mul_pos (by decide) (numPairs_pos κ)
      exact ⟨by simp, rfl, Or.inl (by simp [SimRecvPhase.stage]), hPos,
        show numRots κ = idx + 1 by omega, rfl, rfl, rfl⟩
  have hbNone : (sim.simHCom.hcom.bank (1 - sender)).bits
      (bSlot (cap κ) κ otId rc.block rc.idx rc.side) = none := by
    rw [hbEq]
    apply (hInv.bankRel (1 - sender)).scratch_bit_none hr hot hOff
    rw [fin2_sub_self, hph]
    have hOcc := scratchOcc_recv_ne_aborted κ (sim.simSender (1 - sender) otId)
      (.rotChoose d idx) (by simp) (5 * numPairs κ + 2 * idx)
    rw [hOcc.2.1 (by omega) (by omega) (by omega)]
    simp [recvBLim]
  have hRecv' : sim'.simRecv sender otId = next := by simp [sim', ComOTSimState.setRecv]
  have hBankR : BankRel C (cap κ) (otCap κ) κ (1 - sender) sim' ideal := by
    refine (hInv.bankRel (1 - sender)).of_recv_commit_limits hr hot hOff (hbEq ▸ hbNone)
      (by simp [sim', s2, s1, ComOTSimState.setRecv, ComOTSimState.setFOT, ComOTSimState.commitSlot,
        ComOTSimState.setBank, hbEq]) rfl rfl
      (fun ot' hne => setRecv_ne s2 sender sender otId ot' next (Or.inr hne))
      (by simp [hph]) (hRecv' ▸ hNextProps.1) (by omega)
      (fun off' _ hlo hm => by
        rw [hRecv', hNextProps.2.2.2.2.1, hph]
        dsimp only [recvBLim]
        exact ⟨fun h => by omega, fun h => by constructor <;> intro h1 <;> omega⟩)
      (fun _ _ _ hm => by
        rw [hRecv', hNextProps.2.2.2.2.2.1, hph]
        dsimp only [recvYLim]
        exact ⟨fun h => by omega, fun _ => Iff.rfl⟩)
      ⟨fun h => by omega, fun _ => by
        rw [hRecv', hNextProps.2.2.2.2.2.2.1, hph]
        rfl⟩
      (fun _ _ _ => by
        rw [hRecv', hNextProps.2.2.2.2.2.2.2, hph]
        dsimp only [recvWireLim]
        exact ⟨fun h => by omega, fun _ => Iff.rfl⟩)
  have hRcNone : st0.receiverChoice = none := by
    have hOld := (hInv.fotRel.honestRecvInRange sender hr sid hot hdec.1 hdec.2
      (by dsimp only [sid]; simp [hph])).1
    simp only [sid, hph, recvBLim, hRotEq, lt_self_iff_false, decide_false] at hOld
    cases h : st0.receiverChoice with
    | none => rfl
    | some _ =>
      dsimp only [st0, s1, ComOTSimState.commitSlot, ComOTSimState.setBank, sid] at h
      rw [h] at hOld
      cases hOld
  have hDelF : st0.delivered = false := by
    cases hd : st0.delivered with
    | false => rfl
    | true =>
      have h2 := (hInv.fotRel.delHasBoth sender sid hd).2
      exact absurd hRcNone (by
        simpa [st0, s1, ComOTSimState.commitSlot, ComOTSimState.setBank] using
          Option.isSome_iff_ne_none.mp h2)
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
            Option.getD_some, hSt1]
          exact hS
        · rw [show sim'.simFOT d' sid' = sim.simFOT d' sid' from
            setFOT_ne s1 sender d' sid sid' st1 (not_and_or.mp hEq)]
          exact hS)
      (fun d' hd' sid' h1 h2 h3 hab => by
        by_cases hEq : d' = sender ∧ sid'.otId = otId
        · rcases hEq with ⟨rfl, h2'⟩
          by_cases hSid : sid' = sid
          · subst hSid
            have hotSid : sid.otId = otId := rfl
            simp only [sim', s2, ComOTSimState.setRecv, ComOTSimState.setFOT, hotSid,
              Function.update_self, Option.getD_some, hSt1, Option.isSome_some,
              hNextProps.2.2.2.2.1]
            exact ⟨by simp [sid, hRotEq], fun _ => trivial⟩
          · rw [show sim'.simFOT d' sid' = sim.simFOT d' sid' from
              setFOT_ne s1 d' d' sid sid' st1 (Or.inr hSid)]
            have hOld := hInv.fotRel.honestRecvInRange d' hd' sid' h1 h2 h3 (by simp [h2', hph])
            rw [h2', hph] at hOld
            dsimp only [recvBLim] at hOld
            have hneRot : rotIdx κ sid'.block sid'.idx sid'.side ≠ idx := fun hEqR => hSid (by
              have hd := congrArg (decodeRot κ) hEqR
              rw [decodeRot_rotIdx h3] at hd
              cases sid' with
              | mk o b i s =>
                simp only [sid, rc, ComOTSid.mk.injEq] at h2' ⊢
                exact ⟨h2', congrArg RotCoord.block hd, congrArg RotCoord.idx hd,
                  congrArg RotCoord.side hd⟩)
            simp only [sim', ComOTSimState.setRecv, h2', Function.update_self, hNextProps.2.2.2.2.1]
            exact ⟨hOld.1.trans (Bool.decide_congr (by constructor <;> intro h <;> omega)),
              fun hlt' => hOld.2 (by omega)⟩
        · rw [show sim'.simFOT d' sid' = sim.simFOT d' sid' from
            setFOT_ne s1 sender d' sid sid' st1 (Or.imp id (fun h heq =>
              h (heq ▸ rfl)) (not_and_or.mp hEq))]
          rw [setRecv_ne s2 sender d' otId sid'.otId next (not_and_or.mp hEq)] at hab ⊢
          exact hInv.fotRel.honestRecvInRange d' hd' sid' h1 h2 h3 hab)
      (fun d' hd' ot' hot' j' hj' k' hk' side' β hSome => by
        rcases hInv.fotRel.simABitsKnown d' hd' ot' hot' j' hj' k' hk' side' β hSome with
          ⟨hC', hSM', hRC⟩ | ⟨h2, h3⟩
        · have hF : sim'.simFOT d' ⟨ot', j', k', side'⟩ = sim.simFOT d' ⟨ot', j', k', side'⟩ :=
            setFOT_ne s1 sender d' sid _ st1 (Or.inl fun h => hr (h ▸ hC'))
          exact Or.inl ⟨hC', by simpa only [hF] using hSM', by simpa only [hF] using hRC⟩
        · exact Or.inr ⟨h2, h3.imp id fun ⟨hC', hSide, hβ⟩ => ⟨hC', hSide, by
            simp [sim', s2, s1, ComOTSimState.setRecv, ComOTSimState.setFOT,
              ComOTSimState.commitSlot, ComOTSimState.setBank,
              Function.update_of_ne (show 1 - d' ≠ 1 - sender from fun h => hr (h ▸ hC')), hβ]⟩⟩)
  obtain ⟨hSB, hBitsSelf, hOpEq⟩ :
      sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender ∧
      ((s2.setRecv sender otId next).simHCom.hcom.bank (1 - sender)).bits =
        Function.update (sim.simHCom.hcom.bank (1 - sender)).bits
          (bSlot (cap κ) κ otId rc.block rc.idx rc.side) (some false) ∧
      ((s2.setRecv sender otId next).simHCom.hcom.bank (1 - sender)).opened =
        (sim.simHCom.hcom.bank (1 - sender)).opened := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [sim', s2, s1, ComOTSimState.setRecv, ComOTSimState.setFOT, ComOTSimState.commitSlot,
        ComOTSimState.setBank, Function.update_of_ne (show sender ≠ 1 - sender by omega)]
  rw [← MidTrack.set_self_eq track sender otId]
  refine goodInv_recv_frame hInv hr hot (tr' := track sender otId)
    ⟨rfl, rfl, rfl, rfl, hSB, rfl⟩
    (fun s' ot' hne => setRecv_ne s2 sender s' otId ot' next hne)
    (fun _ _ _ => rfl)
    (fun s' ot' hne j k side => setFOT_ne s1 sender s' sid ⟨ot', j, k, side⟩ st1
      (hne.imp id fun ho hEq => ho (congrArg ComOTSid.otId hEq)))
    (fun id hid => by
      rw [hBitsSelf]
      exact Function.update_of_ne (fun h => by simp [h, hbNone] at hid) _ _)
    (fun ot' hne off _ hhi hb => by
      rw [hBitsSelf] at hb
      have hneSlot : otBase (cap κ) κ ot' + off ≠ bSlot (cap κ) κ otId rc.block rc.idx rc.side :=
        fun hEq => hne (otBase_add_inj hhi hOff (hbEq ▸ hEq)).1
      rwa [Function.update_of_ne hneSlot] at hb)
    (fun _ _ _ _ => by rw [hOpEq]) (fun _ _ _ => by rw [hOpEq]) hBankR
    ((MidTrack.set_self_eq track sender otId).symm ▸ hFot)
    (fun hs => (hInv.senderSlot sender hs otId hot).of_recv_step hr ⟨rfl, rfl, rfl, hSB⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => by simpa only [hOpEq] using h)
      (fun _ _ _ h => by simpa only [hOpEq] using h) (fun _ _ _ _ _ => by rw [hOpEq])) ?_
  have hCoin0 : (track sender otId).rCoinSent = 0 := by simpa [hph] using hR0.rCoinSentEq
  have hT0 := hR0.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  refine hR0.of_preAudit_step (d := d) (d' := d) (next := next) (tr' := track sender otId)
    (by simp [hph, SimRecvPhase.data?]) (by simp [hph, SimRecvPhase.stage])
    hRecv' hNextProps.2.1 hNextProps.2.2.1
    ⟨rfl, rfl, hSB, fun j k side => by
      by_cases hEq : (⟨otId, j, k, side⟩ : ComOTSid) = sid
      · rw [hEq]
        simp [s2, s1, ComOTSimState.setRecv, ComOTSimState.setFOT,
          ComOTSimState.commitSlot, ComOTSimState.setBank, hSt1, st0]
      · rw [show sim'.simFOT sender ⟨otId, j, k, side⟩ = sim.simFOT sender ⟨otId, j, k, side⟩ from
          setFOT_ne s1 sender sender sid _ st1 (Or.inr hEq)]⟩
    hOpEq ⟨rfl, rfl⟩
    ⟨fun hNC => by simpa [hph] using hR0.rAuditedEq hNC, by simpa [hph] using hR0.rOpenedDeltaEq,
      by simpa [hph] using hR0.rOpenedDEq, hR0.rAlignZero.1, hR0.rAlignZero.2⟩
    hNextProps.2.2.2.1 (by dsimp only [next]; split_ifs <;> exact hCoin0)
    hR0.sentCoinRDom ⟨hT0.1, hT0.2.1⟩ hR0.noEscapeSend
    (fun _ _ _ _ _ h => by
      dsimp only [next] at h
      split_ifs at h <;> simp [recvAfterRotCond, SimRecvPhase.stage, hCoin0] at h)
    ⟨fun j hj k hk side hy => by
      have hneYB :
          ySlot (cap κ) κ otId j k side ≠ bSlot (cap κ) κ otId rc.block rc.idx rc.side := by
        unfold ySlot bSlot
        omega
      rw [hBitsSelf, Function.update_of_ne hneYB] at hy
      exact hR0.recvScratchHasSender.1 j hj k hk side hy,
     fun ⟨off, hlo, hhi, hb⟩ => by
      have hneB : otBase (cap κ) κ otId + off ≠ bSlot (cap κ) κ otId rc.block rc.idx rc.side := by
        rw [hbEq]
        omega
      rw [hBitsSelf, Function.update_of_ne hneB] at hb
      exact hR0.recvScratchHasSender.2 ⟨off, hlo, hhi, hb⟩⟩
    (fun _ _ _ _ _ h => by
      dsimp only [next] at h
      split_ifs at h <;> simp [recvAfterWaitCSCond, SimRecvPhase.stage, hCoin0] at h)
    hR0.corruptSendCoinTrack hR0.sFailedAnyWitness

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
    unfold numRots at hidx
    unfold comOTStride
    omega
  have hyEq : ySlot (cap κ) κ otId rc.block rc.idx rc.side =
      otBase (cap κ) κ otId + (5 * numPairs κ + 2 * idx + 1) := by
    unfold ySlot
    rw [hRotEq]
    omega
  have hNextProps : next ≠ .aborted ∧ next.data? = some d ∧
      (next.stage ≤ 4 ∨ next = .auditStep d 0) ∧ recvIdxOk κ next ∧ recvBLim κ next = numRots κ ∧
      recvYLim κ next = idx + 1 ∧ recvULim next = false ∧ recvWireLim κ next = 0 := by
    dsimp only [next]
    split_ifs with hlt
    · exact ⟨by simp, rfl, Or.inl (by simp [SimRecvPhase.stage]), hlt, rfl, rfl, rfl, rfl⟩
    · exact ⟨by simp, rfl, Or.inl (by simp [SimRecvPhase.stage]), numPairs_pos κ,
        rfl, by simp only [recvYLim]; omega, rfl, rfl⟩
  have hyNone : (sim.simHCom.hcom.bank (1 - sender)).bits
      (ySlot (cap κ) κ otId rc.block rc.idx rc.side) = none := by
    rw [hyEq]
    apply (hInv.bankRel (1 - sender)).scratch_bit_none hr hot hOff
    rw [fin2_sub_self, hph]
    have hOcc := scratchOcc_recv_ne_aborted κ (sim.simSender (1 - sender) otId)
      (.rotRecv d idx) (by simp) (5 * numPairs κ + 2 * idx + 1)
    rw [hOcc.2.2.1 (by omega) (by unfold numRots at hidx; omega) (by omega)]
    simp [recvYLim, show (5 * numPairs κ + 2 * idx + 1 - 5 * numPairs κ) / 2 = idx by omega]
  have hRecv' : sim'.simRecv sender otId = next := by simp [sim', ComOTSimState.setRecv]
  have hBankR : BankRel C (cap κ) (otCap κ) κ (1 - sender) sim' ideal := by
    refine (hInv.bankRel (1 - sender)).of_recv_commit_limits hr hot hOff (hyEq ▸ hyNone)
      (by simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.commitSlot,
        ComOTSimState.setBank, hyEq]) rfl rfl
      (fun ot' hne => setRecv_ne s1 sender sender otId ot' next (Or.inr hne))
      (by simp [hph]) (hRecv' ▸ hNextProps.1) (by omega)
      (fun _ _ _ hm => by
        rw [hRecv', hNextProps.2.2.2.2.1, hph]
        dsimp only [recvBLim]
        exact ⟨fun h => by omega, fun _ => Iff.rfl⟩)
      (fun off' _ hlo hm => by
        rw [hRecv', hNextProps.2.2.2.2.2.1, hph]
        dsimp only [recvYLim]
        exact ⟨fun h => by omega, fun h => by constructor <;> intro h1 <;> omega⟩)
      ⟨fun h => by unfold numRots at hidx; omega, fun _ => by
        rw [hRecv', hNextProps.2.2.2.2.2.2.1, hph]
        rfl⟩
      (fun _ _ _ => by
        rw [hRecv', hNextProps.2.2.2.2.2.2.2, hph]
        dsimp only [recvWireLim]
        exact ⟨fun h => by unfold numRots at hidx; omega, fun _ => Iff.rfl⟩)
  have hCoin0 : (track sender otId).rCoinSent = 0 := by simpa [hph] using hR0.rCoinSentEq
  have hT0 := hR0.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  have hSB : sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender := by
    simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank,
      Function.update_of_ne (show sender ≠ 1 - sender by omega)]
  have hOpEq : ((s1.setRecv sender otId next).simHCom.hcom.bank (1 - sender)).opened =
      (sim.simHCom.hcom.bank (1 - sender)).opened := by
    simp [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank]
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
        rw [hyEq]
        intro hEq
        exact hne (otBase_add_inj hhi hOff hEq).1
      rwa [Function.update_of_ne hneSlot] at hb)
    (fun _ _ _ _ => by rw [hOpEq]) (fun _ _ _ => by rw [hOpEq]) hBankR
    (hInv.fotRel.of_recv_sameBLim hr (by simp [hph])
      (by simpa [ComOTSimState.setRecv] using hNextProps.1)
      (by simpa [ComOTSimState.setRecv, hph, recvBLim] using hNextProps.2.2.2.2.1)
      (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' next hne)
      ⟨rfl, rfl, rfl, hSB⟩ ⟨rfl, rfl, rfl⟩)
    (fun hs => (hInv.senderSlot sender hs otId hot).of_recv_step hr ⟨rfl, rfl, rfl, hSB⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => by simpa only [hOpEq] using h)
      (fun _ _ _ h => by simpa only [hOpEq] using h) (fun _ _ _ _ _ => by rw [hOpEq])) ?_
  refine hR0.of_preAudit_step (d := d) (d' := d) (next := next) (tr' := track sender otId)
    (by simp [hph, SimRecvPhase.data?]) (by simp [hph, SimRecvPhase.stage])
    (by simp [ComOTSimState.setRecv]) hNextProps.2.1 hNextProps.2.2.1
    ⟨rfl, rfl, hSB, fun _ _ _ => rfl⟩ hOpEq ⟨rfl, rfl⟩
    ⟨fun hNC => by simpa [hph] using hR0.rAuditedEq hNC, by simpa [hph] using hR0.rOpenedDeltaEq,
      by simpa [hph] using hR0.rOpenedDEq, hR0.rAlignZero.1, hR0.rAlignZero.2⟩
    hNextProps.2.2.2.1 (by dsimp only [next]; split_ifs <;> exact hCoin0)
    hR0.sentCoinRDom ⟨hT0.1, hT0.2.1⟩ hR0.noEscapeSend
    (fun j hj k hk side h => by
      have hlt' : rotIdx κ j k side < idx + 1 := by
        have hltR := rotIdx_lt hj hk side
        dsimp only [next] at h
        split_ifs at h with hlt <;>
          simp only [recvAfterRotCond, SimRecvPhase.stage, hCoin0] at h <;> omega
      by_cases hEq : rotIdx κ j k side = idx
      · have hdecEq := congrArg (decodeRot κ) hEq
        rw [decodeRot_rotIdx hk] at hdecEq
        have hjE : j = rc.block := congrArg RotCoord.block hdecEq
        have hkE : k = rc.idx := congrArg RotCoord.idx hdecEq
        have hsE : side = rc.side := congrArg RotCoord.side hdecEq
        subst hjE hkE hsE
        exact ⟨(hInv.bankRel sender).comDelBits _ hDelA0,
          (hInv.bankRel sender).comDelBits _ hDelA1, hSM⟩
      · exact hR0.afterRotRecv j hj k hk side (Or.inl (by simp [hph]; omega)))
    ⟨fun j hj k hk side hy => by
      simp only [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot,
        ComOTSimState.setBank, Function.update_self] at hy
      by_cases hEq : ySlot (cap κ) κ otId j k side = ySlot (cap κ) κ otId rc.block rc.idx rc.side
      · have hrEq : rotIdx κ j k side = rotIdx κ rc.block rc.idx rc.side := by
          unfold ySlot at hEq
          omega
        have hdecEq := congrArg (decodeRot κ) hrEq
        rw [decodeRot_rotIdx hk, hRotEq] at hdecEq
        have hjE : j = rc.block := congrArg RotCoord.block hdecEq
        have hkE : k = rc.idx := congrArg RotCoord.idx hdecEq
        have hsE : side = rc.side := congrArg RotCoord.side hdecEq
        subst hjE hkE hsE
        exact hSM
      · rw [Function.update_of_ne hEq] at hy
        exact hR0.recvScratchHasSender.1 j hj k hk side hy,
     fun ⟨off, hlo, hhi, hb⟩ => by
      simp only [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot,
        ComOTSimState.setBank, Function.update_self] at hb
      have hne : otBase (cap κ) κ otId + off ≠ ySlot (cap κ) κ otId rc.block rc.idx rc.side := by
        rw [hyEq]
        unfold numRots at hidx
        omega
      rw [Function.update_of_ne hne] at hb
      exact hR0.recvScratchHasSender.2 ⟨off, hlo, hhi, hb⟩⟩
    (fun _ _ _ _ _ h => by
      dsimp only [next] at h
      split_ifs at h <;> simp [recvAfterWaitCSCond, SimRecvPhase.stage, hCoin0] at h)
    hR0.corruptSendCoinTrack hR0.sFailedAnyWitness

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
  have hT0 := hR0.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  have hNextProps : next ≠ .aborted ∧ next.data? = some d ∧
      (next.stage ≤ 4 ∨ next = .auditStep d 0) ∧
      recvIdxOk κ next ∧ recvCoinSentCond κ (track sender otId) next ∧
      (recvBLim κ next = recvBLim κ (sim.simRecv sender otId) ∧
        recvYLim κ next = recvYLim κ (sim.simRecv sender otId) ∧
        recvULim next = recvULim (sim.simRecv sender otId) ∧
        recvWireLim κ next = recvWireLim κ (sim.simRecv sender otId)) := by
    dsimp only [next]
    split_ifs with hlt <;>
      exact ⟨by simp, rfl, Or.inl (by simp [SimRecvPhase.stage]),
        by first | exact hlt | exact numPairs_pos κ, hCoin0,
        by simp [hph, recvBLim, recvYLim, recvULim, recvWireLim]⟩
  rw [← MidTrack.set_self_eq track sender otId]
  refine goodInv_recv_open_frame hInv hr hot (tr' := track sender otId) (by simp [hph])
    (by simpa [ComOTSimState.setRecv] using hNextProps.1)
    (by simpa [ComOTSimState.setRecv] using hNextProps.2.2.2.2.2)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun s' ot' hne => setRecv_ne sim sender s' otId ot' next hne) (fun _ _ _ => rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ _ h => h)
    ⟨(sim.simHCom.hcom.bank (1 - sender)).opened, rfl, fun _ _ => rfl, fun _ h => h⟩
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ _ _ => rfl) ?_
  refine hR0.of_preAudit_step (d := d) (d' := d) (next := next) (tr' := track sender otId)
    (by simp [hph, SimRecvPhase.data?]) (by simp [hph, SimRecvPhase.stage])
    (by simp [ComOTSimState.setRecv]) hNextProps.2.1 hNextProps.2.2.1
    ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩ rfl ⟨rfl, rfl⟩
    ⟨fun hNC => by simpa [hph] using hR0.rAuditedEq hNC, by simpa [hph] using hR0.rOpenedDeltaEq,
      by simpa [hph] using hR0.rOpenedDEq, hR0.rAlignZero.1, hR0.rAlignZero.2⟩
    hNextProps.2.2.2.1 hNextProps.2.2.2.2.1 hR0.sentCoinRDom ⟨hT0.1, hT0.2.1⟩ hR0.noEscapeSend
    (fun j hj k hk side _ => hR0.afterRotRecv j hj k hk side (Or.inl (by simp [hph,
      SimRecvPhase.stage])))
    hR0.recvScratchHasSender
    (fun hC j hj k hk h => by
      have hlt' : pairIdx κ j k < idx + 1 := by
        have hp := pairIdx_lt hj hk
        dsimp only [next] at h
        split_ifs at h with hlt <;>
          simp only [recvAfterWaitCSCond, SimRecvPhase.stage, hCoin0] at h <;> omega
      by_cases hEq : pairIdx κ j k = idx
      · have hdecEq := congrArg (decodePair κ) hEq
        rw [decodePair_pairIdx hk] at hdecEq
        have hjE : j = (decodePair κ idx).1 := congrArg Prod.fst hdecEq
        have hkE : k = (decodePair κ idx).2 := congrArg Prod.snd hdecEq
        subst hjE hkE
        exact (hInv.bankRel sender).comDelBits _ hDelCS
      · exact hR0.afterWaitCoinS hC j hj k hk (Or.inl (by simp [hph]; omega)))
    hR0.corruptSendCoinTrack hR0.sFailedAnyWitness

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
    dsimp only [tr', updateTrackRecvStep]
    rw [hph]
    have hCR : sim'.simSentCoinR sender otId idx = some cR := by
      simp [sim', ComOTSimState.setRecv, ComOTSimState.setCoinR]
    have hRecv' : sim'.simRecv sender otId = next := by
      simp [sim', ComOTSimState.setRecv]
    dsimp only
    rw [hCR, hRecv']
    dsimp only [next]
    by_cases hlt : idx + 1 < numPairs κ <;> simp only [hlt, ↓reduceIte] <;>
      by_cases hsC : sender ∈ C <;> simp [hsC, d']
  have hTrCoin : tr'.rCoinSent = idx + 1 := by
    rw [hTrDef]
    split_ifs <;> rfl
  have hTrKeep : sameSenderTrack tr' (track sender otId) := by
    rw [hTrDef]
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hTrR : tr'.rAudited = (track sender otId).rAudited ∧ tr'.rOpenedDelta = 0 ∧
      tr'.rOpenedD = false ∧ tr'.rAlign0 0 = false ∧ tr'.rAlign1 0 = false := by
    rw [hTrDef]
    split_ifs <;> exact ⟨rfl, hDel0, hD0, hR0.rAlignZero.1, hR0.rAlignZero.2⟩
  have hNextProps : next ≠ .aborted ∧ next.data? = some d' ∧
      (next.stage ≤ 4 ∨ next = .auditStep d' 0) ∧
      recvIdxOk κ next ∧ recvCoinSentCond κ tr' next ∧
      (recvBLim κ next = recvBLim κ (sim.simRecv sender otId) ∧
        recvYLim κ next = recvYLim κ (sim.simRecv sender otId) ∧
        recvULim next = recvULim (sim.simRecv sender otId) ∧
        recvWireLim κ next = recvWireLim κ (sim.simRecv sender otId)) := by
    dsimp only [next]
    split_ifs with hlt
    · exact ⟨by simp, rfl, Or.inl (by simp [SimRecvPhase.stage]), hlt,
        by dsimp only [recvCoinSentCond]; omega,
        by simp [hph, recvBLim, recvYLim, recvULim, recvWireLim]⟩
    · exact ⟨by simp, rfl, Or.inr rfl, numPairs_pos κ,
        by dsimp only [recvCoinSentCond]; omega,
        by simp [hph, recvBLim, recvYLim, recvULim, recvWireLim]⟩
  have hCRNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId →
      sim'.simSentCoinR s1 ot1 = sim.simSentCoinR s1 ot1 := fun s1 ot1 hne => by
    unfold sim' ComOTSimState.setRecv ComOTSimState.setCoinR
    dsimp only
    rcases hne with h | h
    · simp [Function.update_of_ne h]
    · by_cases hs : s1 = sender
      · subst hs
        simp [Function.update_of_ne h]
      · simp [Function.update_of_ne hs]
  refine goodInv_recv_open_frame hInv hr hot (tr' := tr') (by simp [hph])
    (by simpa [sim', ComOTSimState.setRecv] using hNextProps.1)
    (by simpa [sim', ComOTSimState.setRecv] using hNextProps.2.2.2.2.2)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun s' ot' hne => setRecv_ne (sim.setCoinR sender otId idx cR) sender s' otId ot' next hne)
    hCRNe hTrKeep
    (fun p _ v hv => by
      have hlt : p < idx := by
        have hd := hR0.sentCoinRDom p
        rw [hv, hCoin0] at hd
        simpa using hd.symm
      simp [sim', ComOTSimState.setRecv, ComOTSimState.setCoinR,
        Function.update_of_ne (show p ≠ idx by omega), hv])
    ⟨(sim.simHCom.hcom.bank (1 - sender)).opened, rfl, fun _ _ => rfl, fun _ h => h⟩
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ _ _ => rfl) ?_
  refine hR0.of_preAudit_step (d := d) (d' := d') (next := next) (tr' := tr')
    (by simp [hph, SimRecvPhase.data?]) (by simp [hph, SimRecvPhase.stage])
    (by simp [sim', ComOTSimState.setRecv]) hNextProps.2.1 hNextProps.2.2.1
    ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩ rfl ⟨rfl, rfl⟩
    ⟨fun hNC => by rw [hTrR.1]; simpa [hph] using hR0.rAuditedEq hNC, hTrR.2.1, hTrR.2.2.1,
      hTrR.2.2.2.1, hTrR.2.2.2.2⟩
    hNextProps.2.2.2.1 hNextProps.2.2.2.2.1
    (fun p => by
      rw [hTrCoin]
      by_cases hpe : p = idx
      · subst p
        simp [sim', ComOTSimState.setRecv, ComOTSimState.setCoinR]
      · simp only [sim', ComOTSimState.setRecv, ComOTSimState.setCoinR, Function.update_self,
          Function.update_of_ne hpe]
        rw [hR0.sentCoinRDom p, hCoin0]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_iff, decide_eq_true_iff]
        omega)
    ⟨fun p hp => by
      rw [hTrCoin] at hp
      by_cases hpe : p = idx
      · subst p
        simp [sim', ComOTSimState.setRecv, ComOTSimState.setCoinR, d']
      · simp only [sim', ComOTSimState.setRecv, ComOTSimState.setCoinR, Function.update_self,
          Function.update_of_ne hpe, d']
        exact hT0.1 p (by rw [hCoin0]; omega),
     fun hC p hp => by
      rw [hTrCoin] at hp
      rw [hTrDef]
      simp only [hC, ↓reduceIte]
      by_cases hpe : p = idx
      · subst p
        simp [d']
      · simp only [d', Function.update_of_ne hpe]
        exact hT0.2.1 hC p (by rw [hCoin0]; omega)⟩
    hNoEsc
    (fun j hj k hk side _ => hR0.afterRotRecv j hj k hk side (Or.inl (by simp [hph,
      SimRecvPhase.stage])))
    hR0.recvScratchHasSender
    (fun hC j hj k hk _ => hR0.afterWaitCoinS hC j hj k hk (Or.inl (by simp [hph,
      SimRecvPhase.stage])))
    (fun hC p hp => by
      rw [hTrCoin] at hp
      dsimp only
      rw [hTrDef]
      simp only [hC, ↓reduceIte]
      by_cases hpe : p = idx
      · subst p
        refine ⟨fun hNF => by
            simp only [Function.update_self, Bool.or_eq_false_iff] at hNF ⊢
            exact hNF.2,
          fun hNB => by
            simp only [Function.update_self]
            by_contra hBad
            have hnb : (!sideConsistent sim (cap κ) κ sender otId (idx / privRep κ)
                (idx % privRep κ)
                !(((sim.simHCom.hcom.bank sender).bits (cSSlot (cap κ) κ otId (idx / privRep κ)
                  (idx % privRep κ))).getD false ^^ cR)) = true := by
              simpa using Bool.eq_false_iff.mpr hBad
            rw [ite_eq_left hnb, Function.update_self] at hNB
            cases hNB⟩
      · have hOld := hR0.corruptSendCoinTrack hC p (by rw [hCoin0]; omega)
        simp only [Function.update_of_ne hpe]
        refine ⟨fun hNF => hOld.1 (Bool.or_eq_false_iff.mp hNF).1, fun hNB => hOld.2 ?_⟩
        split_ifs at hNB with hBad
        · by_cases hjE : p / privRep κ = idx / privRep κ
          · rw [hjE, Function.update_self] at hNB
            cases hNB
          · rwa [Function.update_of_ne hjE] at hNB
        · exact hNB)
    (fun hC hF => by
      rw [hTrDef] at hF
      simp only [hC, ↓reduceIte, Bool.or_eq_true] at hF
      rcases hF with hOld | hNew
      · obtain ⟨p, hp, hw⟩ := hR0.sFailedAnyWitness hC hOld
        rw [hCoin0] at hp
        refine ⟨p, by rw [hTrCoin]; omega, ?_⟩
        dsimp only
        rw [hTrDef]
        simp only [hC, ↓reduceIte]
        update_simp using hw
      · refine ⟨idx, by rw [hTrCoin]; omega, ?_⟩
        dsimp only
        rw [hTrDef]
        simp only [hC, ↓reduceIte]
        update_simp using hNew)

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
  let op' := Function.update (Function.update (sim.simHCom.hcom.bank (1 - sender)).opened
    [bSlot (cap κ) κ otId j k cBit] (some bAud)) [ySlot (cap κ) κ otId j k cBit] (some yAud)
  have hBankSelf : sim'.simHCom.hcom.bank (1 - sender) =
      { sim.simHCom.hcom.bank (1 - sender) with opened := op' } := by
    simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank, op']
  have hSB : sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender := by
    simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank,
      Function.update_of_ne (show sender ≠ 1 - sender by omega)]
  have hOp2 : ∀ l : List ℕ, l.length ≠ 1 →
      (sim'.simHCom.hcom.bank (1 - sender)).opened l =
        (sim.simHCom.hcom.bank (1 - sender)).opened l := fun l hlen => by
    rw [hBankSelf]
    have hne : ∀ x, l ≠ [x] := fun x h => hlen (h ▸ rfl)
    simp only [op', Function.update_of_ne (hne _)]
  have hM1 := openUpdate_meta_recvWindow (c := cap κ) (κ := κ) (otId := otId)
    (op := (sim.simHCom.hcom.bank (1 - sender)).opened) (l0 := [bSlot (cap κ) κ otId j k cBit])
    (v := bAud) ⟨_, List.mem_singleton_self _⟩
    (fun _ hx => List.mem_singleton.mp hx ▸ bSlot_in_recvWindow hdec.1 hdec.2 cBit)
  have hM2 := openUpdate_meta_recvWindow (c := cap κ) (κ := κ) (otId := otId)
    (op := Function.update (sim.simHCom.hcom.bank (1 - sender)).opened
      [bSlot (cap κ) κ otId j k cBit] (some bAud)) (l0 := [ySlot (cap κ) κ otId j k cBit])
    (v := yAud) ⟨_, List.mem_singleton_self _⟩
    (fun _ hx => List.mem_singleton.mp hx ▸ ySlot_in_recvWindow hdec.1 hdec.2 cBit)
  have hTrDef : tr' =
      if sender ∈ C then track sender otId
      else { track sender otId with
        rAudited := idx + 1
        rAudSide := Function.update (track sender otId).rAudSide idx cBit
        rAudB := Function.update (track sender otId).rAudB idx bAud } := by
    have hbyNe : [ySlot (cap κ) κ otId j k cBit] ≠ [bSlot (cap κ) κ otId j k cBit] := fun h => by
      have h1 := (List.cons.inj h).1
      unfold ySlot bSlot at h1
      omega
    have hOpB : op' [bSlot (cap κ) κ otId j k cBit] = some bAud := by
      simp only [op', Function.update_of_ne hbyNe.symm, Function.update_self]
    dsimp only [tr', updateTrackRecvStep]
    rw [hph, hBankSelf]
    by_cases hs : sender ∈ C
    · simp [hs]
    · simp only [hs, not_false_eq_true, ↓reduceIte, sim', ComOTSimState.setRecv,
        Function.update_self]
      dsimp only [next]
      split_ifs <;> simp [hCSOp, hOpB, cBit, j, k]
  obtain ⟨hTrC, hTrKeep, hTrR⟩ :
      (sender ∈ C → tr' = track sender otId) ∧ sameSenderTrack tr' (track sender otId) ∧
      (tr'.rCoinSent = numPairs κ ∧ tr'.rOpenedDelta = 0 ∧ tr'.rOpenedD = false ∧
        tr'.rAlign0 0 = false ∧ tr'.rAlign1 0 = false) := by
    refine ⟨fun hC => by simp [hTrDef, hC], ?_, ?_⟩ <;>
      (rw [hTrDef]; split_ifs) <;>
      first
      | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | exact ⟨hCoin, hDel0, hD0, hR0.rAlignZero.1, hR0.rAlignZero.2⟩
  have hNextProps : next ≠ .aborted ∧ next.data? = some d' ∧ recvIdxOk κ next ∧
      recvCoinSentCond κ tr' next ∧ (sender ∉ C → recvAuditedCond κ tr' next) ∧
      recvOpenedDeltaCond κ tr' next ∧ recvOpenedDCond tr' next ∧
      (∀ p, recvAudSideCond κ p next → p < idx + 1) ∧
      (∀ j', ¬recvAlignCond κ j' next) ∧ next ≠ .stage6Finish d' ∧
      (∀ p < numPairs κ, recvAudPassCond p next → p < idx + 1) ∧
      (6 ≤ next.stage → ¬(idx + 1 < numPairs κ)) ∧
      (recvBLim κ next = recvBLim κ (sim.simRecv sender otId) ∧
        recvYLim κ next = recvYLim κ (sim.simRecv sender otId) ∧
        recvULim next = recvULim (sim.simRecv sender otId) ∧
        recvWireLim κ next = recvWireLim κ (sim.simRecv sender otId)) := by
    dsimp only [next]
    split_ifs with hlt
    · exact ⟨by simp, rfl, hlt, hTrR.1,
        fun hNC => by simp [recvAuditedCond, hTrDef, hNC], hTrR.2.1, hTrR.2.2.1,
        fun _ hp => hp, fun _ => by simp [recvAlignCond, SimRecvPhase.stage], by simp,
        fun _ _ hp => hp, fun hSt => by simp [SimRecvPhase.stage] at hSt,
        by simp [hph, recvBLim, recvYLim, recvULim, recvWireLim]⟩
    · have hEnd : idx + 1 = numPairs κ := by omega
      exact ⟨by simp, rfl, trivial, hTrR.1,
        fun hNC => by simp [recvAuditedCond, hTrDef, hNC, hEnd],
        hTrR.2.1, hTrR.2.2.1, fun _ hp => hEnd ▸ hp.2,
        fun _ => by simp [recvAlignCond, SimRecvPhase.stage], by simp,
        fun _ hp _ => hEnd ▸ hp, fun _ => hlt,
        by simp [hph, recvBLim, recvYLim, recvULim, recvWireLim]⟩
  have hCorPassIdx : sender ∈ C →
      (track sender otId).rAudSide idx = cBit ∧
      sideDisagree sim (cap κ) κ sender otId j k ((track sender otId).rAudSide idx)
        ((track sender otId).rAudB idx) = false := fun hC => by
    obtain ⟨_, hcx⟩ := (hInv.bankRel sender).corruptOpenedXor hC _ _ hCSOp
    obtain ⟨_, ha0x⟩ := (hInv.bankRel sender).corruptOpenedXor hC _ _ hA0Op
    obtain ⟨_, ha1x⟩ := (hInv.bankRel sender).corruptOpenedXor hC _ _ hA1Op
    simp only [xorBits, List.foldl_cons, List.foldl_nil, Bool.false_xor] at hcx ha0x ha1x
    obtain ⟨hAS, hAB⟩ := hT0.2.1 hC idx (hCoin ▸ hidx)
    have hcBitEq : (track sender otId).rAudSide idx = cBit := by
      dsimp only [cBit, j, k]
      rw [hAS, ← hcx]
    obtain ⟨hbEq, hyEq⟩ := hAudInfo hC
    refine ⟨hcBitEq, ?_⟩
    unfold sideDisagree
    dsimp only [j, k, decodePair] at hyEq ⊢
    rw [hcBitEq, hAB, ← hbEq]
    cases hsm : ((sim.simFOT sender ⟨otId, idx / privRep κ, idx % privRep κ, cBit⟩).getD
        {}).senderMsgs <;>
      (simp only [cBit, hsm] at hyEq
       rw [bne_eq_false_iff_eq]
       cases bAud <;> simp only [↓reduceIte, Bool.false_eq_true, aSlot] at hMatch ⊢ <;>
         first | exact hyEq.symm.trans (hMatch.trans ha0x)
               | exact hyEq.symm.trans (hMatch.trans ha1x))
  refine goodInv_recv_open_frame hInv hr hot (tr' := tr') (by simp [hph])
    (by simpa [sim', ComOTSimState.setRecv] using hNextProps.1)
    (by simpa [sim', ComOTSimState.setRecv] using hNextProps.2.2.2.2.2.2.2.2.2.2.2.2)
    ⟨rfl, rfl, rfl, rfl, rfl, hSB, rfl⟩
    (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' next hne) (fun _ _ _ => rfl) hTrKeep
    (fun _ _ _ h => h)
    ⟨op', hBankSelf, fun l hl => (hM2.1 l hl).trans (hM1.1 l hl),
      fun l hl => hM2.2.1 l (hM1.2.1 l hl)⟩
    (fun ot' hne ids hRec =>
      hBankSelf ▸ (hM2.2.2.1 ot' hne ids hRec).trans (hM1.2.2.1 ot' hne ids hRec))
    (fun ot' ids hSnd => hBankSelf ▸ (hM2.2.2.2 ot' ids hSnd).trans (hM1.2.2.2 ot' ids hSnd))
    (fun _ _ _ _ _ _ h => (hOp2 _ (by simp)).trans h)
    (fun _ _ _ h => (hOp2 _ (by simp [dOpenList])).trans h)
    (fun _ _ e0 e1 _ => hOp2 _ finalCheckList_length_ne_one) ?_
  refine hR0.of_step (d := d) (d' := d') (next := next) (tr' := tr')
    (by simp [hph, SimRecvPhase.data?]) (by simp [sim', ComOTSimState.setRecv]) hNextProps.2.1
    ⟨rfl, rfl, hSB, fun _ _ _ => rfl⟩ ⟨rfl, rfl⟩
    hNextProps.2.2.1 hNextProps.2.2.2.1 hNextProps.2.2.2.2.1
    hNextProps.2.2.2.2.2.1 hNextProps.2.2.2.2.2.2.1 ⟨hTrR.2.2.2.1, hTrR.2.2.2.2⟩
    (fun p => by
      rw [hTrR.1, ← hCoin]
      exact hR0.sentCoinRDom p)
    ⟨fun p hp => hT0.1 p (by simpa only [hTrR.1, ← hCoin] using hp),
     fun hC p hp => by simpa only [hTrC hC] using hT0.2.1 hC p (hTrC hC ▸ hp),
     fun p hp => by
      have hlt : p < idx + 1 := hNextProps.2.2.2.2.2.2.2.1 p hp
      by_cases hpe : p = idx
      · subst p
        simp only [d', Function.update_self]
        exact if hC : sender ∈ C then (hTrC hC).symm ▸ (hCorPassIdx hC).1
          else by simp [hTrDef, hC, cBit]
      · simp only [d', Function.update_of_ne hpe]
        have hAudEq : tr'.rAudSide p = (track sender otId).rAudSide p :=
          if hC : sender ∈ C then by simp [hTrDef, hC]
          else by simp [hTrDef, hC, Function.update_of_ne hpe]
        exact hAudEq.trans (hT0.2.2.1 p (by simp [hph, show p < idx by omega])),
     fun _ h => absurd (hTrR.2.1 ▸ h) (Nat.not_lt_zero _),
     fun j' _ h => absurd h (hNextProps.2.2.2.2.2.2.2.2.1 j'),
     fun h => absurd h hNextProps.2.2.2.2.2.2.2.2.2.1⟩
    (fun hC => hTrC hC ▸ hR0.noEscapeSend hC)
    (fun j' hj' k' hk' side' _ =>
      hR0.afterRotRecv j' hj' k' hk' side' (Or.inl (by simp [hph, SimRecvPhase.stage])))
    (by simpa only [hBankSelf] using hR0.recvScratchHasSender)
    (fun hC j' hj' k' hk' _ =>
      hR0.afterWaitCoinS hC j' hj' k' hk' (Or.inl (by simp [hph, SimRecvPhase.stage])))
    (fun hC p hp => by simpa only [hTrC hC] using hR0.corruptSendCoinTrack hC p (hTrC hC ▸ hp))
    (fun hC hF => by simpa only [hTrC hC] using hR0.sFailedAnyWitness hC (hTrC hC ▸ hF))
    (fun hC p hp hSt => by
      rw [hTrC hC]
      have hlt : p < idx + 1 := hNextProps.2.2.2.2.2.2.2.2.2.2.1 p hp hSt
      exact if hpe : p = idx then hpe ▸ (hCorPassIdx hC).2
        else hR0.corruptSendAudPassed hC p hp (by simp [hph, show p < idx by omega]))
    (fun hC hSt _ => by
      rw [hTrC hC]
      by_contra hF
      obtain ⟨p, hp, hW⟩ := hR0.sFailedAnyWitness hC (Bool.eq_true_of_not_eq_false hF)
      have hEnd := hNextProps.2.2.2.2.2.2.2.2.2.2.2.1 hSt
      have hP : sideDisagree sim (cap κ) κ sender otId (p / privRep κ) (p % privRep κ)
          ((track sender otId).rAudSide p) ((track sender otId).rAudB p) = false :=
        if hpe : p = idx then hpe ▸ (hCorPassIdx hC).2
        else hR0.corruptSendAudPassed hC p (hCoin ▸ hp) (by simp [hph, show p < idx by omega])
      exact Bool.false_ne_true (hP.symm.trans hW))
    (fun hC _ => hR0.corruptSenderNoEarlySub hC (by simp [hph, SimRecvPhase.stage]))
    (fun hNC p hp => by
      have hlt : p < idx + 1 := hNextProps.2.2.2.2.2.2.2.1 p hp
      rw [hTrKeep.1, hTrKeep.2.2.2.1, hTrKeep.2.2.2.2.1]
      by_cases hpe : p = idx
      · subst p
        simp only [d', Function.update_self]
        have hS0 := hInv.senderSlot sender hNC otId hot
        obtain ⟨hltS, hcsEq⟩ := hS0.honestCSOpenDom idx hidx cSVal hCSOp
        refine ⟨hltS, hcsEq, fun dS hdS hSt5 => ?_⟩
        have hcrS := hS0.honestCRSync hr idx hidx (by
          cases h0 : sim.simSender sender otId <;>
            simp only [h0, SimSenderPhase.stage] at hSt5 ⊢ <;> omega)
        rw [hT0.1 idx (hCoin ▸ hidx)] at hcrS
        exact Option.some.inj hcrS
      · simp only [d', Function.update_of_ne hpe]
        exact hR0.honestPairSync hNC d (by simp [hph, SimRecvPhase.data?]) p
          (by simp [hph, show p < idx by omega]))
    (fun _ h => absurd (hTrR.2.1 ▸ h) (Nat.not_lt_zero _))
    (fun j' hj' k' hk' side' v hv => by
      have := (hR0.rDeltaOpenDom j' hj' k' hk' side' v ((hOp2 _ (by simp)).symm.trans hv)).1
      omega)
    (fun h => (Bool.false_ne_true (hTrR.2.2.1 ▸ h)).elim)
    (fun sc hsc v hv => (Bool.false_ne_true
      (hD0 ▸ (hR0.rDOpenDom sc hsc v ((hOp2 _ (by simp [dOpenList])).symm.trans hv)).1)).elim)
    (fun sOut sC e0 e1 hlt => (hOp2 _ finalCheckList_length_ne_one).trans
      (hR0.noEarlyFinalOpen sOut sC e0 e1 hlt (Or.inl fun _ _ _ => by simp [hph])))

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
  have hDel0 : (track sender otId).rOpenedDelta = 0 := by simpa [hph] using hR0.rOpenedDeltaEq
  have hD0 : (track sender otId).rOpenedD = false := by simpa [hph] using hR0.rOpenedDEq
  have hT0 := hR0.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  have hOff : 9 * numPairs κ < comOTStride κ := by
    unfold comOTStride
    omega
  have huEq : uSlot (cap κ) κ otId = otBase (cap κ) κ otId + 9 * numPairs κ := rfl
  have huNone : (sim.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId) = none := by
    rw [huEq]
    apply (hInv.bankRel (1 - sender)).scratch_bit_none hr hot hOff
    rw [fin2_sub_self, hph]
    have hOcc := scratchOcc_recv_ne_aborted κ (sim.simSender (1 - sender) otId)
      (.stage1Init d) (by simp) (9 * numPairs κ)
    rw [hOcc.2.2.2.1 rfl]
    rfl
  have hSB : sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender := by
    simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank,
      Function.update_of_ne (show sender ≠ 1 - sender by omega)]
  have hBankR : BankRel C (cap κ) (otCap κ) κ (1 - sender) sim' ideal := by
    refine (hInv.bankRel (1 - sender)).of_recv_commit_limits hr hot hOff (huEq ▸ huNone)
      (by simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.commitSlot,
        ComOTSimState.setBank, huEq]) rfl rfl
      (fun ot' hne => setRecv_ne s1 sender sender otId ot' _ (Or.inr hne))
      (by simp [hph]) (by simp [sim', ComOTSimState.setRecv]) (by omega)
      (fun _ h9 _ _ => ⟨fun h => by omega,
        fun _ => by simp [sim', ComOTSimState.setRecv, hph, recvBLim]⟩)
      (fun _ h9 _ _ => ⟨fun h => by omega,
        fun _ => by simp [sim', ComOTSimState.setRecv, hph, recvYLim]⟩)
      ⟨fun _ => by simp [sim', ComOTSimState.setRecv, recvULim], fun h => absurd rfl h⟩
      (fun _ _ hgt => ⟨fun h => by omega,
        fun _ => by simp [sim', ComOTSimState.setRecv, hph, recvWireLim]⟩)
  have hOpEq : ((s1.setRecv sender otId (.stage1Delta d 0)).simHCom.hcom.bank (1 - sender)).opened =
      (sim.simHCom.hcom.bank (1 - sender)).opened := by
    simp [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank]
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
        rw [huEq]
        intro hEq
        exact hne (otBase_add_inj hhi hOff hEq).1
      rwa [Function.update_of_ne hneSlot] at hb)
    (fun _ _ _ _ => by rw [hOpEq]) (fun _ _ _ => by rw [hOpEq]) hBankR
    (hInv.fotRel.of_recv_sameBLim hr (by simp [hph]) (by simp [ComOTSimState.setRecv])
      (by simp [ComOTSimState.setRecv, hph, recvBLim])
      (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' _ hne)
      ⟨rfl, rfl, rfl, hSB⟩ ⟨rfl, rfl, rfl⟩)
    (fun hs => (hInv.senderSlot sender hs otId hot).of_recv_step hr ⟨rfl, rfl, rfl, hSB⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => by simpa only [hOpEq] using h)
      (fun _ _ _ h => by simpa only [hOpEq] using h) (fun _ _ _ _ _ => by rw [hOpEq])) ?_
  exact hR0.of_postAudit_step (d := d) (d' := d) (next := .stage1Delta d 0)
    (tr' := track sender otId) (by simp [hph, SimRecvPhase.data?])
    (by simp [hph, SimRecvPhase.stage]) (by simp [hph]) hD0 (by simp [ComOTSimState.setRecv]) rfl
    (by simp [SimRecvPhase.stage])
    ⟨rfl, rfl, rfl, hSB, fun _ _ _ => rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, hD0, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (numPairs_pos κ) hDel0 hR0.rAlignZero hT0.2.2.2.1
    (fun _ _ h => by simp [recvAlignCond, SimRecvPhase.stage] at h)
    (fun p hp => by simpa only [hOpEq] using hR0.rDeltaOpened p hp)
    (fun j' hj' k' hk' side' v hv =>
      hR0.rDeltaOpenDom j' hj' k' hk' side' v (by simpa only [hOpEq] using hv))
    (fun _ _ => by rw [hOpEq]) (fun _ _ _ _ _ => by rw [hOpEq])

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
  have hRng : ∀ x ∈ l0, otBase (cap κ) κ otId + 5 * numPairs κ ≤ x ∧
      x < otBase (cap κ) κ otId + comOTStride κ := fun x hx => by
    simp only [l0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact bSlot_in_recvWindow hdec.1 hdec.2 sSide
    · exact uSlot_in_recvWindow (cap κ) κ otId
  have hNextProps : next ≠ .aborted ∧ next.data? = some d' ∧ (6 ≤ next.stage ∧ next.stage ≤ 10) ∧
      recvIdxOk κ next ∧ recvOpenedDeltaCond κ tr' next ∧ (∀ j', ¬recvAlignCond κ j' next) ∧
      (recvBLim κ next = recvBLim κ (sim.simRecv sender otId) ∧
        recvYLim κ next = recvYLim κ (sim.simRecv sender otId) ∧
        recvULim next = recvULim (sim.simRecv sender otId) ∧
        recvWireLim κ next = recvWireLim κ (sim.simRecv sender otId)) := by
    dsimp only [next]
    split_ifs with hlt
    · exact ⟨by simp, rfl, by simp [SimRecvPhase.stage], hlt, rfl,
        fun _ => by simp [recvAlignCond, SimRecvPhase.stage],
        by simp [hph, recvBLim, recvYLim, recvULim, recvWireLim]⟩
    · exact ⟨by simp, rfl, by simp [SimRecvPhase.stage],
        show 0 < majWidth κ from Nat.zero_lt_succ (6 * κ),
        show idx + 1 = numPairs κ by omega,
        fun _ => by simp [recvAlignCond],
        by simp [hph, recvBLim, recvYLim, recvULim, recvWireLim]⟩
  have hM := openUpdate_meta_recvWindow (c := cap κ) (κ := κ) (otId := otId)
    (op := (sim.simHCom.hcom.bank (1 - sender)).opened) (l0 := l0) (v := deltaVal)
    ⟨_, List.mem_cons_self ..⟩ hRng
  have hL0None : (sim.simHCom.hcom.bank (1 - sender)).opened l0 = none := by
    cases h : (sim.simHCom.hcom.bank (1 - sender)).opened l0 with
    | none => rfl
    | some v =>
      have h1 := (hR0.rDeltaOpenDom j hdec.1 k hdec.2 sSide v h).1
      rw [pairIdx_decodePair, hDel0] at h1
      omega
  have hL0Ge : ∀ x ∈ l0, cap κ ≤ x := fun x hx => by
    have := (hRng x hx).1
    unfold otBase at this
    omega
  refine goodInv_recv_open_frame hInv hr hot (tr' := tr') (by simp [hph])
    (by simpa [ComOTSimState.setRecv] using hNextProps.1)
    (by simpa [ComOTSimState.setRecv] using hNextProps.2.2.2.2.2.2)
    ⟨rfl, rfl, rfl, rfl, rfl, hSB, rfl⟩
    (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' next hne) (fun _ _ _ => rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ _ h => h)
    ⟨op', hBankSelf, hM.1, hM.2.1⟩
    (fun ot' hne ids hRec => hBankSelf ▸ hM.2.2.1 ot' hne ids hRec)
    (fun ot' ids hSnd => hBankSelf ▸ hM.2.2.2 ot' ids hSnd)
    (fun j' _ k' _ side' v hv => by
      rw [hBankSelf]
      dsimp only [op']
      have hne : [bSlot (cap κ) κ otId j' k' side', uSlot (cap κ) κ otId] ≠ l0 := fun hEq => by
        rw [hEq, hL0None] at hv
        cases hv
      rw [Function.update_of_ne hne]
      exact hv)
    (fun sc hsc v hv => by
      rw [hBankSelf]
      dsimp only [op']
      rw [Function.update_of_ne (dOpenList_ne_delta (cap κ) κ otId sc j k hsc sSide).symm]
      exact hv)
    (fun sOut sC e0 e1 hlt => by
      rw [hBankSelf]
      exact Function.update_of_ne (list_ne_of_head_lt hlt hL0Ge) _ _) ?_
  refine hR0.of_postAudit_step (d := d) (d' := d') (next := next) (tr' := tr')
    (by simp [hph, SimRecvPhase.data?]) (by simp [hph, SimRecvPhase.stage]) (by simp [hph]) hD0
    (by simp [ComOTSimState.setRecv]) hNextProps.2.1 hNextProps.2.2.1
    ⟨rfl, rfl, rfl, hSB, fun _ _ _ => rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, hD0, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    hNextProps.2.2.2.1 hNextProps.2.2.2.2.1 hR0.rAlignZero
    (fun p hp => by
      dsimp only [tr'] at hp ⊢
      by_cases hpe : p = idx
      · subst p
        simp [d']
      · simp only [d', Function.update_of_ne hpe]
        exact hT0.2.2.2.1 p (hDel0.symm ▸ (show p < idx by omega)))
    (fun j' _ h => absurd h (hNextProps.2.2.2.2.2.1 j'))
    (fun p hp => by
      rw [hBankSelf]
      dsimp only [op', tr', decodePair] at hp ⊢
      by_cases hpe : p = idx
      · subst p
        simp only [Function.update_self, hAudIdx]
        change Function.update (sim.simHCom.hcom.bank (1 - sender)).opened l0 (some deltaVal) l0 =
          some deltaVal
        rw [Function.update_self]
      · simp only [Function.update_of_ne hpe]
        have hOld := hR0.rDeltaOpened p (hDel0.symm ▸ (show p < idx by omega))
        dsimp only [decodePair] at hOld
        have hne : [bSlot (cap κ) κ otId (p / privRep κ) (p % privRep κ)
            !(track sender otId).rAudSide p, uSlot (cap κ) κ otId] ≠ l0 := fun hEq => by
          rw [hEq, hL0None] at hOld
          cases hOld
        simpa only [Function.update_of_ne hne] using hOld)
    (fun j' hj' k' hk' side' v hv => by
      rw [hBankSelf] at hv
      dsimp only [op', tr'] at hv ⊢
      by_cases hEq : [bSlot (cap κ) κ otId j' k' side', uSlot (cap κ) κ otId] = l0
      · rw [hEq, Function.update_self, Option.some.injEq] at hv
        subst hv
        obtain ⟨_, hjE, hkE, hsE⟩ := bSlot_inj hj' hk' hdec.1 hdec.2 (List.cons.inj hEq).1
        have hpEq : pairIdx κ j' k' = idx := by
          rw [hjE, hkE]
          exact pairIdx_decodePair κ idx
        refine ⟨by omega, by rw [hpEq, hAudIdx, hsE], by simp only [hpEq, Function.update_self]⟩
      · rw [Function.update_of_ne hEq] at hv
        obtain ⟨h1, h2, h3⟩ := hR0.rDeltaOpenDom j' hj' k' hk' side' v hv
        rw [hDel0] at h1
        exact ⟨by omega, h2, by update_simp using h3⟩)
    (fun sc hsc => by
      rw [hBankSelf]
      exact Function.update_of_ne (dOpenList_ne_delta (cap κ) κ otId sc j k hsc sSide).symm _ _)
    (fun sOut sC e0 e1 hlt => by
      rw [hBankSelf]
      exact Function.update_of_ne (list_ne_of_head_lt hlt hL0Ge) _ _)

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
  have hOff : 9 * numPairs κ + 1 + j < comOTStride κ := by
    unfold comOTStride
    omega
  have hzEq : zSlot (cap κ) κ otId j = otBase (cap κ) κ otId + (9 * numPairs κ + 1 + j) := by
    unfold zSlot
    omega
  have hNextProps : next ≠ .aborted ∧ next.data? = some d ∧ (6 ≤ next.stage ∧ next.stage ≤ 10) ∧
      recvIdxOk κ next ∧ (∀ j', recvAlignCond κ j' next → j' < j + 1) ∧
      (recvBLim κ next = recvBLim κ (sim.simRecv sender otId) ∧
        recvYLim κ next = recvYLim κ (sim.simRecv sender otId) ∧
        recvULim next = recvULim (sim.simRecv sender otId) ∧
        recvWireLim κ (sim.simRecv sender otId) = j ∧ recvWireLim κ next = j + 1) := by
    dsimp only [next]
    split_ifs with hlt
    · exact ⟨by simp, rfl, by simp [SimRecvPhase.stage], hlt, fun _ h => h,
        ⟨by simp [hph, recvBLim], by simp [hph, recvYLim], by simp [hph, recvULim],
         by simp [hph, recvWireLim], by simp [recvWireLim]⟩⟩
    · have hEnd : j + 1 = majWidth κ := by omega
      exact ⟨by simp, rfl, by simp [SimRecvPhase.stage], majCircuit_gates_pos κ,
        fun _ h => hEnd ▸ h.2,
        ⟨by simp [hph, recvBLim], by simp [hph, recvYLim], by simp [hph, recvULim],
         by simp [hph, recvWireLim], by simp [recvWireLim, hEnd]⟩⟩
  have hzNone : (sim.simHCom.hcom.bank (1 - sender)).bits (zSlot (cap κ) κ otId j) = none := by
    rw [hzEq]
    apply (hInv.bankRel (1 - sender)).scratch_bit_none hr hot hOff
    rw [fin2_sub_self, hph]
    have hOcc := scratchOcc_recv_ne_aborted κ (sim.simSender (1 - sender) otId)
      (.stage2Z d j) (by simp) (9 * numPairs κ + 1 + j)
    rw [hOcc.2.2.2.2 (by omega)]
    simp [recvWireLim]
  let l0 := zCheckList (cap κ) κ otId (surv j) j d0 d1
  have hRng : ∀ x ∈ l0, otBase (cap κ) κ otId + 5 * numPairs κ ≤ x ∧
      x < otBase (cap κ) κ otId + comOTStride κ := fun x hx => by
    simp only [l0, zCheckList, List.mem_cons, List.mem_append, blockYSlots, List.mem_map,
      List.mem_range] at hx
    rcases hx with rfl | ⟨k, hk, rfl⟩ | hu
    · exact zSlot_in_recvWindow hjLt
    · exact ySlot_in_recvWindow hjLt hk (surv j k)
    · split_ifs at hu
      · exact List.mem_singleton.mp hu ▸ uSlot_in_recvWindow (cap κ) κ otId
      · simp at hu
  have hOpenGe : ∀ x ∈ l0, cap κ ≤ x := fun x hx => by
    have := (hRng x hx).1
    unfold otBase at this
    omega
  have hSB : sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender := by
    simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
      ComOTSimState.setBank, Function.update_of_ne (show sender ≠ 1 - sender by omega)]
  let sMid := (sim.commitSlot (1 - sender) (zSlot (cap κ) κ otId j) false).setRecv sender otId next
  have hBankMid : BankRel C (cap κ) (otCap κ) κ (1 - sender) sMid ideal :=
    (hInv.bankRel (1 - sender)).of_recv_commit_wire hr hot hOff hzEq hzNone (by simp [hph])
      hNextProps.1 hNextProps.2.2.2.2.2
  have hMidOp : (sMid.simHCom.hcom.bank (1 - sender)).opened =
      (sim.simHCom.hcom.bank (1 - sender)).opened := by
    simp [sMid, ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank]
  have hM := openUpdate_meta_recvWindow (c := cap κ) (κ := κ) (otId := otId)
    (op := (sim.simHCom.hcom.bank (1 - sender)).opened) (l0 := l0) (v := d0)
    ⟨_, List.mem_cons_self ..⟩ hRng
  have hBankR : BankRel C (cap κ) (otCap κ) κ (1 - sender) sim' ideal :=
    hBankMid.of_open_scratch hr ⟨Function.update (sim.simHCom.hcom.bank (1 - sender)).opened
      l0 (some d0),
      by simp [sim', s1, sMid, ComOTSimState.setRecv, ComOTSimState.openSlot,
        ComOTSimState.commitSlot, ComOTSimState.setBank, l0],
      fun l hl => (hM.1 l hl).trans (congrFun hMidOp.symm l),
      fun l hl => hM.2.1 l (hMidOp ▸ hl)⟩
      rfl (fun _ _ => rfl)
  have hTrKeep : sameSenderTrack tr' (track sender otId) := by
    dsimp only [tr']
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hTrSame : tr'.rCoinSent = (track sender otId).rCoinSent ∧
      tr'.rAudited = (track sender otId).rAudited ∧
      tr'.rOpenedDelta = (track sender otId).rOpenedDelta ∧
      tr'.rOpenedD = false ∧ tr'.rAudSide = (track sender otId).rAudSide ∧
      tr'.rAudB = (track sender otId).rAudB ∧ tr'.rDelta = (track sender otId).rDelta ∧
      tr'.sFailedAny = (track sender otId).sFailedAny ∧
      tr'.sBadBlock = (track sender otId).sBadBlock := by
    dsimp only [tr']
    split_ifs <;> exact ⟨rfl, rfl, rfl, hD0, rfl, rfl, rfl, rfl, rfl⟩
  have hRBOpen : ((s1.setRecv sender otId next).simHCom.hcom.bank (1 - sender)).opened =
      Function.update (sim.simHCom.hcom.bank (1 - sender)).opened l0 (some d0) := by
    simp [s1, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
      ComOTSimState.setBank, l0]
  refine goodInv_recv_frame hInv hr hot (tr' := tr') ⟨rfl, rfl, rfl, rfl, hSB, rfl⟩
    (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' next hne)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun id hid => by
      simp only [s1, ComOTSimState.setRecv, ComOTSimState.openSlot,
        ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_self]
      exact Function.update_of_ne (fun h => by simp [h, hzNone] at hid) _ _)
    (fun ot' hne off _ hhi hb => by
      simp only [s1, ComOTSimState.setRecv, ComOTSimState.openSlot,
        ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_self] at hb
      have hneSlot : otBase (cap κ) κ ot' + off ≠ zSlot (cap κ) κ otId j := by
        rw [hzEq]
        intro hEq
        exact hne (otBase_add_inj hhi hOff hEq).1
      rwa [Function.update_of_ne hneSlot] at hb)
    (fun ot' hne ids hRec => hRBOpen ▸ hM.2.2.1 ot' hne ids hRec)
    (fun ot' ids hSnd => hRBOpen ▸ hM.2.2.2 ot' ids hSnd)
    hBankR
    (hInv.fotRel.of_recv_sameBLim hr (by simp [hph])
      (by simpa [ComOTSimState.setRecv] using hNextProps.1)
      (by simpa [ComOTSimState.setRecv] using hNextProps.2.2.2.2.2.1)
      (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' next hne)
      ⟨rfl, rfl, rfl, hSB⟩ ⟨hTrKeep.1, hTrKeep.2.2.2.1, hTrKeep.2.2.2.2.1⟩)
    (fun hs => (hInv.senderSlot sender hs otId hot).of_recv_step hr ⟨rfl, rfl, rfl, hSB⟩ hTrKeep
      (fun _ _ _ h => h)
      (fun j' _ k' _ side' v hv => by
        rw [hRBOpen]
        simpa only [l0,
          Function.update_of_ne (zCheckList_ne_delta (cap κ) κ otId (surv j) j j' k' d0 d1 side')]
          using hv)
      (fun sc hsc v hv => by
        rw [hRBOpen, Function.update_of_ne (list_ne_of_exists_lt ⟨sc, by simp [dOpenList],
          hsc⟩ hOpenGe)]
        exact hv)
      (fun sOut sC e0 e1 hlt => by
        rw [hRBOpen]
        exact Function.update_of_ne (list_ne_of_exists_lt ⟨sOut, by simp [finalCheckList],
          hlt⟩ hOpenGe) _ _)) ?_
  refine hR0.of_postAudit_step (d := d) (d' := d) (next := next) (tr' := tr')
    (by simp [hph, SimRecvPhase.data?]) (by simp [hph, SimRecvPhase.stage]) (by simp [hph]) hD0
    (by simp [ComOTSimState.setRecv]) hNextProps.2.1 hNextProps.2.2.1
    ⟨rfl, rfl, rfl, hSB, fun _ _ _ => rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨hTrSame.1, hTrSame.2.1, hTrSame.2.2.2.1, hTrSame.2.2.2.2.1, hTrSame.2.2.2.2.2.1,
      hTrSame.2.2.2.2.2.2.2.1, hTrSame.2.2.2.2.2.2.2.2, hTrKeep.1, hTrKeep.2.2.2.1,
      hTrKeep.2.2.2.2.1⟩
    hNextProps.2.2.2.1
    (by dsimp only [next]; split_ifs <;> simpa [recvOpenedDeltaCond, hTrSame.2.2.1] using hDel)
    (by dsimp only [tr']
        split_ifs with hj0
        · exact hR0.rAlignZero
        · exact ⟨by simp [Function.update_of_ne (Ne.symm hj0), hR0.rAlignZero.1],
            by simp [Function.update_of_ne (Ne.symm hj0), hR0.rAlignZero.2]⟩)
    (fun p hp => by
      rw [hTrSame.2.2.2.2.2.2.1]
      exact hT0.2.2.2.1 p (hTrSame.2.2.1 ▸ hp))
    (fun j' hj1 hj2 => by
      have hlt : j' < j + 1 := hNextProps.2.2.2.2.1 j' hj2
      by_cases hje : j' = j
      · subst j'
        have hjne : j ≠ 0 := by omega
        dsimp only [tr']
        simp only [hjne, ↓reduceIte, Function.update_self]
        exact hAlign hj1
      · have hEq : tr'.rAlign0 j' = (track sender otId).rAlign0 j' ∧
            tr'.rAlign1 j' = (track sender otId).rAlign1 j' := by
          dsimp only [tr']
          exact ⟨by update_simp, by update_simp⟩
        rw [hEq.1, hEq.2]
        exact hT0.2.2.2.2.2.2.1 j' hj1 (by simp [hph, show j' < j by omega]))
    (fun p hp => by
      rw [hRBOpen, hTrSame.2.2.2.2.1, hTrSame.2.2.2.2.2.2.1]
      dsimp only [l0, decodePair]
      rw [Function.update_of_ne (zCheckList_ne_delta (cap κ) κ otId (surv j) j _ _ d0 d1 _)]
      exact hR0.rDeltaOpened p (hTrSame.2.2.1 ▸ hp))
    (fun j' hj' k' hk' side' v hv => by
      rw [hRBOpen] at hv
      dsimp only [l0] at hv
      rw [Function.update_of_ne (zCheckList_ne_delta (cap κ) κ otId (surv j) j j' k' d0 d1 side')]
        at hv
      rw [hTrSame.2.2.1, hTrSame.2.2.2.2.1, hTrSame.2.2.2.2.2.2.1]
      exact hR0.rDeltaOpenDom j' hj' k' hk' side' v hv)
    (fun sc hsc => by
      rw [hRBOpen]
      exact Function.update_of_ne (list_ne_of_exists_lt ⟨sc, by simp [dOpenList], hsc⟩ hOpenGe) _ _)
    (fun sOut sC e0 e1 hlt => by
      rw [hRBOpen]
      exact Function.update_of_ne (list_ne_of_exists_lt ⟨sOut, by simp [finalCheckList],
        hlt⟩ hOpenGe) _ _)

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
    unfold comOTStride
    omega
  have hSlotEq : dstSlot = otBase (cap κ) κ otId + (9 * numPairs κ + 1 + (majWidth κ + g)) := by
    dsimp only [dstSlot]
    rw [hDstEq]
    unfold majWireSlot circWireSlot
    have hng : ¬(majWidth κ + g < majWidth κ) := by omega
    simp only [hng, ↓reduceIte]
    omega
  have hNextProps : next ≠ .aborted ∧ next.data? = some d ∧ (6 ≤ next.stage ∧ next.stage ≤ 10) ∧
      recvIdxOk κ next ∧ (∀ j', recvAlignCond κ j' next → j' < majWidth κ) ∧
      (recvBLim κ next = recvBLim κ (sim.simRecv sender otId) ∧
        recvYLim κ next = recvYLim κ (sim.simRecv sender otId) ∧
        recvULim next = recvULim (sim.simRecv sender otId) ∧
        recvWireLim κ (sim.simRecv sender otId) = majWidth κ + g ∧
        recvWireLim κ next = majWidth κ + g + 1) := by
    dsimp only [next]
    split_ifs with hlt
    · exact ⟨by simp, rfl, by simp [SimRecvPhase.stage], hlt, fun _ h => h.2,
        ⟨by simp [hph, recvBLim], by simp [hph, recvYLim], by simp [hph, recvULim],
         by simp [hph, recvWireLim], (Nat.add_assoc (majWidth κ) g 1).symm⟩⟩
    · have hEnd : g + 1 = (majCircuit κ).gates.length := by omega
      exact ⟨by simp, rfl, by simp [SimRecvPhase.stage], trivial, fun _ h => h.2,
        ⟨by simp [hph, recvBLim], by simp [hph, recvYLim], by simp [hph, recvULim],
         by simp [hph, recvWireLim], by simp [recvWireLim, ← hEnd, Nat.add_assoc]⟩⟩
  have hDstNone : (sim.simHCom.hcom.bank (1 - sender)).bits dstSlot = none := by
    rw [hSlotEq]
    apply (hInv.bankRel (1 - sender)).scratch_bit_none hr hot hOff
    rw [fin2_sub_self, hph]
    have hOcc := scratchOcc_recv_ne_aborted κ (sim.simSender (1 - sender) otId)
      (.stage2Circ d g) (by simp) (9 * numPairs κ + 1 + (majWidth κ + g))
    rw [hOcc.2.2.2.2 (by omega)]
    simp [recvWireLim]
  obtain ⟨hSB, hSAnd, hS2R, hS2S, hS2SA, hS2RA, hS2CR, hS2AB, hS2F, hBitsR⟩ :
      sim'.simHCom.hcom.bank sender = sim.simHCom.hcom.bank sender ∧
      sim'.simHCom.andSlots sender = sim.simHCom.andSlots sender ∧
      s2.simRecv = sim.simRecv ∧
      (s2.setRecv sender otId next).simSender = sim.simSender ∧
      (s2.setRecv sender otId next).simSenderAnn = sim.simSenderAnn ∧
      (s2.setRecv sender otId next).simRecvAnn = sim.simRecvAnn ∧
      (s2.setRecv sender otId next).simSentCoinR = sim.simSentCoinR ∧
      (s2.setRecv sender otId next).simABits = sim.simABits ∧
      (s2.setRecv sender otId next).simFOT = sim.simFOT ∧
      (sim'.simHCom.hcom.bank (1 - sender)).bits =
        Function.update (sim.simHCom.hcom.bank (1 - sender)).bits dstSlot (some false) := by
    cases hgt : gate with
    | xor dst srcs const =>
      dsimp only [sim', s2]
      rw [hgt]
      refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩ <;>
        simp [s1, ComOTSimState.setRecv, ComOTSimState.openSlot,
          ComOTSimState.commitSlot, ComOTSimState.setBank,
          Function.update_of_ne (show sender ≠ 1 - sender by omega)]
    | and dst a b =>
      dsimp only [sim', s2]
      rw [hgt]
      split_ifs <;>
        refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩ <;>
        simp [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank,
          HComAndState.setAnd, Function.update_of_ne (show sender ≠ 1 - sender by omega)]
  let sMid := (sim.commitSlot (1 - sender) dstSlot false).setRecv sender otId next
  have hBankMid : BankRel C (cap κ) (otCap κ) κ (1 - sender) sMid ideal :=
    (hInv.bankRel (1 - sender)).of_recv_commit_wire hr hot hOff hSlotEq hDstNone (by simp [hph])
      hNextProps.1 hNextProps.2.2.2.2.2
  have hXorRng : ∀ dst srcs const, gate = .xor dst srcs const →
      ∀ x ∈ circXorList (cap κ) κ otId dst srcs,
        otBase (cap κ) κ otId + 5 * numPairs κ ≤ x ∧ x < otBase (cap κ) κ otId + comOTStride κ :=
    fun dst srcs const hgt x hx => by
      simp only [circXorList, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨w, hw, rfl⟩
      · have : dst = gate.dst := hgt ▸ rfl
        exact majWireSlot_in_recvWindow (by omega)
      · have hIn := hWF.2 w (by simp [gate, hgt, MajGate.inputs, hw])
        exact majWireSlot_in_recvWindow (by omega)
  have hDstGe : cap κ ≤ dstSlot := by
    rw [hSlotEq]
    unfold otBase
    omega
  have hBankR : BankRel C (cap κ) (otCap κ) κ (1 - sender) sim' ideal := by
    cases hgt : gate with
    | xor dst srcs const =>
      have hM := openUpdate_meta_recvWindow (c := cap κ) (κ := κ) (otId := otId)
        (op := (sMid.simHCom.hcom.bank (1 - sender)).opened)
        (l0 := circXorList (cap κ) κ otId dst srcs) (v := const)
        ⟨_, List.mem_cons_self ..⟩ (hXorRng dst srcs const hgt)
      exact hBankMid.of_open_scratch hr
        ⟨_, by simp [sim', s2, s1, sMid, hgt, ComOTSimState.setRecv, ComOTSimState.openSlot,
          ComOTSimState.commitSlot, ComOTSimState.setBank], hM.1, hM.2.1⟩
        (by simp [sim', s2, s1, sMid, hgt, ComOTSimState.setRecv, ComOTSimState.openSlot,
          ComOTSimState.commitSlot, ComOTSimState.setBank])
        (fun _ _ => by simp [sim', s2, s1, sMid, hgt, ComOTSimState.setRecv,
          ComOTSimState.openSlot, ComOTSimState.commitSlot, ComOTSimState.setBank])
    | and dst a b =>
      have hB : sim'.simHCom.hcom.bank (1 - sender) = sMid.simHCom.hcom.bank (1 - sender) ∧
          sim'.simSender = sMid.simSender ∧ sim'.simRecv = sMid.simRecv := by
        dsimp only [sim', s2, sMid]
        rw [hgt]
        split_ifs <;> exact ⟨rfl, rfl, rfl⟩
      exact hBankMid.of_honest_bits_unchanged hr rfl (by rw [hB.1]) (by rw [hB.1]) (by rw [hB.1])
        (by rw [hB.1]) (by rw [hB.1]) (fun _ _ => by rw [hB.1]) (fun _ h => by simpa [hB.1] using h)
        (fun idD hidD => by
          have hneUser : idD ≠ dstSlot := by omega
          dsimp only [sim', s2, sMid]
          rw [hgt]
          split_ifs
          · simp [s1, ComOTSimState.setRecv, HComAndState.setAnd, Function.update_of_ne hneUser]
          · rfl)
        (fun _ _ _ _ hexp => by simpa only [hB.2.1, hB.2.2] using hexp)
  have hOpenPres : ∀ l, (∀ dst srcs const, gate = .xor dst srcs const →
      l ≠ circXorList (cap κ) κ otId dst srcs) →
      ((s2.setRecv sender otId next).simHCom.hcom.bank (1 - sender)).opened l =
        (sim.simHCom.hcom.bank (1 - sender)).opened l := fun l hne => by
    cases hgt : gate with
    | xor dst srcs const =>
      simp only [s2, s1, hgt, ComOTSimState.setRecv, ComOTSimState.openSlot,
        ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_self]
      exact Function.update_of_ne (hne dst srcs const hgt) _ _
    | and dst a b =>
      dsimp only [s2]
      rw [hgt]
      split_ifs <;>
        simp [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank,
          HComAndState.setAnd]
  have hOpenLt : ∀ l, (∃ u ∈ l, u < cap κ) →
      ((s2.setRecv sender otId next).simHCom.hcom.bank (1 - sender)).opened l =
        (sim.simHCom.hcom.bank (1 - sender)).opened l := fun l hu =>
    hOpenPres l fun dst srcs const hgt => list_ne_of_exists_lt hu fun x hx => by
      have := (hXorRng dst srcs const hgt x hx).1
      unfold otBase at this
      omega
  have hPhNeS2 : ∀ s' ot', s' ≠ sender ∨ ot' ≠ otId → sim'.simRecv s' ot' = sim.simRecv s' ot' :=
    fun s' ot' hne => by
      change (s2.setRecv sender otId next).simRecv s' ot' = sim.simRecv s' ot'
      rw [setRecv_ne s2 sender s' otId ot' next hne, hS2R]
  rw [← MidTrack.set_self_eq track sender otId]
  refine goodInv_recv_frame hInv hr hot (tr' := track sender otId)
    ⟨hS2S, hS2SA, hS2RA, hS2AB, hSB, hSAnd⟩ hPhNeS2
    (fun _ _ _ => by rw [hS2CR]) (fun _ _ _ _ _ _ => by rw [hS2F])
    (fun id hid => by
      rw [hBitsR]
      exact Function.update_of_ne (fun h => by simp [h, hDstNone] at hid) _ _)
    (fun ot' hne off _ hhi hb => by
      rw [hBitsR] at hb
      have hneSlot : otBase (cap κ) κ ot' + off ≠ dstSlot := fun hEq =>
        hne (otBase_add_inj hhi hOff (hSlotEq ▸ hEq)).1
      rwa [Function.update_of_ne hneSlot] at hb)
    (fun ot' hne ids hRec => hOpenPres ids fun dst srcs const hgt =>
      isRecvList_ne_of_range (fun x hx => Or.inr (hXorRng dst srcs const hgt x hx)) hRec hne.symm)
    (fun ot' ids hSnd => hOpenPres ids fun dst srcs const hgt =>
      isSenderList_ne_of_recvRange (fun x hx => Or.inr (hXorRng dst srcs const hgt x hx)) hSnd)
    hBankR
    (hInv.fotRel.of_recv_sameBLim hr (by simp [hph])
      (by simpa [ComOTSimState.setRecv] using hNextProps.1)
      (by simpa [ComOTSimState.setRecv] using hNextProps.2.2.2.2.2.1)
      hPhNeS2 ⟨hS2F, hS2S, hS2AB, hSB⟩ ⟨rfl, rfl, rfl⟩)
    (fun hs => (hInv.senderSlot sender hs otId hot).of_recv_step hr
      ⟨by rw [hS2S], by rw [hS2SA], by rw [hS2AB], hSB⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun _ _ _ h => by simpa only [hS2CR] using h)
      (fun j' hj' k' hk' side' v hv =>
        (hOpenPres _ fun dst srcs _ _ =>
          circXorList_ne_delta _ _ _ dst srcs j' k' hj' hk' side').trans hv)
      (fun sc hsc v hv => (hOpenLt _ ⟨sc, by simp [dOpenList], hsc⟩).trans hv)
      (fun sOut sC e0 e1 hlt => hOpenLt _ ⟨sOut, by simp [finalCheckList], hlt⟩)) ?_
  exact hR0.of_postAudit_step (d := d) (d' := d) (next := next) (tr' := track sender otId)
    (by simp [hph, SimRecvPhase.data?]) (by simp [hph, SimRecvPhase.stage]) (by simp [hph]) hD0
    (by simp [ComOTSimState.setRecv]) hNextProps.2.1 hNextProps.2.2.1
    ⟨hS2S, hS2RA, by rw [hS2CR], hSB, fun _ _ _ => by rw [hS2F]⟩
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, hD0, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    hNextProps.2.2.2.1 (by dsimp only [next]; split_ifs <;> exact hDel) hR0.rAlignZero hT0.2.2.2.1
    (fun j' hj1 hj2 => hT0.2.2.2.2.2.2.1 j' hj1
      (by simp [hph, SimRecvPhase.stage, hNextProps.2.2.2.2.1 j' hj2]))
    (fun p hp => by
      have hdec := decodePair_lt (hDel ▸ hp)
      dsimp only [decodePair]
      rw [hOpenPres _ fun dst srcs _ _ => circXorList_ne_delta _ _ _ dst srcs _ _ hdec.1 hdec.2 _]
      exact hR0.rDeltaOpened p hp)
    (fun j' hj' k' hk' side' v hv => by
      rw [hOpenPres _ fun dst srcs _ _ =>
        circXorList_ne_delta _ _ _ dst srcs j' k' hj' hk' side'] at hv
      exact hR0.rDeltaOpenDom j' hj' k' hk' side' v hv)
    (fun sc hsc => hOpenLt _ ⟨sc, by simp [dOpenList], hsc⟩)
    (fun sOut sC e0 e1 hlt => hOpenLt _ ⟨sOut, by simp [finalCheckList], hlt⟩)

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
      (otBase (cap κ) κ otId + 5 * numPairs κ ≤ x ∧ x < otBase (cap κ) κ otId + comOTStride κ) :=
    fun x hx => by
      simp only [l0, dOpenList, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inr (uSlot_in_recvWindow (cap κ) κ otId)
      · exact Or.inl hSlotC
  have huGe : cap κ ≤ uSlot (cap κ) κ otId := by
    unfold uSlot otBase
    omega
  have hM := openUpdate_meta (c := cap κ) (κ := κ) (otId := otId)
    (op := (sim.simHCom.hcom.bank (1 - sender)).opened) (l0 := l0) (v := dBit)
    ⟨uSlot (cap κ) κ otId, by simp [l0, dOpenList], huGe⟩ hRng
  refine goodInv_recv_open_frame hInv hr hot (tr' := tr') (by simp [hph])
    (by simp [ComOTSimState.setRecv])
    (by simp [ComOTSimState.setRecv, hph, recvBLim, recvYLim, recvULim, recvWireLim])
    ⟨rfl, rfl, rfl, rfl, rfl, hSB, rfl⟩
    (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' _ hne) (fun _ _ _ => rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ _ h => h)
    ⟨op', hBankSelf, hM.1, hM.2.1⟩
    (fun ot' hne ids hRec => hBankSelf ▸ hM.2.2.1 ot' hne ids hRec)
    (fun ot' ids hSnd => hBankSelf ▸ hM.2.2.2 ot' ids hSnd)
    (fun j' _ k' _ side' v hv => by
      rw [hBankSelf]
      dsimp only [op']
      rw [Function.update_of_ne (dOpenList_ne_delta (cap κ) κ otId d.slotC j' k' hSlotC side')]
      exact hv)
    (fun sc hsc v hv => by
      have h1 := (hR0.rDOpenDom sc hsc v hv).1
      rw [hD0] at h1
      cases h1)
    (fun sOut sC e0 e1 hlt => by
      rw [hBankSelf]
      exact Function.update_of_ne (dOpenList_ne_finalCheck hlt e0 e1) _ _) ?_
  have hPA := hR0.postAudit_carry (d := d) (d' := d') (next := .stage6Finish d') (tr' := tr')
    (by simp [hph, SimRecvPhase.data?]) (by simp [hph, SimRecvPhase.stage]) (by simp [hph])
    ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ hp => hp.2)
  refine hR0.of_step (d := d) (d' := d') (next := .stage6Finish d') (tr' := tr')
    (by simp [hph, SimRecvPhase.data?]) (by simp [ComOTSimState.setRecv]) rfl
    ⟨rfl, rfl, hSB, fun _ _ _ => rfl⟩ ⟨rfl, rfl⟩ trivial hCoin
    (fun hNC => by simpa [hph, recvAuditedCond] using hR0.rAuditedEq hNC)
    hDel rfl hR0.rAlignZero hR0.sentCoinRDom
    ⟨hT0.1, hT0.2.1, fun p hp => hT0.2.2.1 p (by simp [hph, SimRecvPhase.stage, hp.2]),
      hT0.2.2.2.1,
      fun j' hj1 hj2 => hT0.2.2.2.2.2.2.1 j' hj1 (by simp [hph, SimRecvPhase.stage, hj2.2]),
      fun _ => rfl⟩
    hR0.noEscapeSend
    (fun j' hj' k' hk' side' _ => hR0.afterRotRecv j' hj' k' hk' side' (Or.inl (by simp [hph,
      SimRecvPhase.stage])))
    (hBankSelf ▸ hR0.recvScratchHasSender)
    hPA.1 hPA.2.1 hPA.2.2.1 hPA.2.2.2.1 hPA.2.2.2.2.1 hPA.2.2.2.2.2.1 hPA.2.2.2.2.2.2
    (fun p hp => by
      rw [hBankSelf]
      dsimp only [op']
      rw [Function.update_of_ne (dOpenList_ne_delta (cap κ) κ otId d.slotC _ _ hSlotC _)]
      exact hR0.rDeltaOpened p hp)
    (fun j' hj' k' hk' side' v hv => by
      rw [hBankSelf] at hv
      dsimp only [op'] at hv
      rw [Function.update_of_ne (dOpenList_ne_delta (cap κ) κ otId d.slotC j' k' hSlotC side')]
        at hv
      exact hR0.rDeltaOpenDom j' hj' k' hk' side' v hv)
    (fun _ => by
      rw [hBankSelf]
      dsimp only [op', tr', l0, d']
      rw [Function.update_self])
    (fun sc hsc v hv => by
      rw [hBankSelf] at hv
      dsimp only [op', tr'] at hv ⊢
      by_cases hEq : dOpenList (cap κ) κ otId sc = l0
      · rw [hEq, Function.update_self, Option.some.injEq] at hv
        exact ⟨rfl, hv.symm⟩
      · rw [Function.update_of_ne hEq] at hv
        have h1 := (hR0.rDOpenDom sc hsc v hv).1
        rw [hD0] at h1
        cases h1)
    (fun sOut sC e0 e1 hlt => by
      rw [hBankSelf]
      dsimp only [op']
      rw [Function.update_of_ne (dOpenList_ne_finalCheck hlt e0 e1)]
      exact hR0.noEarlyFinalOpen sOut sC e0 e1 hlt (Or.inl fun _ _ _ => by simp [hph]))

end Cslib.Crypto.Protocols.UC
