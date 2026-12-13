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
import all CslibFrontier.Crypto.Protocols.UC.Functionality.CommittedOT
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MajorityCircuit
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Layout
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Protocol
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Simulator
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Steps
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Tape
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MidMachine
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Invariant
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantStep
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1Base
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1Party
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1SenderBase
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1SenderMid
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1RecvBase

/-!
# Hop 1 (`comOTProtocol` ↔ `comOTMidMachine`): Late Receiver Helpers

Shared algebraic, effective-tape, and real-bank helper lemmas used across the late receiver
phases (`stage1Init`, `stage1Delta`, `stage2Z`, `stage2Circ`, `stage6OpenD`) and `recvFinish`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Reusable algebraic & real-bank helpers for late receiver phases -/

private theorem xorBits_congr {b₁ b₂ : ℕ → Option Bool} {ids : List ℕ}
    (h : ∀ id ∈ ids, b₁ id = b₂ id) : xorBits b₁ ids = xorBits b₂ ids := by
  unfold xorBits
  suffices ∀ acc, List.foldl (fun a id => a ^^ (b₁ id).getD false) acc ids =
      List.foldl (fun a id => a ^^ (b₂ id).getD false) acc ids from this false
  induction ids with
  | nil => intro acc; rfl
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, h x List.mem_cons_self]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy)) _

private theorem MidTrack.set_self (tr : MidTrack) (sender : Fin 2) (otId : ℕ) (st : SlotTrack) :
    tr.set sender otId st sender otId = st := by
  simp [MidTrack.set]

/-- Recover a raw ROT index `r'` from its decoded `(block, idx, side)` and pair index `idx`. -/
theorem eq_rotIdx_of_decodeRot {κ idx r' j' k' : ℕ} {side' sSide : Bool}
    (hD' : decodeRot κ r' = ⟨j', k', side'⟩)
    (hpE : pairIdx κ j' k' = idx) (hsE : side' = sSide) :
    r' = rotIdx κ (decodePair κ idx).1 (decodePair κ idx).2 sSide := by
  have hR := rotIdx_decodeRot κ r'
  rw [hD'] at hR
  rw [← hR]; unfold rotIdx; rw [hpE, hsE, pairIdx_decodePair]

private theorem effB_eq_match (C : Finset (Fin 2)) (κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (ideal : ComOTState) (tr : SlotTrack) (t : SlotTape κ) (rIdx : ℕ) :
    effB C κ sender otId ideal tr t rIdx =
      match decodeRot κ rIdx with
      | ⟨j, k, side⟩ =>
        let pIdx := pairIdx κ j k
        let audFixed := if sender ∈ C then pIdx < tr.rCoinSent else pIdx < tr.rAudited
        if audFixed && side == tr.rAudSide pIdx then tr.rAudB pIdx
        else if pIdx < tr.rOpenedDelta && side == !tr.rAudSide pIdx then
          tr.rDelta pIdx ^^ effU sender otId ideal tr t
        else if h : rIdx < numRots κ then t.b ⟨rIdx, h⟩ else false := rfl

private theorem realHCom_queryOpen_eq {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (sender : Fin 2) {l : List ℕ} (hnu : l.all (· < cap κ) = false) (τ : FullTape (otCap κ) κ) :
    (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput (1 - sender) (.queryOpen l) =
      (if (sim.simHCom.hcom.bank sender).openDelivered l then
         ((sim.simHCom.hcom.bank sender).opened l).map (HComAndOutput.openedLin l)
       else if (sim.simHCom.hcom.bank sender).aborted then some .aborted else none,
       (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom) := by
  have hQ := realBank_sender_query_eq (C := C) (cap := cap) (otCap := otCap) (κ := κ)
    (sim := sim) (ideal := ideal) (track := track) (sender := 1 - sender) τ
  rw [fin2_sub_self] at hQ
  simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
    fin2_sub_self, hQ.2.1, hQ.2.2.1]
  split_ifs with h1 h2
  · rw [hQ.2.2.2.1 l hnu]; cases (sim.simHCom.hcom.bank sender).opened l <;> rfl
  · rfl
  · rfl

private theorem realRecvData_blockY_eq {C : Finset (Fin 2)} {c κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {sim : ComOTSimState} {ideal : ComOTState} {tr : SlotTrack} {t : SlotTape κ}
    {d : SimRecvData} {hasU : Bool} {wireCnt : ℕ} {j : ℕ} (hj : j < majWidth κ)
    (hAud : ∀ k < privRep κ, tr.rAudSide (pairIdx κ j k) = (d.cSBits (pairIdx κ j k) ^^
      d.cRBits (pairIdx κ j k))) :
    recvBlockY κ (realRecvData C c κ sender otId sim ideal tr t d (numRots κ) (numRots κ)
        hasU wireCnt) j =
      effBlockY C c κ sender otId sim ideal tr t j := by
  unfold recvBlockY effBlockY
  refine xorRange_congr fun k hk => ?_
  have hrot := rotIdx_lt hj hk (survSide κ d.cSBits d.cRBits j k)
  simp only [realRecvData, hrot, ↓reduceIte]
  simp only [survSide, ← hAud k hk]

private theorem realBank_blockYSlots {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId j : ℕ} (hot : otId < otCap κ) (hj : j < majWidth κ) {d : SimRecvData}
    (hph : sim.simRecv sender otId = .stage2Z d j) (τ : FullTape (otCap κ) κ) :
    let r := 1 - sender
    let surv := survSide κ d.cSBits d.cRBits j
    let l := blockYSlots (cap κ) κ otId surv j
    let rBank := realBank C (cap κ) (otCap κ) κ sim ideal track τ r
    rBank.allCommitted l = true ∧
      xorBits rBank.bits l = effBlockY C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) j := by
  intro r surv l rBank
  have hR0 := hInv.recvSlot sender hr otId hot
  have hT0 := hR0.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  have hSlot : ∀ k < privRep κ,
      rBank.bits (ySlot (cap κ) κ otId j k (surv k)) =
        some (effY C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ sender otId) (rotIdx κ j k (surv k))) := fun k hk => by
    have hrot := rotIdx_lt hj hk (surv k)
    have hLt := ySlot_lt (c := cap κ) (oc := otCap κ) (side := surv k) hot hj hk
    have hGe : ¬(ySlot (cap κ) κ otId j k (surv k) < cap κ) := by unfold ySlot otBase; omega
    have hOff : 5 * numPairs κ + 2 * rotIdx κ j k (surv k) + 1 < comOTStride κ := by
      unfold numRots at hrot; unfold comOTStride; omega
    have hEq : ySlot (cap κ) κ otId j k (surv k) =
        otBase (cap κ) κ otId + (5 * numPairs κ + 2 * rotIdx κ j k (surv k) + 1) := by
      unfold ySlot; omega
    have hOcc := (hInv.bankRel r).honestScratchBits hr _ (by omega) hLt true (by
      rw [hEq, slotOTId_eq_of_offset hOff, slotOff_eq_of_offset hOff, fin2_sub_self]
      simp only [scratchOcc,
        show ¬(5 * numPairs κ + 2 * rotIdx κ j k (surv k) + 1 < 4 * numPairs κ) by omega,
        show ¬(5 * numPairs κ + 2 * rotIdx κ j k (surv k) + 1 < 5 * numPairs κ) by omega,
        show 5 * numPairs κ + 2 * rotIdx κ j k (surv k) + 1 < 9 * numPairs κ by
          unfold numRots at hrot; omega,
        show ¬((5 * numPairs κ + 2 * rotIdx κ j k (surv k) + 1 - 5 * numPairs κ) % 2 = 0) by omega,
        show (5 * numPairs κ + 2 * rotIdx κ j k (surv k) + 1 - 5 * numPairs κ) / 2 =
          rotIdx κ j k (surv k) by omega,
        ↓reduceIte, hph, recvYLim, hrot, decide_true])
    simp only [rBank, realBank, r, hr, ↓reduceIte, hGe, hOcc,
      effScratchBit_ySlot C (cap κ) (otCap κ) κ sim ideal track τ sender hj hk]
  refine ⟨?_, ?_⟩
  · unfold HComState.allCommitted
    simp only [l, blockYSlots, List.all_map, List.all_eq_true, List.mem_range]
    intro k hk; simp [hSlot k hk]
  · unfold l blockYSlots effBlockY xorRange
    refine (xorBits_map_eq_foldl _ _ _ (List.range (privRep κ)) fun k hk =>
      hSlot k (List.mem_range.mp hk)).trans ?_
    change xorRange _ _ = xorRange _ _
    refine xorRange_congr fun k hk => ?_
    have hA := hT0.2.2.1 (pairIdx κ j k) (by simp [hph, SimRecvPhase.stage, pairIdx_lt hj hk])
    simp [surv, survSide, hA]

private theorem realBank_majWireSlot {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId w : ℕ} (hot : otId < otCap κ) (hNeAb : sim.simRecv sender otId ≠ .aborted)
    (hw : w < recvWireLim κ (sim.simRecv sender otId))
    (hwMax : w < majWidth κ + majCircuitMaxGates κ) (τ : FullTape (otCap κ) κ) :
    (realBank C (cap κ) (otCap κ) κ sim ideal track τ (1 - sender)).bits
        (majWireSlot (cap κ) κ otId w) =
      some (effWire C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) w) := by
  let r := 1 - sender
  have hOff : 9 * numPairs κ + 1 + w < comOTStride κ := by unfold comOTStride; omega
  have hSlotEq : majWireSlot (cap κ) κ otId w =
      otBase (cap κ) κ otId + (9 * numPairs κ + 1 + w) := by
    unfold majWireSlot zSlot circWireSlot; split_ifs <;> omega
  have hLt : majWireSlot (cap κ) κ otId w < cap κ + otCap κ * comOTStride κ := by
    rw [hSlotEq]; exact otBase_add_lt hot hOff
  have hGe : ¬(majWireSlot (cap κ) κ otId w < cap κ) := by rw [hSlotEq]; unfold otBase; omega
  have hOcc : ((sim.simHCom.hcom.bank r).bits (majWireSlot (cap κ) κ otId w)).isSome = true := by
    refine (hInv.bankRel r).honestScratchBits hr _ (by omega) hLt true ?_
    rw [hSlotEq, slotOTId_eq_of_offset hOff, slotOff_eq_of_offset hOff, fin2_sub_self]
    unfold scratchOcc
    simp only [show ¬(9 * numPairs κ + 1 + w < 4 * numPairs κ) by omega,
      show ¬(9 * numPairs κ + 1 + w < 5 * numPairs κ) by omega,
      show ¬(9 * numPairs κ + 1 + w < 9 * numPairs κ) by omega,
      show 9 * numPairs κ + 1 + w ≠ 9 * numPairs κ by omega, ↓reduceIte]
    cases hph : sim.simRecv sender otId with
    | aborted => exact absurd hph hNeAb
    | _ =>
      rw [hph] at hw; simp only [Option.some.injEq, decide_eq_true_iff]; omega
  dsimp only [r] at hOcc
  simp only [realBank, hr, ↓reduceIte, hGe, hOcc, Option.some.injEq]
  by_cases hwm : w < majWidth κ
  · simp only [majWireSlot, hwm, ↓reduceIte,
      effScratchBit_zSlot C (cap κ) (otCap κ) κ sim ideal track τ sender hwm]
    unfold effWire
    exact (evalMajWires_input κ _ hwm).symm
  · have hg : w - majWidth κ < majCircuitMaxGates κ := by omega
    simp only [majWireSlot, hwm, ↓reduceIte,
      effScratchBit_circWireSlot C (cap κ) (otCap κ) κ sim ideal track τ sender hg,
      show majWidth κ + (w - majWidth κ) = w by omega]

/-- Any honest-receiver majority-circuit wire slot at the current frontier `w = recvWireLim` is
not yet committed in `simHCom`. -/
private theorem majWireSlot_bits_none {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId w : ℕ} (hot : otId < otCap κ) (hNeAb : sim.simRecv sender otId ≠ .aborted)
    (hwLim : recvWireLim κ (sim.simRecv sender otId) = w)
    (hwMax : w < majWidth κ + majCircuitMaxGates κ) :
    majWireSlot (cap κ) κ otId w < cap κ + otCap κ * comOTStride κ ∧
      ¬(majWireSlot (cap κ) κ otId w < cap κ) ∧
      (sim.simHCom.hcom.bank (1 - sender)).bits (majWireSlot (cap κ) κ otId w) = none := by
  have hOff : 9 * numPairs κ + 1 + w < comOTStride κ := by
    unfold comOTStride
    omega
  have hSlotEq : majWireSlot (cap κ) κ otId w =
      otBase (cap κ) κ otId + (9 * numPairs κ + 1 + w) := by
    unfold majWireSlot zSlot circWireSlot
    split_ifs <;> omega
  have hLt : majWireSlot (cap κ) κ otId w < cap κ + otCap κ * comOTStride κ :=
    hSlotEq ▸ otBase_add_lt hot hOff
  have hGe : ¬(majWireSlot (cap κ) κ otId w < cap κ) := by
    rw [hSlotEq]
    unfold otBase
    omega
  refine ⟨hLt, hGe, ?_⟩
  have hOcc := (hInv.bankRel (1 - sender)).honestScratchBits hr _ (by omega) hLt false (by
    rw [hSlotEq, slotOTId_eq_of_offset hOff, slotOff_eq_of_offset hOff, fin2_sub_self]
    unfold scratchOcc
    simp only [show ¬(9 * numPairs κ + 1 + w < 4 * numPairs κ) by omega,
      show ¬(9 * numPairs κ + 1 + w < 5 * numPairs κ) by omega,
      show ¬(9 * numPairs κ + 1 + w < 9 * numPairs κ) by omega,
      show 9 * numPairs κ + 1 + w ≠ 9 * numPairs κ by omega, ↓reduceIte,
      show 9 * numPairs κ + 1 + w - (9 * numPairs κ + 1) = w by omega]
    cases hph : sim.simRecv sender otId with
    | aborted => exact absurd hph hNeAb
    | _ =>
      rw [hph] at hwLim
      simp [hwLim])
  cases h : (sim.simHCom.hcom.bank (1 - sender)).bits _ <;> simp [h] at hOcc ⊢

private theorem uSlot_bits_isSome {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) (hNeAb : sim.simRecv sender otId ≠ .aborted)
    (hU : recvULim (sim.simRecv sender otId) = true) :
    ((sim.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId)).isSome = true := by
  have hOff : 9 * numPairs κ < comOTStride κ := by unfold comOTStride; omega
  refine (hInv.bankRel (1 - sender)).honestScratchBits hr _ (by unfold otBase; omega)
    (otBase_add_lt hot hOff) true ?_
  rw [slotOTId_eq_of_offset hOff, slotOff_eq_of_offset hOff, fin2_sub_self]
  unfold scratchOcc
  simp only [show ¬(9 * numPairs κ < 4 * numPairs κ) by omega,
    show ¬(9 * numPairs κ < 5 * numPairs κ) by omega,
    show ¬(9 * numPairs κ < 9 * numPairs κ) by omega, ↓reduceIte]
  cases hph : sim.simRecv sender otId with
  | aborted => exact absurd hph hNeAb
  | _ => rw [hph] at hU; exact congrArg some hU

private theorem effY_congr_recv_open {C : Finset (Fin 2)} {c κ : ℕ} {s' : Fin 2} {otId : ℕ}
    {sim' sim : ComOTSimState} {ideal : ComOTState} {tr' tr : SlotTrack} {st' st : SlotTape κ}
    (hAB : sim'.simABits = sim.simABits)
    (hBitsR : (sim'.simHCom.hcom.bank (1 - s')).bits = (sim.simHCom.hcom.bank (1 - s')).bits)
    (hTrSend : tr'.sCS = tr.sCS ∧ tr'.sCR = tr.sCR ∧ tr'.sDelta = tr.sDelta ∧
      tr'.sAlign0 = tr.sAlign0 ∧ tr'.sAlign1 = tr.sAlign1 ∧ tr'.sDBit = tr.sDBit ∧
      tr'.sE0 = tr.sE0 ∧ tr'.sE1 = tr.sE1 ∧ tr'.sOpenedCoin = tr.sOpenedCoin ∧
      tr'.sOpenedAlign = tr.sOpenedAlign ∧ tr'.sOpenedE = tr.sOpenedE ∧ tr'.pivot = tr.pivot)
    (hTapeA : st'.a = st.a)
    (hFOT : ∀ j k side, ((sim'.simFOT s' ⟨otId, j, k, side⟩).getD {}).senderMsgs =
      ((sim.simFOT s' ⟨otId, j, k, side⟩).getD {}).senderMsgs)
    (r' : ℕ) (hEffB : effB C κ s' otId ideal tr' st' r' = effB C κ s' otId ideal tr st r') :
    effY C c κ s' otId sim' ideal tr' st' r' = effY C c κ s' otId sim ideal tr st r' := by
  unfold effY; dsimp only; rw [hEffB, hFOT]; split_ifs
  · rfl
  · exact effA_congr_fields (sim₁ := sim') (sim₂ := sim) (congrFun (congrFun hAB _) _)
      (congrFun hBitsR _) rfl rfl
      hTrSend.1 hTrSend.2.1 hTrSend.2.2.1 hTrSend.2.2.2.1 hTrSend.2.2.2.2.1 hTrSend.2.2.2.2.2.1
      hTrSend.2.2.2.2.2.2.1 hTrSend.2.2.2.2.2.2.2.1 hTrSend.2.2.2.2.2.2.2.2.2.1
      hTrSend.2.2.2.2.2.2.2.2.2.2.1 hTrSend.2.2.2.2.2.2.2.2.2.2.2 hTapeA _ _

private theorem effZ_congr_recv_open {C : Finset (Fin 2)} {c κ : ℕ} {s' : Fin 2} {otId : ℕ}
    {sim' sim : ComOTSimState} {ideal : ComOTState} {tr' tr : SlotTrack} {st' st : SlotTape κ}
    (hEffU : effU s' otId ideal tr' st' = effU s' otId ideal tr st)
    (hTrZ : tr'.rAlign0 = tr.rAlign0 ∧ tr'.rAlign1 = tr.rAlign1 ∧ tr'.rAudSide = tr.rAudSide)
    (hEffY : ∀ r', effY C c κ s' otId sim' ideal tr' st' r' =
      effY C c κ s' otId sim ideal tr st r') :
    effZ C c κ s' otId sim' ideal tr' st' = effZ C c κ s' otId sim ideal tr st :=
  funext fun j' => by
    unfold effZ effBlockY; dsimp only; rw [hEffU, hTrZ.1, hTrZ.2.1, hTrZ.2.2]
    by_cases hj' : j' < majWidth κ
    · simp only [hj', ↓reduceIte]; exact congrArg (· ^^ _) (xorRange_congr fun k' _ => hEffY _)
    · simp only [hj', ↓reduceIte]

private theorem recvStep_unifBool_rhs {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack} {sender : Fin 2} {otId : ℕ}
    (simOf : Bool → ComOTSimState) (trOf : Bool → MidTrack)
    (hTrEq : ∀ v, updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.recvStep sender otId)))
      sim (simOf v) track = trOf v) :
    (ProbOracleComp.runWith (idealPureOracle C)
        (do let v ← ProbOracleComp.sample unifBool; return (ComOTNetR.ack, simOf v)) ideal).bind
      (fun ((rOut, s'), id') =>
        let tr' := updateTrack C (cap κ) (otCap κ) κ
          (.inr (.outer (.recvStep sender otId))) sim s' track
        (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
          ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ))) =
    unifBool.eval.bind fun v =>
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ (simOf v) ideal (trOf v) τ)) := by
  simp only [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure,
    PMF.bind_bind, PMF.pure_bind]
  exact congrArg (unifBool.eval.bind ·) (funext fun v => by rw [hTrEq v])

/-- Opening a non-user list `l0` on honest receiver `1 - sender` matches the `realBank` opened map
after `openSlot (1 - sender) l0 v`. -/
private theorem realBank_opened_update_nonUser {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    {sender : Fin 2} (hr : (1 - sender) ∉ C) (τ : FullTape (otCap κ) κ)
    {l0 : List ℕ} (hNU : l0.all (· < cap κ) = false) (v : Bool) :
    Function.update
        ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.hcom.bank (1 - sender)).opened
        l0 (some v) =
      fun l => if l.all (· < cap κ) then (ideal.hcomAnd.hcom.bank (1 - sender)).opened l
        else Function.update (sim.simHCom.hcom.bank (1 - sender)).opened l0 (some v) l := by
  funext l
  dsimp only [realOf]
  unfold realBank
  simp only [hr, ↓reduceIte]
  by_cases hl : l.all (· < cap κ) = true
  · simp only [hl, ↓reduceIte]
    rw [Function.update_of_ne (fun h => by rw [h, hNU] at hl; cases hl)]
    simp only [hl, ↓reduceIte]
  · simp only [hl, Bool.false_eq_true, ↓reduceIte]
    by_cases hEq : l = l0
    · simp [hEq]
    · simp only [Function.update_of_ne hEq, hl, Bool.false_eq_true, ↓reduceIte]

/-- All sender and pre-Stage-2 receiver `SlotTrack` fields agree between `tr'` and `tr`. -/
private def SlotTrack.RecvWireSame (tr' tr : SlotTrack) : Prop :=
  tr'.sCS = tr.sCS ∧ tr'.sCR = tr.sCR ∧ tr'.sDelta = tr.sDelta ∧ tr'.sAlign0 = tr.sAlign0 ∧
  tr'.sAlign1 = tr.sAlign1 ∧ tr'.sDBit = tr.sDBit ∧ tr'.sE0 = tr.sE0 ∧ tr'.sE1 = tr.sE1 ∧
  tr'.sOpenedCoin = tr.sOpenedCoin ∧ tr'.sOpenedAlign = tr.sOpenedAlign ∧
  tr'.sOpenedE = tr.sOpenedE ∧ tr'.pivot = tr.pivot ∧ tr'.rCoinSent = tr.rCoinSent ∧
  tr'.rAudited = tr.rAudited ∧ tr'.rAudSide = tr.rAudSide ∧ tr'.rAudB = tr.rAudB ∧
  tr'.rOpenedDelta = tr.rOpenedDelta ∧ tr'.rDelta = tr.rDelta ∧
  tr'.rOpenedD = tr.rOpenedD ∧ tr'.rDBit = tr.rDBit

private theorem SlotTrack.RecvWireSame.refl (tr : SlotTrack) : tr.RecvWireSame tr :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Simulator-state frame for honest-receiver wire-commit steps (`stage2Z`, `stage2Circ`
`xor` and `and` gates) that commit one scratch slot `slot` on `bank (1 - sender)` and only update
`recvPhase sender otId`, `(bank (1 - sender)).opened`, and `andSlots`. -/
private def ComOTSimState.WireCommitFrame (sim' sim : ComOTSimState) (sender : Fin 2)
    (otId slot : ℕ) : Prop :=
  sim'.simABits = sim.simABits ∧ sim'.simSentCoinR = sim.simSentCoinR ∧
  sim'.simSender = sim.simSender ∧ sim'.simFOT = sim.simFOT ∧
  (∀ s' ot', s' ≠ sender ∨ ot' ≠ otId → sim'.simRecv s' ot' = sim.simRecv s' ot') ∧
  (∀ p ≠ 1 - sender, sim'.simHCom.hcom.bank p = sim.simHCom.hcom.bank p) ∧
  (sim'.simHCom.hcom.bank (1 - sender)).cap = (sim.simHCom.hcom.bank (1 - sender)).cap ∧
  (sim'.simHCom.hcom.bank (1 - sender)).bits =
    Function.update (sim.simHCom.hcom.bank (1 - sender)).bits slot (some false) ∧
  (sim'.simHCom.hcom.bank (1 - sender)).comDelivered =
    (sim.simHCom.hcom.bank (1 - sender)).comDelivered ∧
  (sim'.simHCom.hcom.bank (1 - sender)).openDelivered =
    (sim.simHCom.hcom.bank (1 - sender)).openDelivered ∧
  (sim'.simHCom.hcom.bank (1 - sender)).aborted = (sim.simHCom.hcom.bank (1 - sender)).aborted

/-- Shared effective-tape invariance across honest-receiver wire-commit steps (`stage2Z` and
`stage2Circ`) that commit one scratch slot `slot` disjoint from every `uSlot` and preserve all
sender/pre-stage2 receiver track fields. -/
private theorem eff_eq_of_recv_wire_commit {C : Finset (Fin 2)} {c oc κ : ℕ}
    {sim sim' : ComOTSimState} {ideal : ComOTState} {track tr' : MidTrack}
    {sender : Fin 2} {otId slot : ℕ} (τ : FullTape oc κ)
    (hFrame : sim'.WireCommitFrame sim sender otId slot)
    (hSlotNeU : ∀ ot', uSlot c κ ot' ≠ slot)
    (hTrNe : ∀ s' ot', s' ≠ sender ∨ ot' ≠ otId → tr' s' ot' = track s' ot')
    (hTrSelf : (tr' sender otId).RecvWireSame (track sender otId)) :
    (∀ s' ot' r' b',
      effA C c κ s' ot' sim' ideal (tr' s' ot') (getSlotTape τ s' ot') r' b' =
        effA C c κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') r' b') ∧
    (∀ s' ot' p,
      effCS κ (tr' s' ot') (getSlotTape τ s' ot') p =
        effCS κ (track s' ot') (getSlotTape τ s' ot') p) ∧
    (∀ s' ot',
      effU s' ot' ideal (tr' s' ot') (getSlotTape τ s' ot') =
        effU s' ot' ideal (track s' ot') (getSlotTape τ s' ot')) ∧
    (∀ s' ot' r',
      effB C κ s' ot' ideal (tr' s' ot') (getSlotTape τ s' ot') r' =
        effB C κ s' ot' ideal (track s' ot') (getSlotTape τ s' ot') r') ∧
    (∀ s' ot' r',
      effY C c κ s' ot' sim' ideal (tr' s' ot') (getSlotTape τ s' ot') r' =
        effY C c κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') r') ∧
    (∀ s' ot', s' ≠ sender ∨ ot' ≠ otId →
      effZ C c κ s' ot' sim' ideal (tr' s' ot') (getSlotTape τ s' ot') =
        effZ C c κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot')) := by
  have hSimAB := hFrame.1
  have hSimFOT := hFrame.2.2.2.1
  have hBankNe := hFrame.2.2.2.2.2.1
  have hBankBitsSelf := hFrame.2.2.2.2.2.2.2.1
  have hA : ∀ s' ot' r' b',
      effA C c κ s' ot' sim' ideal (tr' s' ot') (getSlotTape τ s' ot') r' b' =
        effA C c κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') r' b' :=
    fun s' ot' r' b' => by
      have hBitsU : (sim'.simHCom.hcom.bank (1 - s')).bits (uSlot c κ ot') =
          (sim.simHCom.hcom.bank (1 - s')).bits (uSlot c κ ot') := by
        by_cases hqr : 1 - s' = 1 - sender
        · rw [hqr, hBankBitsSelf, Function.update_of_ne (hSlotNeU ot')]
        · rw [hBankNe (1 - s') hqr]
      by_cases hso : s' = sender ∧ ot' = otId
      · rcases hso with ⟨rfl, rfl⟩
        exact effA_congr_fields (sim₁ := sim') (sim₂ := sim) (by rw [hSimAB]) hBitsU rfl rfl
          hTrSelf.1 hTrSelf.2.1 hTrSelf.2.2.1 hTrSelf.2.2.2.1 hTrSelf.2.2.2.2.1
          hTrSelf.2.2.2.2.2.1 hTrSelf.2.2.2.2.2.2.1 hTrSelf.2.2.2.2.2.2.2.1
          hTrSelf.2.2.2.2.2.2.2.2.2.1 hTrSelf.2.2.2.2.2.2.2.2.2.2.1
          hTrSelf.2.2.2.2.2.2.2.2.2.2.2.1 rfl r' b'
      · rw [hTrNe s' ot' (not_and_or.mp hso)]
        exact effA_congr_fields (sim₁ := sim') (sim₂ := sim) (by rw [hSimAB]) hBitsU rfl rfl
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl r' b'
  have hCS : ∀ s' ot' p, effCS κ (tr' s' ot') (getSlotTape τ s' ot') p =
      effCS κ (track s' ot') (getSlotTape τ s' ot') p := fun s' ot' _ => by
    unfold effCS
    by_cases hso : s' = sender ∧ ot' = otId
    · rcases hso with ⟨rfl, rfl⟩
      rw [hTrSelf.1, hTrSelf.2.2.2.2.2.2.2.2.1]
    · rw [hTrNe s' ot' (not_and_or.mp hso)]
  have hU : ∀ s' ot', effU s' ot' ideal (tr' s' ot') (getSlotTape τ s' ot') =
      effU s' ot' ideal (track s' ot') (getSlotTape τ s' ot') := fun s' ot' => by
    unfold effU
    by_cases hso : s' = sender ∧ ot' = otId
    · rcases hso with ⟨rfl, rfl⟩
      rw [hTrSelf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hTrSelf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    · rw [hTrNe s' ot' (not_and_or.mp hso)]
  have hB : ∀ s' ot' r', effB C κ s' ot' ideal (tr' s' ot') (getSlotTape τ s' ot') r' =
      effB C κ s' ot' ideal (track s' ot') (getSlotTape τ s' ot') r' := fun s' ot' r' => by
    unfold effB
    dsimp only
    rw [hU s' ot']
    by_cases hso : s' = sender ∧ ot' = otId
    · rcases hso with ⟨rfl, rfl⟩
      rw [hTrSelf.2.2.2.2.2.2.2.2.2.2.2.2.1, hTrSelf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hTrSelf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hTrSelf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hTrSelf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hTrSelf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · rw [hTrNe s' ot' (not_and_or.mp hso)]
  have hY : ∀ s' ot' r',
      effY C c κ s' ot' sim' ideal (tr' s' ot') (getSlotTape τ s' ot') r' =
        effY C c κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') r' := fun s' ot' r' => by
    unfold effY
    dsimp only
    rw [hB s' ot' r', hSimFOT]
    split_ifs <;> [rfl; exact hA ..]
  have hZNe : ∀ s' ot', s' ≠ sender ∨ ot' ≠ otId →
      effZ C c κ s' ot' sim' ideal (tr' s' ot') (getSlotTape τ s' ot') =
        effZ C c κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') := fun s' ot' hne =>
    effZ_congr_recv_open (hU s' ot') (by rw [hTrNe s' ot' hne]; exact ⟨rfl, rfl, rfl⟩) (hY s' ot')
  exact ⟨hA, hCS, hU, hB, hY, hZNe⟩

/-- Honest-receiver `.commit` of an uncommitted non-user scratch slot updates only
`bank (1 - sender)`. -/
private theorem realHCom_stepInput_commit_nonUser {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {slot : ℕ} (hLt : slot < cap κ + otCap κ * comOTStride κ) (hGe : ¬(slot < cap κ))
    (hNone : (sim.simHCom.hcom.bank (1 - sender)).bits slot = none) (val : Bool)
    (τ : FullTape (otCap κ) κ) :
    HComAndState.stepInput (1 - sender) (.commit slot val)
      (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom =
      (none, ⟨⟨Function.update
        (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.hcom.bank (1 - sender)
        { (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.hcom.bank (1 - sender) with
          bits := Function.update
            ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.hcom.bank (1 - sender)).bits
            slot (some val) }⟩,
        (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.andSlots⟩) := by
  simp [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender,
    realOf, realBank, hr, (hInv.bankRel (1 - sender)).simCap, hLt, hGe, hNone]

/-- Shared `RealFlatState` frame for honest-receiver wire-commit steps (`stage2Z`, `stage2Circ`
`xor` and `and` gates) that commit one scratch slot `slot ≥ cap κ` with value `val`, optionally
update `opened` on `bank (1 - sender)` and `andSlots`, and advance `recvPhase` to `nextR`. -/
private theorem realOf_recv_wire_commit {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim sim' : ComOTSimState} {ideal : ComOTState} {track tr' : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId slot : ℕ} (hNeAb : sim.simRecv sender otId ≠ .aborted) (hSlotGe : ¬(slot < cap κ))
    (val : Bool) (nextR : RecvOTPhase) (op' : List ℕ → Option Bool)
    (andSlots' : Fin 2 → ℕ → AndSlotState) (τ : FullTape (otCap κ) κ)
    (hFrame : sim'.WireCommitFrame sim sender otId slot)
    (hSlotNeU : ∀ ot', uSlot (cap κ) κ ot' ≠ slot)
    (hOpEq : op' = ((realOf C (cap κ) (otCap κ) κ sim' ideal tr' τ).hcom.hcom.bank
      (1 - sender)).opened)
    (hAndEq : andSlots' = (realOf C (cap κ) (otCap κ) κ sim' ideal tr' τ).hcom.andSlots)
    (hTrNe : ∀ s' ot', s' ≠ sender ∨ ot' ≠ otId → tr' s' ot' = track s' ot')
    (hTrSelf : (tr' sender otId).RecvWireSame (track sender otId))
    (hZWire : ∀ w, w < recvWireLim κ (sim.simRecv sender otId) →
      (w < majWidth κ →
        effZ C (cap κ) κ sender otId sim' ideal (tr' sender otId) (getSlotTape τ sender otId) w =
          effZ C (cap κ) κ sender otId sim ideal (track sender otId)
            (getSlotTape τ sender otId) w) ∧
      (¬(w < majWidth κ) →
        effWire C (cap κ) κ sender otId sim' ideal (tr' sender otId) (getSlotTape τ sender otId) w =
          effWire C (cap κ) κ sender otId sim ideal (track sender otId)
            (getSlotTape τ sender otId) w))
    (hSlotBit : effScratchBit C (cap κ) (otCap κ) κ sim' ideal tr' τ (1 - sender) slot = val)
    (hPhSelf : nextR = realRecvPhase C (cap κ) κ sender otId sim' ideal (tr' sender otId)
      (getSlotTape τ sender otId)) :
    let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
    let r := 1 - sender
    let b' : HComState := { real.hcom.hcom.bank r with
      bits := Function.update (real.hcom.hcom.bank r).bits slot (some val)
      opened := op' }
    (⟨real.hyb.setRecv sender otId nextR,
      ⟨⟨Function.update real.hcom.hcom.bank r b'⟩, andSlots'⟩, real.fot⟩ : RealFlatState) =
      realOf C (cap κ) (otCap κ) κ sim' ideal tr' τ := by
  intro real r b'
  have hSimCR := hFrame.2.1
  have hSimS := hFrame.2.2.1
  have hSimFOT := hFrame.2.2.2.1
  have hSimRNe := hFrame.2.2.2.2.1
  have hBankNe := hFrame.2.2.2.2.2.1
  have hBankSelfMeta := hFrame.2.2.2.2.2.2
  obtain ⟨hA, hCS, hU, hB, hY, hZNe⟩ := eff_eq_of_recv_wire_commit τ hFrame hSlotNeU hTrNe hTrSelf
  have hScrOther : ∀ p id, ¬(id < cap κ) → ((sim.simHCom.hcom.bank p).bits id).isSome = true →
      p ∉ C → effScratchBit C (cap κ) (otCap κ) κ sim' ideal tr' τ p id =
        effScratchBit C (cap κ) (otCap κ) κ sim ideal track τ p id := fun p id hid hIs hpC => by
    have hlt := (hInv.bankRel p).simBitsLt id hIs
    have hGe : cap κ ≤ id := by omega
    unfold effScratchBit effScratchOff
    dsimp only
    have hInWire (h1 : ¬slotOff (cap κ) κ id < 4 * numPairs κ)
        (h2 : ¬slotOff (cap κ) κ id < 5 * numPairs κ)
        (h3 : ¬slotOff (cap κ) κ id < 9 * numPairs κ)
        (h5 : ¬slotOff (cap κ) κ id = 9 * numPairs κ)
        (hpEq : 1 - p = sender) (hotEq : slotOTId (cap κ) κ id = otId) :
        slotOff (cap κ) κ id - (9 * numPairs κ + 1) < recvWireLim κ (sim.simRecv sender otId) := by
      by_contra hGeW
      have hOcc := (hInv.bankRel p).honestScratchBits hpC id hGe hlt false (by
        unfold scratchOcc
        simp only [h1, h2, h3, h5, ↓reduceIte, hotEq, hpEq]
        cases hph : sim.simRecv sender otId with
        | aborted => exact absurd hph hNeAb
        | _ =>
          rw [hph] at hGeW
          simp [hGeW])
      rw [hIs] at hOcc
      cases hOcc
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact hA ..
    · exact hCS ..
    · exact hB ..
    · exact hY ..
    · exact hU ..
    · by_cases hso : (1 - p) = sender ∧ slotOTId (cap κ) κ id = otId
      · rcases hso with ⟨hpEq, hotEq⟩
        rw [hpEq, hotEq]
        exact (hZWire _ (hInWire h1 h2 h3 h5 hpEq hotEq)).1 (by omega)
      · exact congrFun (hZNe _ _ (not_and_or.mp hso)) _
    · by_cases hso : (1 - p) = sender ∧ slotOTId (cap κ) κ id = otId
      · rcases hso with ⟨hpEq, hotEq⟩
        rw [hpEq, hotEq]
        exact (hZWire _ (hInWire h1 h2 h3 h5 hpEq hotEq)).2 (by omega)
      · unfold effWire
        rw [hZNe _ _ (not_and_or.mp hso)]
  rw [RealFlatState.mk.injEq]
  refine ⟨?_, (HComAndState.mk.injEq ..).mpr ⟨?_, hAndEq⟩, ?_⟩
  · dsimp only [real, realOf, ComOTHybridState.setRecv]
    rw [ComOTHybridState.mk.injEq]
    refine ⟨rfl, rfl, rfl, hSimCR.symm, ?_, ?_⟩
    · funext s' ot'
      unfold realSenderPhase realSenderData
      dsimp only
      simp only [hSimS, hA, hCS]
    · funext s' ot'
      by_cases hEq : s' = sender ∧ ot' = otId
      · rcases hEq with ⟨rfl, rfl⟩
        simp [hPhSelf]
      · have hne : s' ≠ sender ∨ ot' ≠ otId := not_and_or.mp hEq
        have hUpd : Function.update (fun s ot => realRecvPhase C (cap κ) κ s ot sim ideal
              (track s ot) (getSlotTape τ s ot)) sender
            (Function.update (fun ot => realRecvPhase C (cap κ) κ sender ot sim ideal
              (track sender ot) (getSlotTape τ sender ot)) otId nextR) s' ot' =
            realRecvPhase C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') :=
          update₂_of_ne _ sender s' otId ot' _ hne
        rw [hUpd]
        unfold realRecvPhase realRecvData effWire
        dsimp only
        simp only [hSimRNe s' ot' hne, hB, hY, hU, hZNe s' ot' hne]
  · rw [HCom2State.mk.injEq]
    funext p
    by_cases hpr : p = r
    · subst hpr
      rw [Function.update_self]
      dsimp only [b', real, realOf]
      have hBits : Function.update (realBank C (cap κ) (otCap κ) κ sim ideal track τ r).bits slot
          (some val) = (realBank C (cap κ) (otCap κ) κ sim' ideal tr' τ r).bits := by
        funext id
        unfold realBank
        simp only [r, hr, ↓reduceIte, hBankSelfMeta.2.1]
        by_cases hEq : id = slot
        · subst hEq
          simp [hSlotGe, hSlotBit]
        · rw [Function.update_of_ne hEq, Function.update_of_ne hEq]
          by_cases hid : id < cap κ
          · simp [hid]
          · simp only [hid, ↓reduceIte]
            by_cases hIs : ((sim.simHCom.hcom.bank (1 - sender)).bits id).isSome = true
            · simp only [hIs, ↓reduceIte, Option.some.injEq]
              exact (hScrOther r id hid hIs hr).symm
            · simp only [hIs, Bool.false_eq_true, ↓reduceIte]
      have hOpEq' : op' = (realBank C (cap κ) (otCap κ) κ sim' ideal tr' τ r).opened := hOpEq
      have hM : (realBank C (cap κ) (otCap κ) κ sim ideal track τ r).cap =
            (realBank C (cap κ) (otCap κ) κ sim' ideal tr' τ r).cap ∧
          (realBank C (cap κ) (otCap κ) κ sim ideal track τ r).comDelivered =
            (realBank C (cap κ) (otCap κ) κ sim' ideal tr' τ r).comDelivered ∧
          (realBank C (cap κ) (otCap κ) κ sim ideal track τ r).openDelivered =
            (realBank C (cap κ) (otCap κ) κ sim' ideal tr' τ r).openDelivered ∧
          (realBank C (cap κ) (otCap κ) κ sim ideal track τ r).aborted =
            (realBank C (cap κ) (otCap κ) κ sim' ideal tr' τ r).aborted := by
        simp [realBank, r, hr, hBankSelfMeta.1, hBankSelfMeta.2.2.1, hBankSelfMeta.2.2.2.1,
          hBankSelfMeta.2.2.2.2]
      cases hB1 : realBank C (cap κ) (otCap κ) κ sim ideal track τ r
      cases hB2 : realBank C (cap κ) (otCap κ) κ sim' ideal tr' τ r
      rw [hB1, hB2] at hBits hM
      rw [hB2] at hOpEq'
      simp only [HComState.mk.injEq]
      exact ⟨hM.1, hBits, hM.2.1, hOpEq', hM.2.2.1, hM.2.2.2⟩
    · rw [Function.update_of_ne hpr]
      dsimp only [real, realOf]
      unfold realBank
      by_cases hpC : p ∈ C
      · simp [hpC, hBankNe p hpr]
      · simp only [hpC, ↓reduceIte, hBankNe p hpr, HComState.mk.injEq, true_and, and_true]
        funext id
        by_cases hid : id < cap κ
        · simp [hid]
        · simp only [hid, ↓reduceIte]
          by_cases hIs : ((sim.simHCom.hcom.bank p).bits id).isSome = true
          · simp only [hIs, ↓reduceIte, Option.some.injEq]
            exact (hScrOther p id hid hIs hpC).symm
          · simp only [hIs, Bool.false_eq_true, ↓reduceIte]
  · funext dir sid
    dsimp only [real, realOf]
    unfold realFotEntry
    simp only [hSimFOT, hA, hB]

/-- Updating `wireVals` at the frontier wire `n` inside `realRecvData` advances the wire prefix
count from `n` to `n + 1` (used in `stage2Z` and `stage2Circ`). -/
private theorem realRecvData_wireVals_succ {C : Finset (Fin 2)} {c κ : ℕ} {sender : Fin 2}
    {otId n : ℕ} {sim sim' : ComOTSimState} {ideal : ComOTState} {tr tr' : SlotTrack}
    {t : SlotTape κ} {d : SimRecvData} {val : Bool}
    (hB : ∀ r', effB C κ sender otId ideal tr' t r' = effB C κ sender otId ideal tr t r')
    (hY : ∀ r', effY C c κ sender otId sim' ideal tr' t r' =
      effY C c κ sender otId sim ideal tr t r')
    (hU : effU sender otId ideal tr' t = effU sender otId ideal tr t)
    (hWPrev : ∀ w < n, effWire C c κ sender otId sim' ideal tr' t w =
      effWire C c κ sender otId sim ideal tr t w)
    (hWN : effWire C c κ sender otId sim' ideal tr' t n = val) :
    let rd := realRecvData C c κ sender otId sim ideal tr t d (numRots κ) (numRots κ) true n
    { rd with wireVals := Function.update rd.wireVals n val } =
      realRecvData C c κ sender otId sim' ideal tr' t d (numRots κ) (numRots κ) true (n + 1) := by
  unfold realRecvData
  dsimp only
  congr 1
  · funext r'
    split_ifs <;> [exact (hB r').symm; rfl]
  · funext r'
    split_ifs <;> [exact (hY r').symm; rfl]
  · exact hU.symm
  · funext w
    by_cases hw : w = n
    · subst hw
      simp [hWN]
    · rw [Function.update_of_ne hw]
      by_cases hlt : w < n
      · simp [hlt, show w < n + 1 by omega, hWPrev w hlt]
      · simp [hlt, show ¬(w < n + 1) by omega]

end Cslib.Crypto.Protocols.UC
