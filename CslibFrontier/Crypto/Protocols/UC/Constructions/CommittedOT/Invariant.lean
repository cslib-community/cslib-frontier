/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MidMachine
-- Internal CommittedOT proof modules: reads unexposed definitions and private proof lemmas.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Protocol
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Simulator
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Steps
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Tape
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MidMachine

/-!
# Shared Invariant `midInv` and Algebraic Soundness Consequences

This internal proof-support module defines the inductive state invariant `midInv` of
`comOTMidMachine cap otCap κ C` (`True` on `.escaped`, factored into `HComRel`, `FotRel`,
`SenderSlotInv`, `RecvSlotInv`, and `realOpenedXor` on `.good`), proves `midInv_init`, and
derives the two core algebraic soundness theorems used by Hop 1 and Hop 2:

* `effBlockA_eq_target`: pivot-solving cancellation on `openAlign` and `deliverD`.
* `sender_waitFinal_sound`: passing `verifyZ` + `verifyCirc` + `waitFinal` against a corrupt
  receiver (`r ∈ C, s ∉ C`) on a `.good` state forces `rBank.bits slotOut = some z_ideal`.
* `recv_finish_sound`: passing `auditStep` + `stage2Z` + `stage2Circ` + `stage6Finish` for an
  honest receiver (`r ∉ C`, for both `s ∈ C` and `s ∉ C`) on a `.good` state forces
  `effWire outWire ^^ (if c then e1 else e0) = z_ideal`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Phase progress counters for honest scratch-slot occupancy -/

/-- Number of candidate ROT pairs `(a0Slot, a1Slot)` committed by honest sender phase `ph`. -/
private def senderRotLim (κ : ℕ) : SimSenderPhase → ℕ
  | .idle => 0
  | .rotSend _ idx => idx
  | _ => numRots κ

/-- Number of Blum coin commitments `cSSlot` committed by honest sender phase `ph`. -/
private def senderCSLim (κ : ℕ) : SimSenderPhase → ℕ
  | .idle | .rotSend _ _ | .waitRecvRot _ _ => 0
  | .coinCommit _ idx => idx
  | _ => numPairs κ

/-- Number of candidate ROT choice slots `bSlot` committed by honest receiver phase `ph`. -/
private def recvBLim (κ : ℕ) : SimRecvPhase → ℕ
  | .idle => 0
  | .rotChoose _ idx => idx
  | _ => numRots κ

/-- Number of candidate ROT output slots `ySlot` committed by honest receiver phase `ph`. -/
private def recvYLim (κ : ℕ) : SimRecvPhase → ℕ
  | .idle | .rotChoose _ _ => 0
  | .rotRecv _ idx => idx
  | _ => numRots κ

/-- Whether `uSlot` has been committed by honest receiver phase `ph`. -/
private def recvULim : SimRecvPhase → Bool
  | .idle | .rotChoose _ _ | .rotRecv _ _ | .waitCoinS _ _ | .coinSend _ _
  | .auditStep _ _ | .stage1Init _ => false
  | _ => true

/-- Number of majority-circuit wires (`0..m-1` inputs + `m+g` gate outputs) committed by `ph`. -/
private def recvWireLim (κ : ℕ) : SimRecvPhase → ℕ
  | .idle | .rotChoose _ _ | .rotRecv _ _ | .waitCoinS _ _ | .coinSend _ _
  | .auditStep _ _ | .stage1Init _ | .stage1Delta _ _ => 0
  | .stage2Z _ j => j
  | .stage2Circ _ g => majWidth κ + g
  | _ => majWidth κ + (majCircuit κ).gates.length

/-- Number of `verifyZ` blocks checked by honest sender phase `ph`. -/
private def senderVerZLim (κ : ℕ) : SimSenderPhase → ℕ
  | .verifyZ _ j => j
  | .verifyCirc _ _ | .waitD _ | .waitFinal _ _ _ _ | .done _ _ => majWidth κ
  | _ => 0

/-- Number of `verifyCirc` gates checked by honest sender phase `ph`. -/
private def senderVerCircLim (κ : ℕ) : SimSenderPhase → ℕ
  | .verifyCirc _ g => g
  | .waitD _ | .waitFinal _ _ _ _ | .done _ _ => (majCircuit κ).gates.length
  | _ => 0

/-- Extract `SimSenderData` from any active non-terminal `SimSenderPhase`. -/
private def SimSenderPhase.data? : SimSenderPhase → Option SimSenderData
  | .rotSend d _ | .waitRecvRot d _ | .coinCommit d _ | .waitCoinR d _ | .coinOpen d _
  | .auditVerify d _ | .waitDelta d _ | .openAlign d _ | .verifyZ d _ | .verifyCirc d _
  | .waitD d | .waitFinal d _ _ _ => some d
  | .idle | .done _ _ | .aborted => none

/-- Extract `SimRecvData` from any active non-terminal `SimRecvPhase`. -/
private def SimRecvPhase.data? : SimRecvPhase → Option SimRecvData
  | .rotChoose d _ | .rotRecv d _ | .waitCoinS d _ | .coinSend d _ | .auditStep d _
  | .stage1Init d | .stage1Delta d _ | .stage2Z d _ | .stage2Circ d _
  | .stage6OpenD d | .stage6Finish d => some d
  | .idle | .done _ _ _ | .aborted => none

/-- Ordinal stage number of `SimSenderPhase` (`0` = idle, `13` = done, `14` = aborted). -/
private def SimSenderPhase.stage : SimSenderPhase → ℕ
  | .idle => 0 | .rotSend _ _ => 1 | .waitRecvRot _ _ => 2 | .coinCommit _ _ => 3
  | .waitCoinR _ _ => 4 | .coinOpen _ _ => 5 | .auditVerify _ _ => 6 | .waitDelta _ _ => 7
  | .openAlign _ _ => 8 | .verifyZ _ _ => 9 | .verifyCirc _ _ => 10 | .waitD _ => 11
  | .waitFinal _ _ _ _ => 12 | .done _ _ => 13 | .aborted => 14

/-- Ordinal stage number of `SimRecvPhase` (`0` = idle, `12` = done, `13` = aborted). -/
private def SimRecvPhase.stage : SimRecvPhase → ℕ
  | .idle => 0 | .rotChoose _ _ => 1 | .rotRecv _ _ => 2 | .waitCoinS _ _ => 3
  | .coinSend _ _ => 4 | .auditStep _ _ => 5 | .stage1Init _ => 6 | .stage1Delta _ _ => 7
  | .stage2Z _ _ => 8 | .stage2Circ _ _ => 9 | .stage6OpenD _ => 10 | .stage6Finish _ => 11
  | .done _ _ _ => 12 | .aborted => 13

/-- Expected occupancy of honest party `p`'s scratch slot at `(otId, off)` (`none` if aborted). -/
private def scratchOcc (κ : ℕ) (sPh : SimSenderPhase) (rPh : SimRecvPhase) (off : ℕ) :
    Option Bool :=
  if off < 4 * numPairs κ then
    match sPh with | .aborted => none | _ => some (decide (off / 2 < senderRotLim κ sPh))
  else if off < 5 * numPairs κ then
    match sPh with
    | .aborted => none
    | _ => some (decide (off - 4 * numPairs κ < senderCSLim κ sPh))
  else if off < 9 * numPairs κ then
    match rPh with
    | .aborted => none
    | _ =>
      let rel := off - 5 * numPairs κ
      if rel % 2 = 0 then some (decide (rel / 2 < recvBLim κ rPh))
      else some (decide (rel / 2 < recvYLim κ rPh))
  else if off = 9 * numPairs κ then
    match rPh with | .aborted => none | _ => some (recvULim rPh)
  else
    match rPh with
    | .aborted => none
    | _ => some (decide (off - (9 * numPairs κ + 1) < recvWireLim κ rPh))

/-! ### Factored invariant structures (`HComRel`, `FotRel`, `SenderSlotInv`, `RecvSlotInv`) -/

/-- Coupling between `sim.simHCom` (capacity `c + oc * comOTStride κ`) and `ideal.hcomAnd`
(capacity `c`) for party `p : Fin 2`. -/
private structure BankRel (C : Finset (Fin 2)) (c oc κ : ℕ) (p : Fin 2)
    (sim : ComOTSimState) (ideal : ComOTState) : Prop where
  simCap : (sim.simHCom.hcom.bank p).cap = c + oc * comOTStride κ
  idealCap : (ideal.hcomAnd.hcom.bank p).cap = c
  abortedEq : (sim.simHCom.hcom.bank p).aborted = (ideal.hcomAnd.hcom.bank p).aborted
  comDelUser : ∀ id < c,
    (sim.simHCom.hcom.bank p).comDelivered id = (ideal.hcomAnd.hcom.bank p).comDelivered id
  openDelUser : ∀ ids, ids.all (· < c) = true →
    (sim.simHCom.hcom.bank p).openDelivered ids = (ideal.hcomAnd.hcom.bank p).openDelivered ids
  simBitsLt : ∀ id, ((sim.simHCom.hcom.bank p).bits id).isSome = true →
    id < c + oc * comOTStride κ
  idealBitsLt : ∀ id, ((ideal.hcomAnd.hcom.bank p).bits id).isSome = true → id < c
  comDelBits : ∀ id, (sim.simHCom.hcom.bank p).comDelivered id = true →
    ((sim.simHCom.hcom.bank p).bits id).isSome = true
  openDelOpened : ∀ ids, (sim.simHCom.hcom.bank p).openDelivered ids = true →
    ((sim.simHCom.hcom.bank p).opened ids).isSome = true
  idealComDelBits : ∀ id, (ideal.hcomAnd.hcom.bank p).comDelivered id = true →
    ((ideal.hcomAnd.hcom.bank p).bits id).isSome = true
  idealOpenDelOpened : ∀ ids, (ideal.hcomAnd.hcom.bank p).openDelivered ids = true →
    ((ideal.hcomAnd.hcom.bank p).opened ids).isSome = true
  idealOpenedXor : ∀ ids v, (ideal.hcomAnd.hcom.bank p).opened ids = some v →
    (ideal.hcomAnd.hcom.bank p).allCommitted ids = true ∧
      v = xorBits (ideal.hcomAnd.hcom.bank p).bits ids
  corruptBits : p ∈ C → ∀ id < c,
    (sim.simHCom.hcom.bank p).bits id = (ideal.hcomAnd.hcom.bank p).bits id
  corruptOpened : p ∈ C → ∀ ids, ids.all (· < c) = true →
    (sim.simHCom.hcom.bank p).opened ids = (ideal.hcomAnd.hcom.bank p).opened ids
  corruptOpenedXor : p ∈ C → ∀ ids v, (sim.simHCom.hcom.bank p).opened ids = some v →
    (sim.simHCom.hcom.bank p).allCommitted ids = true ∧
      v = xorBits (sim.simHCom.hcom.bank p).bits ids
  corruptAndHolds : p ∈ C → ∀ idD idA idB,
    (sim.simHCom.andSlots p idD = .pending idA idB ∨
      sim.simHCom.andSlots p idD = .verified idA idB) →
    sim.simHCom.andHolds p idA idB idD = true
  corruptAndUser : p ∈ C → ∀ idD < c,
    (sim.simHCom.andSlots p idD = ideal.hcomAnd.andSlots p idD ∧
      ∀ idA idB, (sim.simHCom.andSlots p idD = .pending idA idB ∨
        sim.simHCom.andSlots p idD = .verified idA idB) → idA < c ∧ idB < c) ∨
    (ideal.hcomAnd.andSlots p idD = .idle ∧
      ∃ idA idB, ¬(idA < c ∧ idB < c) ∧
        (sim.simHCom.andSlots p idD = .pending idA idB ∨
          sim.simHCom.andSlots p idD = .verified idA idB))
  honestBitsSub : p ∉ C → ∀ id < c,
    ((sim.simHCom.hcom.bank p).bits id).isSome = true →
    ((ideal.hcomAnd.hcom.bank p).bits id).isSome = true
  honestOpenedSub : p ∉ C → ∀ ids v, ids.all (· < c) = true →
    (sim.simHCom.hcom.bank p).opened ids = some v →
    (ideal.hcomAnd.hcom.bank p).opened ids = some v
  honestAndUser : p ∉ C → ∀ idD < c,
    (∀ idA idB, sim.simHCom.andSlots p idD = .verified idA idB ↔
      ideal.hcomAnd.andSlots p idD = .verified idA idB) ∧
    (sim.simHCom.andSlots p idD = .aborted ↔ ideal.hcomAnd.andSlots p idD = .aborted) ∧
    (∀ idA idB, sim.simHCom.andSlots p idD = .pending idA idB →
      ideal.hcomAnd.andSlots p idD = .pending idA idB)
  honestScratchBits : p ∉ C → ∀ id, c ≤ id → id < c + oc * comOTStride κ →
    let otId := slotOTId c κ id
    let off := slotOff c κ id
    ∀ exp, scratchOcc κ (sim.simSender p otId) (sim.simRecv (1 - p) otId) off = some exp →
      ((sim.simHCom.hcom.bank p).bits id).isSome = exp

/-- Dynamic `fot Bool` invariants for direction `dir : Fin 2` and session `sid : ComOTSid`. -/
private structure FotRel (C : Finset (Fin 2)) (c oc κ : ℕ) (sim : ComOTSimState)
    (track : MidTrack) : Prop where
  delNotAborted : ∀ dir sid, let st := (sim.simFOT dir sid).getD {}
    st.delivered = true → st.aborted = false
  delHasBoth : ∀ dir sid, let st := (sim.simFOT dir sid).getD {}
    st.delivered = true → st.senderMsgs.isSome = true ∧ st.receiverChoice.isSome = true
  honestSenderInRange : ∀ dir, dir ∉ C → ∀ sid,
    sid.otId < oc → sid.block < majWidth κ → sid.idx < privRep κ →
    sim.simSender dir sid.otId ≠ .aborted →
    ((sim.simFOT dir sid).getD {}).senderMsgs.isSome =
      decide (rotIdx κ sid.block sid.idx sid.side < senderRotLim κ (sim.simSender dir sid.otId))
  honestSenderOutOfRange : ∀ dir, dir ∉ C → ∀ sid,
    ¬(sid.otId < oc ∧ sid.block < majWidth κ ∧ sid.idx < privRep κ) →
    ((sim.simFOT dir sid).getD {}).senderMsgs = none
  honestRecvInRange : ∀ dir, (1 - dir) ∉ C → ∀ sid,
    sid.otId < oc → sid.block < majWidth κ → sid.idx < privRep κ →
    sim.simRecv dir sid.otId ≠ .aborted →
    (((sim.simFOT dir sid).getD {}).receiverChoice.isSome =
      decide (rotIdx κ sid.block sid.idx sid.side < recvBLim κ (sim.simRecv dir sid.otId))) ∧
    (rotIdx κ sid.block sid.idx sid.side < recvBLim κ (sim.simRecv dir sid.otId) →
      (sim.simFOT dir sid).isSome = true)
  honestRecvOutOfRange : ∀ dir, (1 - dir) ∉ C → ∀ sid,
    ¬(sid.otId < oc ∧ sid.block < majWidth κ ∧ sid.idx < privRep κ) →
    ((sim.simFOT dir sid).getD {}).receiverChoice = none
  corruptRecvDeliveredABit : ∀ dir, dir ∉ C → (1 - dir) ∈ C → ∀ sid,
    sid.otId < oc → sid.block < majWidth κ → sid.idx < privRep κ →
    ∀ msgs β, ((sim.simFOT dir sid).getD {}).delivered = true →
      ((sim.simFOT dir sid).getD {}).senderMsgs = some msgs →
      ((sim.simFOT dir sid).getD {}).receiverChoice = some β →
      sim.simABits dir sid.otId (rotIdx κ sid.block sid.idx sid.side) β = some (msgs.select β)
  simABitsKnown : ∀ dir, dir ∉ C → ∀ otId < oc, ∀ j < majWidth κ, ∀ k < privRep κ, ∀ side β,
    (sim.simABits dir otId (rotIdx κ j k side) β).isSome = true →
    let tr := track dir otId
    let pIdx := pairIdx κ j k
    let aud := tr.sCS pIdx ^^ tr.sCR pIdx
    ((1 - dir) ∈ C ∧
      ((sim.simFOT dir ⟨otId, j, k, side⟩).getD {}).senderMsgs.isSome = true ∧
      ((sim.simFOT dir ⟨otId, j, k, side⟩).getD {}).receiverChoice = some β) ∨
    (pIdx < tr.sOpenedCoin ∧
      (side = aud ∨
        ((1 - dir) ∈ C ∧ side = !aud ∧
          β = ((sim.simHCom.hcom.bank (1 - dir)).bits (bSlot c κ otId j k side)).getD false)))

/-- Per-slot invariant for an honest sender `sender ∉ C` at `otId < oc`. -/
private structure SenderSlotInv (C : Finset (Fin 2)) (c oc κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (sim : ComOTSimState) (ideal : ComOTState) (track : MidTrack) : Prop where
  annMatch : ∀ sub, sim.simSenderAnn sender otId = some sub →
    (ideal.otSlots sender otId).senderSub = some sub ∧
      sub.slot0 < c ∧ sub.slot1 < c ∧ sub.slotOut < c ∧
      ((ideal.hcomAnd.hcom.bank sender).bits sub.slot0).isSome = true ∧
      ((ideal.hcomAnd.hcom.bank sender).bits sub.slot1).isSome = true
  idealSubValid : ∀ sub, (ideal.otSlots sender otId).senderSub = some sub →
    sub.slot0 < c ∧ sub.slot1 < c ∧ sub.slotOut < c ∧
      ((ideal.hcomAnd.hcom.bank sender).bits sub.slot0).isSome = true ∧
      ((ideal.hcomAnd.hcom.bank sender).bits sub.slot1).isSome = true
  idleIff : sim.simSender sender otId = .idle ↔ sim.simSenderAnn sender otId = none
  dataSub : ∀ d, (sim.simSender sender otId).data? = some d →
    (ideal.otSlots sender otId).senderSub = some ⟨d.slot0, d.slot1, d.slotOut⟩
  doneIff : ∀ slotC slotOut, sim.simSender sender otId = .done slotC slotOut ↔
    (ideal.otSlots sender otId).senderDelivered = true ∧
      (∃ sSub, (ideal.otSlots sender otId).senderSub = some sSub ∧ sSub.slotOut = slotOut) ∧
      (∃ rSub, (ideal.otSlots sender otId).recvSub = some rSub ∧ rSub.slotC = slotC)
  delHasSub : (ideal.otSlots sender otId).senderDelivered = true →
    (ideal.otSlots sender otId).senderSub.isSome = true ∧
      (ideal.otSlots sender otId).recvSub.isSome = true
  abortedIff : sim.simSender sender otId = .aborted ↔
    (ideal.otSlots sender otId).senderAborted = true
  notBothDoneAborted : (ideal.otSlots sender otId).senderDelivered = true →
    (ideal.otSlots sender otId).senderAborted = false
  idxBounds : match sim.simSender sender otId with
    | .rotSend _ idx | .waitRecvRot _ idx => idx < numRots κ
    | .coinCommit _ idx | .waitCoinR _ idx | .coinOpen _ idx
    | .auditVerify _ idx | .waitDelta _ idx => idx < numPairs κ
    | .openAlign _ j => 1 ≤ j ∧ j < majWidth κ
    | .verifyZ _ j => j < majWidth κ
    | .verifyCirc _ g => g < (majCircuit κ).gates.length
    | .waitFinal _ slotC _ _ => slotC < c
    | _ => True
  sOpenedCoinEq :
    let tr := track sender otId
    match sim.simSender sender otId with
    | .idle | .rotSend _ _ | .waitRecvRot _ _ | .coinCommit _ _ | .waitCoinR _ _ =>
      tr.sOpenedCoin = 0
    | .coinOpen _ idx => tr.sOpenedCoin = idx
    | .aborted => tr.sOpenedCoin ≤ numPairs κ
    | _ => tr.sOpenedCoin = numPairs κ
  sOpenedAlignEq :
    let tr := track sender otId
    match sim.simSender sender otId with
    | .idle | .rotSend _ _ | .waitRecvRot _ _ | .coinCommit _ _ | .waitCoinR _ _
    | .coinOpen _ _ | .auditVerify _ _ | .waitDelta _ _ => tr.sOpenedAlign = 1
    | .openAlign _ j => tr.sOpenedAlign = j
    | .aborted => 1 ≤ tr.sOpenedAlign ∧ tr.sOpenedAlign ≤ majWidth κ
    | _ => tr.sOpenedAlign = majWidth κ
  sOpenedEEq :
    let tr := track sender otId
    match sim.simSender sender otId with
    | .waitFinal _ _ _ _ | .done _ _ => tr.sOpenedE = true
    | .aborted => True
    | _ => tr.sOpenedE = false
  sAlignZero : (track sender otId).sAlign0 0 = false ∧ (track sender otId).sAlign1 0 = false
  trackDataMatch : ∀ d, (sim.simSender sender otId).data? = some d →
    let tr := track sender otId
    (∀ pIdx < tr.sOpenedCoin, d.cSBits pIdx = tr.sCS pIdx) ∧
    (∀ pIdx, (match sim.simSender sender otId with
        | .waitCoinR _ idx => pIdx < idx
        | ph => 5 ≤ ph.stage ∧ pIdx < numPairs κ) → d.cRBits pIdx = tr.sCR pIdx) ∧
    (∀ pIdx, (match sim.simSender sender otId with
        | .waitDelta _ idx => pIdx < idx
        | ph => 8 ≤ ph.stage ∧ pIdx < numPairs κ) →
      d.deltaBits pIdx = tr.sDelta pIdx ∧
      let (j, k) := decodePair κ pIdx
      let sSide := trSurv κ tr j k
      (sim.simHCom.hcom.bank (1 - sender)).opened [bSlot c κ otId j k sSide, uSlot c κ otId] =
        some (tr.sDelta pIdx)) ∧
    d.align0 0 = false ∧ d.align1 0 = false ∧
    tr.sAlign0 0 = false ∧ tr.sAlign1 0 = false ∧
    (∀ j, 1 ≤ j → j < tr.sOpenedAlign → d.align0 j = tr.sAlign0 j ∧ d.align1 j = tr.sAlign1 j)
  waitFinalMatch : ∀ d slotC e0 e1, sim.simSender sender otId = .waitFinal d slotC e0 e1 →
    let tr := track sender otId
    let r := 1 - sender
    let rBank := sim.simHCom.hcom.bank r
    tr.sE0 = e0 ∧ tr.sE1 = e1 ∧
    rBank.opened (dOpenList c κ otId slotC) = some tr.sDBit ∧
    (r ∈ C →
      (ideal.otSlots sender otId).recvSub = some ⟨slotC, d.slotOut⟩ ∧
      (ideal.otSlots sender otId).recvDelivered = true ∧
      ∃ z, (ideal.otSlots sender otId).outputBit = some z ∧
        (rBank.bits slotC).isSome = true ∧
        let cBit := (rBank.bits slotC).getD false
        (if cBit then e1 else e0) = (simBlockABranch c κ sender otId 0 d sim ^^ z)) ∧
    (r ∉ C →
      (ideal.otSlots sender otId).recvSub = some ⟨slotC, d.slotOut⟩ ∧
      (rBank.opened (finalCheckList c κ otId d.slotOut slotC e0 e1) = some e0 →
        (ideal.otSlots sender otId).recvDelivered = true ∧
        ∃ z, (ideal.otSlots sender otId).outputBit = some z ∧
          (ideal.hcomAnd.hcom.bank r).bits d.slotOut = some z))
  -- Corrupt-receiver (`r ∈ C`) cut-and-choose & soundness invariants
  noEscapeRecv : (1 - sender) ∈ C → escapeRecv κ (track sender otId) = false
  afterWaitRecvRot : (1 - sender) ∈ C →
    ∀ j < majWidth κ, ∀ k < privRep κ, ∀ side,
      ((match sim.simSender sender otId with
        | .waitRecvRot _ idx => rotIdx κ j k side < idx
        | ph => 3 ≤ ph.stage ∧ ph ≠ .aborted) ∨
        0 < (track sender otId).sOpenedCoin) →
      ((sim.simHCom.hcom.bank (1 - sender)).bits (bSlot c κ otId j k side)).isSome = true ∧
      ((sim.simHCom.hcom.bank (1 - sender)).bits (ySlot c κ otId j k side)).isSome = true
  rFailedAnyWitness : (1 - sender) ∈ C → (track sender otId).rFailedAny = true →
    ∃ pIdx < (track sender otId).sOpenedCoin,
      let tr := track sender otId
      let (j, k) := decodePair κ pIdx
      let aud := tr.sCS pIdx ^^ tr.sCR pIdx
      let rBank := sim.simHCom.hcom.bank (1 - sender)
      sim.simABits sender otId (rotIdx κ j k aud)
          ((rBank.bits (bSlot c κ otId j k aud)).getD false) ≠
        some ((rBank.bits (ySlot c κ otId j k aud)).getD false)
  corruptRecvDeltaOpened : (1 - sender) ∈ C →
    (1 < (track sender otId).sOpenedAlign ∨ (track sender otId).sOpenedE = true) →
    ∀ pIdx < numPairs κ,
      let (j, k) := decodePair κ pIdx
      (sim.simHCom.hcom.bank (1 - sender)).opened
        [bSlot c κ otId j k (trSurv κ (track sender otId) j k), uSlot c κ otId] =
        some ((track sender otId).sDelta pIdx)
  pivotValid : (1 - sender) ∈ C → ∀ j < majWidth κ, ∀ k,
    (track sender otId).pivot j = some k →
    k < privRep κ ∧ pairIdx κ j k < (track sender otId).sOpenedCoin ∧
    let surv := trSurv κ (track sender otId) j k
    recvSideSafe sim c κ sender otId j k surv = true
  corruptRecvCoinOpenTrack : (1 - sender) ∈ C → ∀ pIdx < (track sender otId).sOpenedCoin,
    let tr := track sender otId
    let (j, k) := decodePair κ pIdx
    let aud := tr.sCS pIdx ^^ tr.sCR pIdx
    let surv := !aud
    let rBank := sim.simHCom.hcom.bank (1 - sender)
    let bAud := (rBank.bits (bSlot c κ otId j k aud)).getD false
    let yAud := (rBank.bits (ySlot c κ otId j k aud)).getD false
    let bSurv := (rBank.bits (bSlot c κ otId j k surv)).getD false
    let ySurv := (rBank.bits (ySlot c κ otId j k surv)).getD false
    (sim.simABits sender otId (rotIdx κ j k aud) false).isSome = true ∧
    (sim.simABits sender otId (rotIdx κ j k aud) true).isSome = true ∧
    (sim.simABits sender otId (rotIdx κ j k surv) bSurv).isSome = true ∧
    (tr.rFailedAny = false →
      sim.simABits sender otId (rotIdx κ j k aud) bAud = some yAud) ∧
    (tr.rBadBlock j = false →
      sim.simABits sender otId (rotIdx κ j k surv) bSurv = some ySurv)
  corruptRecvAudPassed : (1 - sender) ∈ C → ∀ pIdx < numPairs κ,
    (match sim.simSender sender otId with
      | .auditVerify _ idx => pIdx < idx
      | ph => 7 ≤ ph.stage ∧ ph ≠ .aborted) →
    let tr := track sender otId
    let (j, k) := decodePair κ pIdx
    let aud := tr.sCS pIdx ^^ tr.sCR pIdx
    let rBank := sim.simHCom.hcom.bank (1 - sender)
    let bAud := (rBank.bits (bSlot c κ otId j k aud)).getD false
    let yAud := (rBank.bits (ySlot c κ otId j k aud)).getD false
    sim.simABits sender otId (rotIdx κ j k aud) bAud = some yAud
  corruptRecvNoFailAfterAudit : (1 - sender) ∈ C →
    7 ≤ (sim.simSender sender otId).stage → sim.simSender sender otId ≠ .aborted →
    (track sender otId).rFailedAny = false
  corruptRecvVerZ : (1 - sender) ∈ C → ∀ d, (sim.simSender sender otId).data? = some d →
    ∀ j < senderVerZLim κ (sim.simSender sender otId),
      let rBank := sim.simHCom.hcom.bank (1 - sender)
      let surv := survSide κ d.cSBits d.cRBits j
      (rBank.bits (zSlot c κ otId j)).isSome = true ∧
      rBank.opened (zCheckList c κ otId surv j (d.align0 j) (d.align1 j)) = some (d.align0 j)
  corruptRecvAlignMatch : (1 - sender) ∈ C → ∀ d, (sim.simSender sender otId).data? = some d →
    ∀ j, 1 ≤ j → j < (track sender otId).sOpenedAlign →
      let uCom := ((sim.simHCom.hcom.bank (1 - sender)).bits (uSlot c κ otId)).getD false
      (if uCom then d.align1 j else d.align0 j) =
        (simBlockABranch c κ sender otId j d sim ^^ simBlockABranch c κ sender otId 0 d sim)
  corruptRecvVerCirc : (1 - sender) ∈ C → ∀ d, (sim.simSender sender otId).data? = some d →
    ∀ g (hg : g < (majCircuit κ).gates.length),
      g < senderVerCircLim κ (sim.simSender sender otId) →
      let r := 1 - sender
      let rBank := sim.simHCom.hcom.bank r
      let gate := (majCircuit κ).gates[g]'hg
      (rBank.bits (majWireSlot c κ otId gate.dst)).isSome = true ∧
      match gate with
      | .xor dst srcs const => rBank.opened (circXorList c κ otId dst srcs) = some const
      | .and dst a b =>
        sim.simHCom.andSlots r (majWireSlot c κ otId dst) =
          .verified (majWireSlot c κ otId a) (majWireSlot c κ otId b)
  corruptRecvNoEarlySub : (1 - sender) ∈ C →
    (sim.simSender sender otId).stage ≤ 11 →
    (ideal.otSlots sender otId).recvSub = none ∧
      (ideal.otSlots sender otId).recvDelivered = false ∧
      (ideal.otSlots sender otId).recvAborted = false
  -- Honest-honest (`r ∉ C`) `cS`/`a0`/`a1`/`e` opening alignment
  honestAudOpened : (1 - sender) ∉ C → ∀ pIdx < (track sender otId).sOpenedCoin,
    let tr := track sender otId
    let (j, k) := decodePair κ pIdx
    let aud := tr.sCS pIdx ^^ tr.sCR pIdx
    let sBank := sim.simHCom.hcom.bank sender
    sBank.opened [cSSlot c κ otId j k] = some (tr.sCS pIdx) ∧
    (∃ a0, sim.simABits sender otId (rotIdx κ j k aud) false = some a0 ∧
      sBank.opened [a0Slot c κ otId j k aud] = some a0) ∧
    (∃ a1, sim.simABits sender otId (rotIdx κ j k aud) true = some a1 ∧
      sBank.opened [a1Slot c κ otId j k aud] = some a1)
  honestCSOpenDom : ∀ pIdx < numPairs κ,
    let (j, k) := decodePair κ pIdx
    ∀ v, (sim.simHCom.hcom.bank sender).opened [cSSlot c κ otId j k] = some v →
      pIdx < (track sender otId).sOpenedCoin ∧ v = (track sender otId).sCS pIdx
  honestCRSync : (1 - sender) ∉ C → ∀ pIdx < numPairs κ,
    (match sim.simSender sender otId with
      | .waitCoinR _ idx => pIdx < idx
      | .aborted => pIdx < (track sender otId).sOpenedCoin
      | ph => 5 ≤ ph.stage) →
    sim.simSentCoinR sender otId pIdx = some ((track sender otId).sCR pIdx)
  noEarlyEOpen : ∀ surv0 delta0 br sl, sl < c →
    (sim.simSender sender otId).stage ≤ 11 →
    (sim.simHCom.hcom.bank sender).opened (eOpenList c κ otId surv0 delta0 br sl) = none
  honestEOpened : ∀ d slotC e0 e1, sim.simSender sender otId = .waitFinal d slotC e0 e1 →
    let surv0 := survSide κ d.cSBits d.cRBits 0
    let delta0 := fun k => d.deltaBits (pairIdx κ 0 k)
    (sim.simHCom.hcom.bank sender).opened
        (eOpenList c κ otId surv0 delta0 (track sender otId).sDBit d.slot0) = some e0 ∧
      (sim.simHCom.hcom.bank sender).opened
        (eOpenList c κ otId surv0 delta0 (!(track sender otId).sDBit) d.slot1) = some e1
  honestAlignOpenDom : (1 - sender) ∉ C → ∀ surv delta br j, 1 ≤ j → j < majWidth κ → ∀ v,
    (sim.simHCom.hcom.bank sender).opened (alignList c κ otId surv delta br j) = some v →
    let tr := track sender otId
    j < tr.sOpenedAlign ∧
    ∃ br0, (∀ k < privRep κ,
      surv 0 k = trSurv κ tr 0 k ∧ surv j k = trSurv κ tr j k ∧
      (delta 0 k ^^ br) = (tr.sDelta (pairIdx κ 0 k) ^^ br0) ∧
      (delta j k ^^ br) = (tr.sDelta (pairIdx κ j k) ^^ br0)) ∧
    v = (if br0 then tr.sAlign1 j else tr.sAlign0 j)
  honestEOpenDom : (1 - sender) ∉ C → ∀ surv0 delta0 br sl, sl < c → ∀ v,
    (sim.simHCom.hcom.bank sender).opened (eOpenList c κ otId surv0 delta0 br sl) = some v →
    let tr := track sender otId
    tr.sOpenedE = true ∧
    ∃ br0 sub, (ideal.otSlots sender otId).senderSub = some sub ∧
      (∀ k < privRep κ, surv0 k = trSurv κ tr 0 k ∧
        (delta0 k ^^ br) = (tr.sDelta (pairIdx κ 0 k) ^^ br0)) ∧
      ((br0 = tr.sDBit ∧ sl = sub.slot0 ∧ v = tr.sE0) ∨
       (br0 = !tr.sDBit ∧ sl = sub.slot1 ∧ v = tr.sE1))

/-- Per-slot invariant for an honest receiver `r = 1 - sender ∉ C` at `otId < oc`. -/
private structure RecvSlotInv (C : Finset (Fin 2)) (c oc κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (sim : ComOTSimState) (ideal : ComOTState) (track : MidTrack) : Prop where
  annMatch : ∀ sub, sim.simRecvAnn sender otId = some sub →
    (ideal.otSlots sender otId).recvSub = some sub ∧
      sub.slotC < c ∧ sub.slotOut < c ∧
      ((ideal.hcomAnd.hcom.bank (1 - sender)).bits sub.slotC).isSome = true
  idealSubValid : ∀ sub, (ideal.otSlots sender otId).recvSub = some sub →
    sub.slotC < c ∧ sub.slotOut < c ∧
      ((ideal.hcomAnd.hcom.bank (1 - sender)).bits sub.slotC).isSome = true
  idleIff : sim.simRecv sender otId = .idle ↔ sim.simRecvAnn sender otId = none
  dataSub : ∀ d, (sim.simRecv sender otId).data? = some d →
    (ideal.otSlots sender otId).recvSub = some ⟨d.slotC, d.slotOut⟩
  doneIff : ∀ slot0 slot1 slotOut, sim.simRecv sender otId = .done slot0 slot1 slotOut ↔
    (ideal.otSlots sender otId).recvDelivered = true ∧
      (∃ sSub, (ideal.otSlots sender otId).senderSub = some sSub ∧
        sSub.slot0 = slot0 ∧ sSub.slot1 = slot1) ∧
      (∃ rSub, (ideal.otSlots sender otId).recvSub = some rSub ∧ rSub.slotOut = slotOut)
  doneHasOut : ∀ slot0 slot1 slotOut, sim.simRecv sender otId = .done slot0 slot1 slotOut →
    ∃ z, (ideal.otSlots sender otId).outputBit = some z
  delHasSub : (ideal.otSlots sender otId).recvDelivered = true →
    (ideal.otSlots sender otId).senderSub.isSome = true ∧
      (ideal.otSlots sender otId).recvSub.isSome = true
  abortedIff : sim.simRecv sender otId = .aborted ↔
    (ideal.otSlots sender otId).recvAborted = true
  notBothDoneAborted : (ideal.otSlots sender otId).recvDelivered = true →
    (ideal.otSlots sender otId).recvAborted = false
  idxBounds : match sim.simRecv sender otId with
    | .rotChoose _ idx | .rotRecv _ idx => idx < numRots κ
    | .waitCoinS _ idx | .coinSend _ idx | .auditStep _ idx | .stage1Delta _ idx =>
      idx < numPairs κ
    | .stage2Z _ j => j < majWidth κ
    | .stage2Circ _ g => g < (majCircuit κ).gates.length
    | _ => True
  rCoinSentEq :
    let tr := track sender otId
    match sim.simRecv sender otId with
    | .idle | .rotChoose _ _ | .rotRecv _ _ | .waitCoinS _ _ => tr.rCoinSent = 0
    | .coinSend _ idx => tr.rCoinSent = idx
    | .aborted => tr.rCoinSent ≤ numPairs κ
    | _ => tr.rCoinSent = numPairs κ
  rAuditedEq : sender ∉ C →
    let tr := track sender otId
    match sim.simRecv sender otId with
    | .idle | .rotChoose _ _ | .rotRecv _ _ | .waitCoinS _ _ | .coinSend _ _ => tr.rAudited = 0
    | .auditStep _ idx => tr.rAudited = idx
    | .aborted => tr.rAudited ≤ numPairs κ
    | _ => tr.rAudited = numPairs κ
  rOpenedDeltaEq :
    let tr := track sender otId
    match sim.simRecv sender otId with
    | .idle | .rotChoose _ _ | .rotRecv _ _ | .waitCoinS _ _ | .coinSend _ _
    | .auditStep _ _ | .stage1Init _ => tr.rOpenedDelta = 0
    | .stage1Delta _ idx => tr.rOpenedDelta = idx
    | .aborted => tr.rOpenedDelta ≤ numPairs κ
    | _ => tr.rOpenedDelta = numPairs κ
  rOpenedDEq :
    let tr := track sender otId
    match sim.simRecv sender otId with
    | .stage6Finish _ | .done _ _ _ => tr.rOpenedD = true
    | .aborted => True
    | _ => tr.rOpenedD = false
  rAlignZero : (track sender otId).rAlign0 0 = false ∧ (track sender otId).rAlign1 0 = false
  sentCoinRDom : ∀ pIdx, (sim.simSentCoinR sender otId pIdx).isSome =
    decide (pIdx < (track sender otId).rCoinSent)
  trackDataMatch : ∀ d, (sim.simRecv sender otId).data? = some d →
    let tr := track sender otId
    (∀ pIdx < tr.rCoinSent, sim.simSentCoinR sender otId pIdx = some (d.cRBits pIdx)) ∧
    (sender ∈ C → ∀ pIdx < tr.rCoinSent,
      let (j, k) := decodePair κ pIdx
      let cSCom := ((sim.simHCom.hcom.bank sender).bits (cSSlot c κ otId j k)).getD false
      tr.rAudSide pIdx = (cSCom ^^ d.cRBits pIdx) ∧ tr.rAudB pIdx = d.audBBits pIdx) ∧
    (∀ pIdx, (match sim.simRecv sender otId with
        | .auditStep _ idx => pIdx < idx
        | ph => 6 ≤ ph.stage ∧ pIdx < numPairs κ) →
      tr.rAudSide pIdx = (d.cSBits pIdx ^^ d.cRBits pIdx)) ∧
    (∀ pIdx < tr.rOpenedDelta, d.deltaBits pIdx = tr.rDelta pIdx) ∧
    tr.rAlign0 0 = false ∧ tr.rAlign1 0 = false ∧
    (∀ j, 1 ≤ j →
      (match sim.simRecv sender otId with
        | .stage2Z _ j0 => j < j0
        | ph => 9 ≤ ph.stage ∧ j < majWidth κ) →
      let surv := survSide κ d.cSBits d.cRBits
      let delta := fun j' k' => d.deltaBits (pairIdx κ j' k')
      (sim.simHCom.hcom.bank sender).opened (alignList c κ otId surv delta false j) =
        some (tr.rAlign0 j) ∧
      (sim.simHCom.hcom.bank sender).opened (alignList c κ otId surv delta true j) =
        some (tr.rAlign1 j)) ∧
    (sim.simRecv sender otId = .stage6Finish d → tr.rDBit = d.dBit)
  -- Corrupt-sender (`sender ∈ C`) cut-and-choose & soundness invariants
  noEscapeSend : sender ∈ C → escapeSend κ (track sender otId) = false
  afterRotRecv : ∀ j < majWidth κ, ∀ k < privRep κ, ∀ side,
    ((match sim.simRecv sender otId with
      | .rotRecv _ idx => rotIdx κ j k side < idx
      | ph => 3 ≤ ph.stage ∧ ph ≠ .aborted) ∨
      0 < (track sender otId).rCoinSent) →
    ((sim.simHCom.hcom.bank sender).bits (a0Slot c κ otId j k side)).isSome = true ∧
    ((sim.simHCom.hcom.bank sender).bits (a1Slot c κ otId j k side)).isSome = true ∧
    ((sim.simFOT sender ⟨otId, j, k, side⟩).getD {}).senderMsgs.isSome = true
  recvScratchHasSender :
    (∀ j < majWidth κ, ∀ k < privRep κ, ∀ side,
      ((sim.simHCom.hcom.bank (1 - sender)).bits (ySlot c κ otId j k side)).isSome = true →
      ((sim.simFOT sender ⟨otId, j, k, side⟩).getD {}).senderMsgs.isSome = true) ∧
    ((∃ off, 9 * numPairs κ < off ∧ off < comOTStride κ ∧
        ((sim.simHCom.hcom.bank (1 - sender)).bits (otBase c κ otId + off)).isSome = true) →
      ∀ j < majWidth κ, ∀ k < privRep κ, ∀ side,
        ((sim.simFOT sender ⟨otId, j, k, side⟩).getD {}).senderMsgs.isSome = true)
  afterWaitCoinS : sender ∈ C → ∀ j < majWidth κ, ∀ k < privRep κ,
    ((match sim.simRecv sender otId with
      | .waitCoinS _ idx => pairIdx κ j k < idx
      | ph => 4 ≤ ph.stage ∧ ph ≠ .aborted) ∨
      0 < (track sender otId).rCoinSent) →
    ((sim.simHCom.hcom.bank sender).bits (cSSlot c κ otId j k)).isSome = true
  corruptSendCoinTrack : sender ∈ C → ∀ pIdx < (track sender otId).rCoinSent,
    let tr := track sender otId
    let (j, k) := decodePair κ pIdx
    let aud := tr.rAudSide pIdx
    let surv := !aud
    (tr.sFailedAny = false → sideDisagree sim c κ sender otId j k aud (tr.rAudB pIdx) = false) ∧
    (tr.sBadBlock j = false → sideConsistent sim c κ sender otId j k surv = true)
  sFailedAnyWitness : sender ∈ C → (track sender otId).sFailedAny = true →
    ∃ pIdx < (track sender otId).rCoinSent,
      let tr := track sender otId
      let (j, k) := decodePair κ pIdx
      sideDisagree sim c κ sender otId j k (tr.rAudSide pIdx) (tr.rAudB pIdx) = true
  corruptSendAudPassed : sender ∈ C → ∀ pIdx < numPairs κ,
    (match sim.simRecv sender otId with
      | .auditStep _ idx => pIdx < idx
      | ph => 6 ≤ ph.stage ∧ ph ≠ .aborted) →
    let tr := track sender otId
    let (j, k) := decodePair κ pIdx
    sideDisagree sim c κ sender otId j k (tr.rAudSide pIdx) (tr.rAudB pIdx) = false
  corruptSendNoFailAfterAudit : sender ∈ C →
    6 ≤ (sim.simRecv sender otId).stage → sim.simRecv sender otId ≠ .aborted →
    (track sender otId).sFailedAny = false
  corruptSenderNoEarlySub : sender ∈ C →
    (sim.simRecv sender otId).stage ≤ 11 →
    (ideal.otSlots sender otId).senderSub = none
  -- Honest-honest (`sender ∉ C`) `cS`/`cR` alignment after audit & receiver opening guards
  honestPairSync : sender ∉ C → ∀ d, (sim.simRecv sender otId).data? = some d →
    ∀ pIdx, (match sim.simRecv sender otId with
        | .auditStep _ idx => pIdx < idx
        | ph => 6 ≤ ph.stage ∧ pIdx < numPairs κ) →
      let tr := track sender otId
      pIdx < tr.sOpenedCoin ∧ d.cSBits pIdx = tr.sCS pIdx ∧
      (∀ dS, (sim.simSender sender otId).data? = some dS →
        5 ≤ (sim.simSender sender otId).stage → d.cRBits pIdx = tr.sCR pIdx)
  rDeltaOpened : ∀ pIdx < (track sender otId).rOpenedDelta,
    let (j, k) := decodePair κ pIdx
    (sim.simHCom.hcom.bank (1 - sender)).opened
      [bSlot c κ otId j k !(track sender otId).rAudSide pIdx, uSlot c κ otId] =
      some ((track sender otId).rDelta pIdx)
  rDBitOpened : (track sender otId).rOpenedD = true →
    ∀ d, (sim.simRecv sender otId).data? = some d →
      (sim.simHCom.hcom.bank (1 - sender)).opened (dOpenList c κ otId d.slotC) =
        some (track sender otId).rDBit
  noEarlyFinalOpen : ∀ sOut sC e0 e1, sOut < c →
    ((∀ s0 s1 sl, sim.simRecv sender otId ≠ .done s0 s1 sl) ∨
      (sender ∉ C ∧ (track sender otId).sOpenedE = false)) →
    (sim.simHCom.hcom.bank (1 - sender)).opened (finalCheckList c κ otId sOut sC e0 e1) = none
  rDeltaOpenDom : ∀ j < majWidth κ, ∀ k < privRep κ, ∀ side v,
    (sim.simHCom.hcom.bank (1 - sender)).opened [bSlot c κ otId j k side, uSlot c κ otId] =
      some v →
    let pIdx := pairIdx κ j k
    pIdx < (track sender otId).rOpenedDelta ∧ side = !(track sender otId).rAudSide pIdx ∧
      v = (track sender otId).rDelta pIdx
  rDOpenDom : ∀ sc < c, ∀ v, (sim.simHCom.hcom.bank (1 - sender)).opened (dOpenList c κ otId sc) =
      some v →
    (track sender otId).rOpenedD = true ∧ v = (track sender otId).rDBit

/-- Full invariant on `.good sim ideal track`: per-party `BankRel`, `FotRel`, per-slot
`SenderSlotInv` and `RecvSlotInv`, and out-of-range idleness. -/
private structure GoodInv (C : Finset (Fin 2)) (cap otCap : ℕ → ℕ) (κ : ℕ)
    (sim : ComOTSimState) (ideal : ComOTState) (track : MidTrack) : Prop where
  otCapEq : ideal.otCap = otCap κ
  bankRel : ∀ p : Fin 2, BankRel C (cap κ) (otCap κ) κ p sim ideal
  fotRel : FotRel C (cap κ) (otCap κ) κ sim track
  senderSlot : ∀ sender : Fin 2, sender ∉ C → ∀ otId < otCap κ,
    SenderSlotInv C (cap κ) (otCap κ) κ sender otId sim ideal track
  recvSlot : ∀ sender : Fin 2, (1 - sender) ∉ C → ∀ otId < otCap κ,
    RecvSlotInv C (cap κ) (otCap κ) κ sender otId sim ideal track
  corruptSenderIdle : ∀ sender : Fin 2, sender ∈ C → ∀ otId,
    sim.simSender sender otId = .idle ∧ sim.simSenderAnn sender otId = none
  corruptRecvIdle : ∀ sender : Fin 2, (1 - sender) ∈ C → ∀ otId,
    sim.simRecv sender otId = .idle ∧ sim.simRecvAnn sender otId = none ∧
      ∀ pIdx, sim.simSentCoinR sender otId pIdx = none
  outOfRangeIdle : ∀ sender : Fin 2, ∀ otId, otCap κ ≤ otId →
    sim.simSender sender otId = .idle ∧ sim.simRecv sender otId = .idle ∧
    sim.simSenderAnn sender otId = none ∧ sim.simRecvAnn sender otId = none ∧
    ideal.otSlots sender otId = {} ∧ ∀ pIdx, sim.simSentCoinR sender otId pIdx = none

/-- Inductive state invariant of `comOTMidMachine cap otCap κ C` (`True` on `.escaped`). -/
def midInv (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (comOTMidMachine cap otCap κ C).State → Prop
  | .good sim ideal track => GoodInv C cap otCap κ sim ideal track
  | .escaped _ => True

/-! ### Initial invariant `midInv_init` -/

private theorem bankRel_init (C : Finset (Fin 2)) (cap otCap : ℕ → ℕ) (κ : ℕ) (p : Fin 2) :
    BankRel C (cap κ) (otCap κ) κ p
      { simHCom := HComAndState.init (comOTExtCap cap otCap κ) }
      (ComOTState.init (cap κ) (otCap κ)) where
  simCap := rfl
  idealCap := rfl
  abortedEq := rfl
  comDelUser _ _ := rfl
  openDelUser _ _ := rfl
  simBitsLt _ h := by simp [HComAndState.init, HCom2State.init] at h
  idealBitsLt _ h := by simp [ComOTState.init, HComAndState.init, HCom2State.init] at h
  comDelBits _ h := by simp [HComAndState.init, HCom2State.init] at h
  openDelOpened _ h := by simp [HComAndState.init, HCom2State.init] at h
  idealComDelBits _ h := by simp [ComOTState.init, HComAndState.init, HCom2State.init] at h
  idealOpenDelOpened _ h := by simp [ComOTState.init, HComAndState.init, HCom2State.init] at h
  idealOpenedXor _ _ h := by simp [ComOTState.init, HComAndState.init, HCom2State.init] at h
  corruptBits _ _ _ := rfl
  corruptOpened _ _ _ := rfl
  corruptOpenedXor _ _ _ h := by simp [HComAndState.init, HCom2State.init] at h
  corruptAndHolds _ _ _ _ h := by rcases h with h | h <;> cases h
  corruptAndUser _ _ _ := Or.inl ⟨rfl, fun _ _ h => by rcases h with h | h <;> cases h⟩
  honestBitsSub _ _ _ h := by simp [HComAndState.init, HCom2State.init] at h
  honestOpenedSub _ _ _ _ h := by simp [HComAndState.init, HCom2State.init] at h
  honestAndUser _ _ _ := ⟨fun _ _ => Iff.rfl, Iff.rfl, fun _ _ h => h⟩
  honestScratchBits _ _ _ _ exp hexp := by
    simp only [scratchOcc, senderRotLim, senderCSLim, recvBLim, recvYLim, recvULim, recvWireLim,
      Nat.not_lt_zero, decide_false] at hexp
    split_ifs at hexp <;> (cases hexp; rfl)

private theorem midInv_init (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    midInv cap otCap κ C (MidState.init cap otCap κ) := by
  refine
    { otCapEq := rfl
      bankRel := bankRel_init C cap otCap κ
      fotRel :=
        { delNotAborted := fun _ _ h => by simp at h
          delHasBoth := fun _ _ h => by simp at h
          honestSenderInRange := fun _ _ _ _ _ _ _ => rfl
          honestSenderOutOfRange := fun _ _ _ _ => rfl
          honestRecvInRange := fun _ _ _ _ _ _ _ => ⟨rfl, fun h => by simp [recvBLim] at h⟩
          honestRecvOutOfRange := fun _ _ _ _ => rfl
          corruptRecvDeliveredABit := fun _ _ _ _ _ _ _ _ _ h => by simp at h
          simABitsKnown := fun _ _ _ _ _ _ _ _ _ _ h => by simp at h }
      senderSlot := fun s _ otId _ =>
        { annMatch := fun _ h => by simp at h
          idealSubValid := fun _ h => by simp [ComOTState.init] at h
          idleIff := ⟨fun _ => rfl, fun _ => rfl⟩
          dataSub := fun _ h => by simp [SimSenderPhase.data?] at h
          doneIff := fun _ _ => by simp [ComOTState.init]
          delHasSub := fun h => by simp [ComOTState.init] at h
          abortedIff := by simp [ComOTState.init]
          notBothDoneAborted := fun h => by simp [ComOTState.init] at h
          idxBounds := trivial
          sOpenedCoinEq := rfl, sOpenedAlignEq := rfl, sOpenedEEq := rfl, sAlignZero := ⟨rfl, rfl⟩
          trackDataMatch := fun _ h => by simp [SimSenderPhase.data?] at h
          waitFinalMatch := fun _ _ _ _ h => by cases h
          noEscapeRecv := fun _ => by
            simp only [escapeRecv, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff,
              decide_eq_false_iff_not, not_le]
            refine ⟨by simp [rBadCount, majThreshold], ?_⟩
            simp only [missingPivot, List.any_eq_false, List.mem_range, Bool.and_eq_true,
              decide_eq_true_eq, not_and]
            intro j _ hrem
            exfalso
            unfold remFlip privRep at hrem
            change min (2 * κ + 4) ((j + 1) * (2 * κ + 4) - 0) = 0 at hrem
            have h1 : 2 * κ + 4 ≤ (j + 1) * (2 * κ + 4) :=
              Nat.le_mul_of_pos_left _ (Nat.succ_pos j)
            omega
          afterWaitRecvRot := fun _ _ _ _ _ _ h => by
            rcases h with ⟨h, _⟩ | h <;> simp [SimSenderPhase.stage] at h
          rFailedAnyWitness := fun _ h => by simp at h
          corruptRecvDeltaOpened := fun _ h => by rcases h with h | h <;> simp at h
          pivotValid := fun _ _ _ _ h => by simp at h
          corruptRecvCoinOpenTrack := fun _ _ h => by simp at h
          corruptRecvAudPassed := fun _ _ _ h => by simp [SimSenderPhase.stage] at h
          corruptRecvNoFailAfterAudit := fun _ h => by simp [SimSenderPhase.stage] at h
          corruptRecvVerZ := fun _ _ h => by simp [SimSenderPhase.data?] at h
          corruptRecvAlignMatch := fun _ _ h => by simp [SimSenderPhase.data?] at h
          corruptRecvVerCirc := fun _ _ h => by simp [SimSenderPhase.data?] at h
          corruptRecvNoEarlySub := fun _ _ => ⟨rfl, rfl, rfl⟩
          honestAudOpened := fun _ _ h => by simp at h
          honestCSOpenDom := fun _ _ _ h => by simp [HComAndState.init, HCom2State.init] at h
          honestCRSync := fun _ _ _ h => by simp [SimSenderPhase.stage] at h
          noEarlyEOpen := fun _ _ _ _ _ _ => rfl, honestEOpened := fun _ _ _ _ h => by cases h
          honestAlignOpenDom := fun _ _ _ _ _ _ _ _ h => by
            simp [HComAndState.init, HCom2State.init] at h
          honestEOpenDom := fun _ _ _ _ _ _ _ h => by
            simp [HComAndState.init, HCom2State.init] at h }
      recvSlot := fun s _ otId _ =>
        { annMatch := fun _ h => by simp at h
          idealSubValid := fun _ h => by simp [ComOTState.init] at h
          idleIff := ⟨fun _ => rfl, fun _ => rfl⟩
          dataSub := fun _ h => by simp [SimRecvPhase.data?] at h
          doneIff := fun _ _ _ => by simp [ComOTState.init]
          doneHasOut := fun _ _ _ h => by cases h
          delHasSub := fun h => by simp [ComOTState.init] at h
          abortedIff := by simp [ComOTState.init]
          notBothDoneAborted := fun h => by simp [ComOTState.init] at h
          idxBounds := trivial, rCoinSentEq := rfl, rAuditedEq := fun _ => rfl
          rOpenedDeltaEq := rfl, rOpenedDEq := rfl, rAlignZero := ⟨rfl, rfl⟩
          sentCoinRDom := fun _ => rfl
          trackDataMatch := fun _ h => by simp [SimRecvPhase.data?] at h
          noEscapeSend := fun _ => by
            simp [escapeSend, sBadCount, majThreshold]
          afterRotRecv := fun _ _ _ _ _ h => by
            rcases h with ⟨h, _⟩ | h <;> simp [SimRecvPhase.stage] at h
          recvScratchHasSender :=
            ⟨fun _ _ _ _ _ h => by simp [HComAndState.init, HCom2State.init] at h,
             fun ⟨_, _, _, h⟩ => by simp [HComAndState.init, HCom2State.init] at h⟩
          afterWaitCoinS := fun _ _ _ _ _ h => by
            rcases h with ⟨h, _⟩ | h <;> simp [SimRecvPhase.stage] at h
          corruptSendCoinTrack := fun _ _ h => by simp at h
          sFailedAnyWitness := fun _ h => by simp at h
          corruptSendAudPassed := fun _ _ _ h => by simp [SimRecvPhase.stage] at h
          corruptSendNoFailAfterAudit := fun _ h => by simp [SimRecvPhase.stage] at h
          corruptSenderNoEarlySub := fun _ _ => rfl
          honestPairSync := fun _ _ h => by simp [SimRecvPhase.data?] at h
          rDeltaOpened := fun _ h => by simp at h
          rDBitOpened := fun h => by simp at h
          noEarlyFinalOpen := fun _ _ _ _ _ _ => rfl
          rDeltaOpenDom := fun _ _ _ _ _ _ h => by simp [HComAndState.init, HCom2State.init] at h
          rDOpenDom := fun _ _ _ h => by simp [HComAndState.init, HCom2State.init] at h }
      corruptSenderIdle := fun _ _ _ => ⟨rfl, rfl⟩
      corruptRecvIdle := fun _ _ _ => ⟨rfl, rfl, fun _ => rfl⟩
      outOfRangeIdle := fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩ }

/-! ### Pivot cancellation and algebraic soundness consequences -/

/-- When `pivOf C sender tr j = some kp` (`kp < privRep κ`) and `isPivBranch` holds, block `j`'s
XOR of `effA` equals `block0Val` (for `j = 0`) or `alignTarget j ^^ block0Val` (for
`1 ≤ j < tr.sOpenedAlign`). -/
private theorem effBlockA_pivot_eq {C : Finset (Fin 2)} {c κ : ℕ} {sender : Fin 2} {otId j kp : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {tr : SlotTrack} {t : SlotTape κ} {branch : Bool}
    (hj : j < majWidth κ) (hkp : kp < privRep κ) (hpiv : pivOf C sender tr j = some kp)
    (hbr : (if (1 - sender) ∈ C then
      branch == !((sim.simHCom.hcom.bank (1 - sender)).bits (uSlot c κ otId)).getD false
      else true) = true) :
    xorRange (fun k => effA C c κ sender otId sim ideal tr t
        (rotIdx κ j k (trSurv κ tr j k)) (tr.sDelta (pairIdx κ j k) ^^ branch)) (privRep κ) =
      if j = 0 then block0Val C κ sender otId sim ideal tr t branch
      else if j < tr.sOpenedAlign then
        (if branch then tr.sAlign1 j else tr.sAlign0 j) ^^
          block0Val C κ sender otId sim ideal tr t branch
      else
        rawA sim κ sender otId t (rotIdx κ j kp (trSurv κ tr j kp))
          (tr.sDelta (pairIdx κ j kp) ^^ branch) ^^
        blockOthers C κ sender otId sim tr t j branch := by
  have hdec : ∀ k < privRep κ, decodeRot κ (rotIdx κ j k (trSurv κ tr j k)) =
      ⟨j, k, trSurv κ tr j k⟩ := fun k hk => decodeRot_rotIdx hk _
  have hxor : ∀ a b : Bool, (a ^^ (a ^^ b)) = b := fun a b => by cases a <;> cases b <;> rfl
  rw [xorRange_split_at _ hkp]
  have hrest :
      xorRange (fun k => if k = kp then false else effA C c κ sender otId sim ideal tr t
        (rotIdx κ j k (trSurv κ tr j k)) (tr.sDelta (pairIdx κ j k) ^^ branch)) (privRep κ) =
      blockOthers C κ sender otId sim tr t j branch := by
    refine xorRange_congr fun k hk => ?_
    by_cases hkeq : k = kp
    · subst hkeq; simp [hpiv]
    · have hne : pivOf C sender tr j ≠ some k := by simp [hpiv, Ne.symm hkeq]
      have hneB : (pivOf C sender tr j == some k) = false := beq_eq_false_iff_ne.mpr hne
      simp only [hkeq, ↓reduceIte, hne]
      unfold effA; rw [hdec k hk]
      simp only [hneB, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [hrest]
  have hpivB : (pivOf C sender tr j == some kp) = true := beq_iff_eq.mpr hpiv
  have hhead : effA C c κ sender otId sim ideal tr t
      (rotIdx κ j kp (trSurv κ tr j kp)) (tr.sDelta (pairIdx κ j kp) ^^ branch) =
      if j = 0 then
        if tr.sOpenedE then
          targetE sender otId ideal tr branch ^^ blockOthers C κ sender otId sim tr t 0 branch
        else rawA sim κ sender otId t (rotIdx κ 0 kp (trSurv κ tr 0 kp))
          (tr.sDelta (pairIdx κ 0 kp) ^^ branch)
      else if j < tr.sOpenedAlign then
        (if branch then tr.sAlign1 j else tr.sAlign0 j) ^^
          block0Val C κ sender otId sim ideal tr t branch ^^
          blockOthers C κ sender otId sim tr t j branch
      else rawA sim κ sender otId t (rotIdx κ j kp (trSurv κ tr j kp))
        (tr.sDelta (pairIdx κ j kp) ^^ branch) := by
    unfold effA; rw [hdec kp hkp]
    simp only [hxor, beq_self_eq_true, hpivB, hbr, Bool.and_true, ↓reduceIte]
    by_cases hj0 : j = 0
    · subst hj0; simp only [↓reduceIte]
    · simp only [hj0, ↓reduceIte]
  rw [hhead]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte, block0Val, hpiv]
    cases tr.sOpenedE
    · simp
    · simp only [↓reduceIte]
      generalize targetE sender otId ideal tr branch = te
      generalize blockOthers C κ sender otId sim tr t 0 branch = bo
      cases te <;> cases bo <;> rfl
  · simp only [hj0, ↓reduceIte]
    by_cases hlt : j < tr.sOpenedAlign
    · simp only [hlt, ↓reduceIte]
      generalize (if branch then tr.sAlign1 j else tr.sAlign0 j) = al
      generalize block0Val C κ sender otId sim ideal tr t branch = b0
      generalize blockOthers C κ sender otId sim tr t j branch = bo
      cases al <;> cases b0 <;> cases bo <;> rfl
    · simp only [hlt, ↓reduceIte]

/-- Counting lemma: if fewer than `majThreshold κ` blocks in `Finset.range (majWidth κ)` are bad,
then at least `majThreshold κ` blocks are good. -/
private theorem good_blocks_ge_threshold {κ : ℕ} {bad : ℕ → Bool}
    (h : ((Finset.range (majWidth κ)).filter fun j => bad j = true).card < majThreshold κ) :
    majThreshold κ ≤ ((Finset.range (majWidth κ)).filter fun j => bad j = false).card := by
  have hdisj : Disjoint
      ((Finset.range (majWidth κ)).filter fun j => bad j = true)
      ((Finset.range (majWidth κ)).filter fun j => bad j = false) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; cases h2
  have hunion : ((Finset.range (majWidth κ)).filter fun j => bad j = true) ∪
      ((Finset.range (majWidth κ)).filter fun j => bad j = false) =
      Finset.range (majWidth κ) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    cases bad j <;> simp
  have hsum : ((Finset.range (majWidth κ)).filter fun j => bad j = true).card +
      ((Finset.range (majWidth κ)).filter fun j => bad j = false).card = majWidth κ := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  dsimp only [majWidth, majThreshold] at h hsum ⊢
  omega

/-- Helper for `sender_waitFinal_sound`: every good block `j` has `wCom j = r0`. -/
private theorem sender_waitFinal_goodBlock {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    (hr : (1 - sender) ∈ C) {otId : ℕ} (hot : otId < otCap κ)
    {d : SimSenderData} {slotC : ℕ} {e0 e1 uCom : Bool}
    (hph : sim.simSender sender otId = .waitFinal d slotC e0 e1)
    (huCom : (sim.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId) = some uCom)
    {j : ℕ} (hj : j < majWidth κ) (hgb : (track sender otId).rBadBlock j = false) :
    ((sim.simHCom.hcom.bank (1 - sender)).bits (majWireSlot (cap κ) κ otId j)).getD false =
      simBlockABranch (cap κ) κ sender otId 0 d sim := by
  let r := 1 - sender
  let c := cap κ
  let rBank := sim.simHCom.hcom.bank r
  have hS := hInv.senderSlot sender hs otId hot
  have hBR := hInv.bankRel r
  have hData := hS.trackDataMatch d (by simp [hph, SimSenderPhase.data?])
  have hCoin : (track sender otId).sOpenedCoin = numPairs κ := by simpa [hph] using hS.sOpenedCoinEq
  have hAlignLim : (track sender otId).sOpenedAlign = majWidth κ := by
    simpa [hph] using hS.sOpenedAlignEq
  obtain ⟨hzSome, hzOpen⟩ := hS.corruptRecvVerZ hr d (by simp [hph, SimSenderPhase.data?]) j
    (by simp [hph, senderVerZLim, hj])
  obtain ⟨_, hzXor⟩ := hBR.corruptOpenedXor hr _ _ hzOpen
  obtain ⟨zBit, hzBit⟩ := Option.isSome_iff_exists.mp hzSome
  have hYeq : xorBits rBank.bits (blockYSlots c κ otId (survSide κ d.cSBits d.cRBits j) j) =
      simBlockABranch c κ sender otId j d sim := by
    refine xorBits_blockYSlots fun k hk => ?_
    have hpIdx : pairIdx κ j k < (track sender otId).sOpenedCoin := hCoin ▸ pairIdx_lt hj hk
    have hT := hS.corruptRecvCoinOpenTrack hr (pairIdx κ j k) hpIdx
    dsimp only at hT
    have hdiv : pairIdx κ j k / privRep κ = j := congrArg Prod.fst (decodePair_pairIdx hk)
    have hmod : pairIdx κ j k % privRep κ = k := congrArg Prod.snd (decodePair_pairIdx hk)
    simp only [hdiv, hmod] at hT
    have hcs : d.cSBits (pairIdx κ j k) = (track sender otId).sCS (pairIdx κ j k) := hData.1 _ hpIdx
    have hcr : d.cRBits (pairIdx κ j k) = (track sender otId).sCR (pairIdx κ j k) :=
      hData.2.1 _ (by simp [hph, SimSenderPhase.stage, pairIdx_lt hj hk])
    have hsurvEq : survSide κ d.cSBits d.cRBits j k =
        !((track sender otId).sCS (pairIdx κ j k) ^^ (track sender otId).sCR (pairIdx κ j k)) := by
      simp [survSide, hcs, hcr]
    have hySome := (hS.afterWaitRecvRot hr j hj k hk (survSide κ d.cSBits d.cRBits j k)
      (by simp [hph, SimSenderPhase.stage])).2
    obtain ⟨yVal, hyVal⟩ := Option.isSome_iff_exists.mp hySome
    rw [hyVal]; congr 1
    have hgood := hT.2.2.2.2 hgb
    rw [← hsurvEq] at hgood
    change sim.simABits sender otId (rotIdx κ j k (survSide κ d.cSBits d.cRBits j k))
        ((rBank.bits (bSlot c κ otId j k (survSide κ d.cSBits d.cRBits j k))).getD false) =
      some ((rBank.bits (ySlot c κ otId j k (survSide κ d.cSBits d.cRBits j k))).getD false)
      at hgood
    rw [hyVal, Option.getD_some] at hgood
    dsimp only [rBank, r] at hgood
    dsimp only
    rw [hgood]; rfl
  rw [xorBits_zCheckList hzBit huCom hYeq] at hzXor
  have hzEq := (zCheck_iff zBit (simBlockABranch c κ sender otId j d sim) uCom
    (d.align0 j) (d.align1 j)).mp hzXor.symm
  have hAlign : (if uCom then d.align1 j else d.align0 j) =
      (simBlockABranch c κ sender otId j d sim ^^ simBlockABranch c κ sender otId 0 d sim) := by
    by_cases hj0 : j = 0
    · subst hj0
      simp only [hData.2.2.2.1, hData.2.2.2.2.1, ite_self]
      cases simBlockABranch c κ sender otId 0 d sim <;> rfl
    · have hA := hS.corruptRecvAlignMatch hr d (by simp [hph, SimSenderPhase.data?]) j
        (by omega) (by omega)
      simpa [huCom] using hA
  simp only [majWireSlot, hj, ↓reduceIte, hzBit, Option.getD_some, hzEq, hAlign]
  generalize simBlockABranch c κ sender otId j d sim = aj
  generalize simBlockABranch c κ sender otId 0 d sim = a0
  cases aj <;> cases a0 <;> rfl

/-- Helper for `sender_waitFinal_sound`: all gates of `majCircuit κ` hold on `wCom`. -/
private theorem sender_waitFinal_gates {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    (hr : (1 - sender) ∈ C) {otId : ℕ} (hot : otId < otCap κ)
    {d : SimSenderData} {slotC : ℕ} {e0 e1 : Bool}
    (hph : sim.simSender sender otId = .waitFinal d slotC e0 e1) :
    let rBank := sim.simHCom.hcom.bank (1 - sender)
    let wCom : ℕ → Bool := fun w => (rBank.bits (majWireSlot (cap κ) κ otId w)).getD false
    ∀ (g : ℕ) (hg : g < (majCircuit κ).gates.length),
      gateHolds wCom ((majCircuit κ).gates[g]'hg) := by
  intro rBank wCom g hg
  have hS := hInv.senderSlot sender hs otId hot
  have hBR := hInv.bankRel (1 - sender)
  obtain ⟨hdstSome, hGate⟩ := hS.corruptRecvVerCirc hr d (by simp [hph, SimSenderPhase.data?]) g hg
    (by simp [hph, senderVerCircLim, hg])
  obtain ⟨dstV, hdstV⟩ := Option.isSome_iff_exists.mp hdstSome
  cases hgt : (majCircuit κ).gates[g]'hg with
  | xor dst srcs const =>
    simp only [hgt, MajGate.dst] at hGate hdstV
    obtain ⟨hxAll, hxXor⟩ := hBR.corruptOpenedXor hr _ _ hGate
    have hsrcs : ∀ x ∈ srcs, rBank.bits (majWireSlot (cap κ) κ otId x) = some (wCom x) := by
      intro x hx
      simp only [HComState.allCommitted, circXorList, List.all_cons, Bool.and_eq_true,
        List.all_eq_true, List.mem_map] at hxAll
      obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.mp (hxAll.2 _ ⟨x, hx, rfl⟩)
      dsimp only [wCom, rBank]; rw [hvx]; rfl
    have hdstW : rBank.bits (majWireSlot (cap κ) κ otId dst) = some (wCom dst) := by
      dsimp only [wCom, rBank]; rw [hdstV]; rfl
    rw [xorBits_circXorList hdstW hsrcs] at hxXor
    exact (circXor_iff (wCom dst) _ const).mp hxXor.symm
  | and dst a b =>
    simp only [hgt] at hGate
    have hh := hBR.corruptAndHolds hr _ _ _ (Or.inr hGate)
    dsimp only [HComAndState.andHolds] at hh
    change (match rBank.bits (majWireSlot (cap κ) κ otId a),
        rBank.bits (majWireSlot (cap κ) κ otId b),
        rBank.bits (majWireSlot (cap κ) κ otId dst) with
      | some a', some b', some d' => decide (d' = (a' && b'))
      | _, _, _ => false) = true at hh
    cases ha : rBank.bits (majWireSlot (cap κ) κ otId a) <;>
      cases hb : rBank.bits (majWireSlot (cap κ) κ otId b) <;>
      cases hd' : rBank.bits (majWireSlot (cap κ) κ otId dst) <;>
      simp [ha, hb, hd'] at hh
    simp [gateHolds, evalMajGate, MajGate.dst, wCom, ha, hb, hd', hh]

/-- **Corrupt-receiver algebraic soundness (`sender_waitFinal_sound`):** on a `.good` state with
`sender ∉ C, r = 1 - sender ∈ C`, when `simSender sender otId = .waitFinal d slotC e0 e1` and
`rBank.opened (finalCheckList ...) = some e0`, corrupt receiver's committed `slotOut` MUST equal
`ideal`'s output bit `z`! -/
private theorem sender_waitFinal_sound {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    (hr : (1 - sender) ∈ C) {otId : ℕ} (hot : otId < otCap κ)
    {d : SimSenderData} {slotC : ℕ} {e0 e1 : Bool}
    (hph : sim.simSender sender otId = .waitFinal d slotC e0 e1)
    (hfin : (sim.simHCom.hcom.bank (1 - sender)).opened
      (finalCheckList (cap κ) κ otId d.slotOut slotC e0 e1) = some e0) :
    ∃ z, (ideal.otSlots sender otId).outputBit = some z ∧
      (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut = some z := by
  let r := 1 - sender
  let c := cap κ
  let rBank := sim.simHCom.hcom.bank r
  have hS := hInv.senderSlot sender hs otId hot
  have hBR := hInv.bankRel r
  obtain ⟨_, _, hdOpen, hCor, _⟩ := hS.waitFinalMatch d slotC e0 e1 hph
  obtain ⟨_, _, z, hzOut, _, hec⟩ := hCor hr
  refine ⟨z, hzOut, ?_⟩
  have hsub := hS.dataSub d (by simp [hph, SimSenderPhase.data?])
  rw [← hBR.corruptBits hr d.slotOut (hS.idealSubValid _ hsub).2.2.1]
  obtain ⟨hdAll, _⟩ := hBR.corruptOpenedXor hr _ _ hdOpen
  simp only [HComState.allCommitted, dOpenList, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true] at hdAll
  obtain ⟨uCom, huCom⟩ := Option.isSome_iff_exists.mp hdAll.1
  obtain ⟨cCom, hcCom⟩ := Option.isSome_iff_exists.mp hdAll.2
  have hNoFail : (track sender otId).rFailedAny = false :=
    hS.corruptRecvNoFailAfterAudit hr (by simp [hph, SimSenderPhase.stage]) (by simp [hph])
  have hEsc := hS.noEscapeRecv hr
  simp only [escapeRecv, hNoFail, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff,
    rBadCount] at hEsc
  have hBadLt : ((Finset.range (majWidth κ)).filter fun j =>
      (track sender otId).rBadBlock j = true).card < majThreshold κ :=
    not_le.mp (of_decide_eq_false hEsc.1)
  let wCom : ℕ → Bool := fun w => (rBank.bits (majWireSlot c κ otId w)).getD false
  let r0 := simBlockABranch c κ sender otId 0 d sim
  have hOutW : wCom (majCircuit κ).outWire = r0 := by
    rw [wire_eq_evalWires_of_constraints (zs := wCom) (fun _ _ => rfl)
      (sender_waitFinal_gates hInv hs hr hot hph)]
    refine evalMajCircuit_eq_of_majority <| (good_blocks_ge_threshold hBadLt).trans
      (Finset.card_le_card fun j hj => ?_)
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨hj.1, sender_waitFinal_goodBlock hInv hs hr hot hph huCom hj.1 hj.2⟩
  obtain ⟨hfAll, hfXor⟩ := hBR.corruptOpenedXor hr _ _ hfin
  simp only [HComState.allCommitted, finalCheckList, List.all_cons, Bool.and_eq_true] at hfAll
  obtain ⟨outV, houtV⟩ := Option.isSome_iff_exists.mp hfAll.1
  obtain ⟨wV, hwV⟩ := Option.isSome_iff_exists.mp hfAll.2.1
  have hwVeq : wV = r0 := (by dsimp only [wCom]; rw [hwV]; rfl : wCom _ = wV).symm.trans hOutW
  rw [xorBits_finalCheckList houtV hwV hcCom] at hfXor
  have houtEq := (zCheck_iff outV wV cCom e0 e1).mp hfXor.symm
  rw [houtV]; congr 1
  have hcCom' : (sim.simHCom.hcom.bank (1 - sender)).bits slotC = some cCom := hcCom
  simp only [hcCom', Option.getD_some] at hec
  rw [houtEq, hwVeq, hec]
  dsimp only [r0]
  generalize simBlockABranch c κ sender otId 0 d sim = r0'
  cases r0' <;> cases z <;> rfl

private theorem honest_blockA_eq {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} (ideal : ComOTState) {track : MidTrack}
    {sender : Fin 2} (hs : sender ∉ C)
    (hr : (1 - sender) ∉ C) {otId j : ℕ} (hj : j < majWidth κ)
    {surv delta : ℕ → Bool} {br br0 : Bool}
    (hMatch : ∀ k < privRep κ, surv k = trSurv κ (track sender otId) j k ∧
      (delta k ^^ br) = ((track sender otId).sDelta (pairIdx κ j k) ^^ br0))
    (hAll : ∀ k < privRep κ,
      ((sim.simHCom.hcom.bank sender).bits
        (aSlot (cap κ) κ otId j k (surv k) (delta k ^^ br))).isSome = true)
    (τ : FullTape (otCap κ) κ) :
    xorBits (realBank C (cap κ) (otCap κ) κ sim ideal track τ sender).bits
        (blockASlots (cap κ) κ otId surv delta br j) =
      if j = 0 then block0Val C κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) br0
      else if j < (track sender otId).sOpenedAlign then
        (if br0 then (track sender otId).sAlign1 j else (track sender otId).sAlign0 j) ^^
          block0Val C κ sender otId sim ideal (track sender otId) (getSlotTape τ sender otId) br0
      else
        rawA sim κ sender otId (getSlotTape τ sender otId)
          (rotIdx κ j 0 (trSurv κ (track sender otId) j 0))
          ((track sender otId).sDelta (pairIdx κ j 0) ^^ br0) ^^
        blockOthers C κ sender otId sim (track sender otId) (getSlotTape τ sender otId) j br0 := by
  have hblk : xorBits (realBank C (cap κ) (otCap κ) κ sim ideal track τ sender).bits
      (blockASlots (cap κ) κ otId surv delta br j) =
      xorRange (fun k => effA C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) (rotIdx κ j k (trSurv κ (track sender otId) j k))
        ((track sender otId).sDelta (pairIdx κ j k) ^^ br0)) (privRep κ) := by
    refine xorBits_blockASlots fun k hk => ?_
    have hge : ¬(aSlot (cap κ) κ otId j k (surv k) (delta k ^^ br) < cap κ) := by
      unfold aSlot a0Slot a1Slot otBase; split_ifs <;> omega
    have hm := hMatch k hk
    simp only [realBank, hs, ↓reduceIte, hge, hAll k hk,
      effScratchBit_aSlot C (cap κ) (otCap κ) κ sim ideal track τ sender hj hk]
    rw [hm.1, hm.2]
  rw [hblk]
  exact effBlockA_pivot_eq hj (privRep_pos κ) (by simp [pivOf, hr]) (by simp [hr])

/-- Helper for `recv_finish_sound`: every good block `j` has `effZ j = aBlock u 0`. -/
private theorem recv_finish_goodBlock {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData}
    (hph : sim.simRecv sender otId = .stage6Finish d) (τ : FullTape (otCap κ) κ)
    {j : ℕ} (hj : j < majWidth κ) (hgb : sender ∈ C → (track sender otId).sBadBlock j = false) :
    let c := cap κ
    let tr := track sender otId
    let t := getSlotTape τ sender otId
    let u := effU sender otId ideal tr t
    let rBankS := realBank C c (otCap κ) κ sim ideal track τ sender
    effZ C c κ sender otId sim ideal tr t j =
      xorBits rBankS.bits (blockASlots c κ otId (survSide κ d.cSBits d.cRBits 0)
        (fun k => d.deltaBits (pairIdx κ 0 k)) u 0) := by
  intro c tr t u rBankS
  have hR := hInv.recvSlot sender hr otId hot
  have hData := hR.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  have hOpenDel : (track sender otId).rOpenedDelta = numPairs κ := by
    simpa [hph] using hR.rOpenedDeltaEq
  let surv := survSide κ d.cSBits d.cRBits
  let delta := fun j' k' => d.deltaBits (pairIdx κ j' k')
  let aBlock : Bool → ℕ → Bool := fun br j' =>
    xorBits rBankS.bits (blockASlots c κ otId (surv j') (delta j') br j')
  have hSlotAll : ∀ j' < majWidth κ, ∀ br k, k < privRep κ →
      ((sim.simHCom.hcom.bank sender).bits
        (aSlot c κ otId j' k (surv j' k) (delta j' k ^^ br))).isSome = true :=
    fun j' hj' br k hk => by
    have haSome := hR.afterRotRecv j' hj' k hk (surv j' k) (by simp [hph, SimRecvPhase.stage])
    cases delta j' k ^^ br
    · exact haSome.1
    · exact haSome.2.1
  have hYeq : effBlockY C c κ sender otId sim ideal tr t j = aBlock u j := by
    symm
    refine xorBits_blockASlots (a := fun k =>
      effY C c κ sender otId sim ideal tr t (rotIdx κ j k (!tr.rAudSide (pairIdx κ j k))))
      fun k hk => ?_
    have hpLt : pairIdx κ j k < numPairs κ := pairIdx_lt hj hk
    have hAud : tr.rAudSide (pairIdx κ j k) =
        (d.cSBits (pairIdx κ j k) ^^ d.cRBits (pairIdx κ j k)) :=
      hData.2.2.1 _ (by simp [hph, SimRecvPhase.stage, hpLt])
    have hSurvEq : surv j k = !tr.rAudSide (pairIdx κ j k) := by simp [surv, survSide, hAud]
    have hDelEq : d.deltaBits (pairIdx κ j k) = tr.rDelta (pairIdx κ j k) :=
      hData.2.2.2.1 _ (hOpenDel ▸ hpLt)
    have hBEq : effB C κ sender otId ideal tr t (rotIdx κ j k (!tr.rAudSide (pairIdx κ j k))) =
        (delta j k ^^ u) := by
      have hdec := decodeRot_rotIdx (κ := κ) (j := j) hk (!tr.rAudSide (pairIdx κ j k))
      have hne : ((!tr.rAudSide (pairIdx κ j k)) == tr.rAudSide (pairIdx κ j k)) = false := by
        cases tr.rAudSide (pairIdx κ j k) <;> rfl
      have hpOpen : pairIdx κ j k < tr.rOpenedDelta := hOpenDel ▸ hpLt
      unfold effB
      rw [hdec]
      dsimp only
      simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hpOpen, beq_self_eq_true,
        Bool.and_true, decide_true, delta, hDelEq, u]
    have hslotSome := hSlotAll j hj u k hk
    by_cases hs : sender ∈ C
    · have hCoin : (track sender otId).rCoinSent = numPairs κ := by simpa [hph] using hR.rCoinSentEq
      have hCons := hR.corruptSendCoinTrack hs (pairIdx κ j k) (hCoin ▸ hpLt)
      dsimp only at hCons
      rw [show pairIdx κ j k / privRep κ = j from congrArg Prod.fst (decodePair_pairIdx hk),
        show pairIdx κ j k % privRep κ = k from congrArg Prod.snd (decodePair_pairIdx hk)] at hCons
      have hCons2 := hCons.2 (hgb hs)
      simp only [sideConsistent, Bool.and_eq_true, Bool.not_eq_true', sideDisagree,
        bne_eq_false_iff_eq] at hCons2
      obtain ⟨av, hav⟩ := Option.isSome_iff_exists.mp hslotSome
      simp only [rBankS, realBank, hs, ↓reduceIte, hav]
      congr 1
      have hdec := decodeRot_rotIdx (κ := κ) (j := j) hk (surv j k)
      unfold effY
      simp only [hs, ↓reduceIte, hBEq]
      rw [← hSurvEq,
        show rotIdx κ j k (surv j k) / 2 / privRep κ = j from congrArg RotCoord.block hdec,
        show rotIdx κ j k (surv j k) / 2 % privRep κ = k from congrArg RotCoord.idx hdec,
        show decide (rotIdx κ j k (surv j k) % 2 = 1) = surv j k from congrArg RotCoord.side hdec]
      cases hbr : delta j k ^^ u with
      | false =>
        have hc0 := hCons2.1
        rw [← hSurvEq] at hc0
        rw [hbr] at hav
        rw [hav, Option.getD_some] at hc0
        exact hc0.symm
      | true =>
        have hc1 := hCons2.2
        rw [← hSurvEq] at hc1
        rw [hbr] at hav
        rw [hav, Option.getD_some] at hc1
        exact hc1.symm
    · have haSlotGe : ¬(aSlot c κ otId j k (surv j k) (delta j k ^^ u) < c) := by
        unfold aSlot a0Slot a1Slot otBase
        split_ifs <;> omega
      simp only [rBankS, realBank, hs, ↓reduceIte, haSlotGe, hslotSome,
        effScratchBit_aSlot C c (otCap κ) κ sim ideal track τ sender hj hk]
      simp only [effY, hs, ↓reduceIte]
      rw [hSurvEq, hBEq]
  have hAlEq : (if u then tr.rAlign1 j else tr.rAlign0 j) = (aBlock u j ^^ aBlock u 0) := by
    by_cases hj0 : j = 0
    · subst hj0
      dsimp only [tr]
      simp only [hData.2.2.2.2.1, hData.2.2.2.2.2.1, ite_self]
      cases aBlock u 0 <;> rfl
    · obtain ⟨ha0, ha1⟩ := hData.2.2.2.2.2.2.1 j (by omega) (by simp [hph, SimRecvPhase.stage, hj])
      by_cases hs : sender ∈ C
      · have h0x := ((hInv.bankRel sender).corruptOpenedXor hs _ _ ha0).2
        have h1x := ((hInv.bankRel sender).corruptOpenedXor hs _ _ ha1).2
        simp only [alignList, xorBits_append] at h0x h1x
        cases u <;> simpa [aBlock, rBankS, realBank, hs]
      · have hAlHon : ∀ br v, (sim.simHCom.hcom.bank sender).opened
            (alignList c κ otId surv delta br j) = some v → v = (aBlock br j ^^ aBlock br 0) := by
          intro br v hop
          obtain ⟨hjAl, br0, hM, hvEq⟩ :=
            (hInv.senderSlot sender hs otId hot).honestAlignOpenDom hr surv delta br j (by omega)
              hj v hop
          have hbj := honest_blockA_eq ideal hs hr hj
            (fun k hk => ⟨(hM k hk).2.1, (hM k hk).2.2.2⟩) (hSlotAll j hj br) τ
          have hb0 := honest_blockA_eq ideal hs hr (by unfold majWidth; omega)
            (fun k hk => ⟨(hM k hk).1, (hM k hk).2.2.1⟩)
            (hSlotAll 0 (by unfold majWidth; omega) br) τ
          simp only [hj0, ↓reduceIte, hjAl] at hbj
          simp only [↓reduceIte] at hb0
          dsimp only [aBlock, rBankS]
          rw [hbj, hb0, hvEq]
          cases (if br0 then tr.sAlign1 j else tr.sAlign0 j) <;>
            cases block0Val C κ sender otId sim ideal tr t br0 <;> rfl
        cases u
        · exact hAlHon false _ ha0
        · exact hAlHon true _ ha1
  change effZ C c κ sender otId sim ideal tr t j = aBlock u 0
  simp only [effZ, hj, ↓reduceIte]
  rw [hYeq, hAlEq]
  cases aBlock u j <;> cases aBlock u 0 <;> rfl

/-- **Honest-receiver algebraic soundness (`recv_finish_sound`):** on a `.good` state with
`r = 1 - sender ∉ C` (covering BOTH `sender ∈ C` and `sender ∉ C`), at `.stage6Finish d` once
`slot0, slot1` and `(e0, e1)` are delivered, `effWire outWire ^^ (if c then e1 else e0)` equals
`ideal`'s selected bit `if c then m1 else m0` for EVERY tape `τ`. -/
private theorem recv_finish_sound {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId slot0 slot1 : ℕ} (hot : otId < otCap κ) (h0 : slot0 < cap κ) (h1 : slot1 < cap κ)
    {d : SimRecvData} {e0 e1 : Bool}
    (hph : sim.simRecv sender otId = .stage6Finish d)
    (he0 : (sim.simHCom.hcom.bank sender).opened
      (eOpenList (cap κ) κ otId (survSide κ d.cSBits d.cRBits 0)
        (fun k => d.deltaBits (pairIdx κ 0 k)) d.dBit slot0) = some e0)
    (he1 : (sim.simHCom.hcom.bank sender).opened
      (eOpenList (cap κ) κ otId (survSide κ d.cSBits d.cRBits 0)
        (fun k => d.deltaBits (pairIdx κ 0 k)) (!d.dBit) slot1) = some e1)
    (τ : FullTape (otCap κ) κ) :
    let tr := track sender otId
    let t := getSlotTape τ sender otId
    let cBit := idealChoiceBit sender otId ideal
    let m0 := ((ideal.hcomAnd.hcom.bank sender).bits slot0).getD false
    let m1 := ((ideal.hcomAnd.hcom.bank sender).bits slot1).getD false
    (effWire C (cap κ) κ sender otId sim ideal tr t (majCircuit κ).outWire ^^
      if cBit then e1 else e0) = (if cBit then m1 else m0) := by
  intro tr t cBit m0 m1
  let c := cap κ
  let rBankS := realBank C c (otCap κ) κ sim ideal track τ sender
  have hR := hInv.recvSlot sender hr otId hot
  have hBS := hInv.bankRel sender
  have hData := hR.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  have hOpenD : tr.rOpenedD = true := by simpa [hph] using hR.rOpenedDEq
  have hdBit : tr.rDBit = d.dBit := hData.2.2.2.2.2.2.2 hph
  let u := effU sender otId ideal tr t
  have huEq : u = (d.dBit ^^ cBit) := by simp [u, effU, hOpenD, hdBit, cBit]
  let a0 : Bool → Bool := fun br =>
    xorBits rBankS.bits (blockASlots c κ otId (survSide κ d.cSBits d.cRBits 0)
      (fun k => d.deltaBits (pairIdx κ 0 k)) br 0)
  have hEeq : ∀ br sl e, sl < c →
      (sim.simHCom.hcom.bank sender).opened
        (eOpenList c κ otId (survSide κ d.cSBits d.cRBits 0)
          (fun k => d.deltaBits (pairIdx κ 0 k)) br sl) = some e →
      e = (a0 br ^^ ((ideal.hcomAnd.hcom.bank sender).bits sl).getD false) := by
    intro br sl e hsl hop
    by_cases hs : sender ∈ C
    · obtain ⟨hAll, hXor⟩ := hBS.corruptOpenedXor hs _ _ hop
      simp only [HComState.allCommitted, eOpenList, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true] at hAll
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hAll.2
      rw [xorBits_eOpenList rfl hv] at hXor
      have hvId : (ideal.hcomAnd.hcom.bank sender).bits sl = some v := by
        rw [← hBS.corruptBits hs sl hsl, hv]
      simpa [a0, rBankS, realBank, hs, hvId] using hXor
    · obtain ⟨hOpE, br0, sub, hSub, hM, hDisj⟩ :=
        (hInv.senderSlot sender hs otId hot).honestEOpenDom hr _ _ br sl hsl e hop
      have hSlotAll : ∀ k < privRep κ, ((sim.simHCom.hcom.bank sender).bits
          (aSlot c κ otId 0 k (survSide κ d.cSBits d.cRBits 0 k)
            (d.deltaBits (pairIdx κ 0 k) ^^ br))).isSome = true := fun k hk => by
        have ha := hR.afterRotRecv 0 (by unfold majWidth; omega) k hk
          (survSide κ d.cSBits d.cRBits 0 k) (by simp [hph, SimRecvPhase.stage])
        cases d.deltaBits (pairIdx κ 0 k) ^^ br
        · exact ha.1
        · exact ha.2.1
      have ha0Eq := honest_blockA_eq ideal hs hr (by unfold majWidth; omega) hM hSlotAll τ
      simp only [↓reduceIte, block0Val, hOpE, targetE, hSub] at ha0Eq
      change e = (xorBits rBankS.bits _ ^^ _)
      rw [ha0Eq]
      rcases hDisj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simp only [beq_self_eq_true, ↓reduceIte]
        cases tr.sE0 <;> cases ((ideal.hcomAnd.hcom.bank sender).bits sub.slot0).getD false <;> rfl
      · have hne : ((!(track sender otId).sDBit) == (track sender otId).sDBit) = false := by
          cases (track sender otId).sDBit <;> rfl
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        cases (track sender otId).sE1 <;>
          cases ((ideal.hcomAnd.hcom.bank sender).bits sub.slot1).getD false <;> rfl
  have hOut : effWire C c κ sender otId sim ideal tr t (majCircuit κ).outWire = a0 u := by
    change evalMajCircuit κ (effZ C c κ sender otId sim ideal tr t) = a0 u
    refine evalMajCircuit_eq_of_majority ?_
    by_cases hs : sender ∈ C
    · have hNoFail : (track sender otId).sFailedAny = false :=
        hR.corruptSendNoFailAfterAudit hs (by simp [hph, SimRecvPhase.stage]) (by simp [hph])
      have hEsc := hR.noEscapeSend hs
      simp only [escapeSend, hNoFail, Bool.not_false, Bool.true_and, sBadCount] at hEsc
      refine (good_blocks_ge_threshold (not_le.mp (of_decide_eq_false hEsc))).trans
        (Finset.card_le_card fun j hj => ?_)
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact ⟨hj.1, recv_finish_goodBlock hInv hr hot hph τ hj.1 fun _ => hj.2⟩
    · have hall : (Finset.range (majWidth κ)).filter
          (fun j => effZ C c κ sender otId sim ideal tr t j = a0 u) = Finset.range (majWidth κ) :=
        Finset.filter_eq_self.mpr fun j hj =>
          recv_finish_goodBlock hInv hr hot hph τ (Finset.mem_range.mp hj) fun h => (hs h).elim
      rw [hall, Finset.card_range]; unfold majThreshold majWidth; omega
  have he0' : e0 = (a0 d.dBit ^^ m0) := hEeq d.dBit slot0 e0 h0 he0
  have he1' : e1 = (a0 (!d.dBit) ^^ m1) := hEeq (!d.dBit) slot1 e1 h1 he1
  rw [hOut, he0', he1']
  have hdEq : d.dBit = (cBit ^^ u) := by rw [huEq]; cases d.dBit <;> cases cBit <;> rfl
  have hsel : ∀ (b : Bool), a0 b = (if b then a0 true else a0 false) := by
    intro b; cases b <;> rfl
  rw [hdEq, hsel u, hsel (cBit ^^ u), hsel (!(cBit ^^ u))]
  exact beaver_select m0 m1 (a0 false) (a0 true) cBit u

end Cslib.Crypto.Protocols.UC
