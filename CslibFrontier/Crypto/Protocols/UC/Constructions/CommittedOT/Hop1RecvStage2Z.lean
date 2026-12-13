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
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1RecvHelpers
import CslibFrontier.Tactic.UpdateSimp

/-!
# Hop 1 (`comOTProtocol` ↔ `comOTMidMachine`): Receiver `stage2Z` Phase

Proves exact `0`-error single-step `midKernel` intertwining for the deterministic `stage2Z` phase.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Phase 8: Deterministic `stage2Z` -/

/-- Every Stage-2 block wire slot `zSlot c κ otId j` lies in the scratch region (`≥ c`). -/
theorem zSlot_not_lt_cap (c κ otId j : ℕ) : ¬(zSlot c κ otId j < c) := by
  unfold zSlot otBase
  omega

private theorem midKernel_recvStep_stage2Z_commit {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId j : ℕ} (hot : otId < otCap κ) {d : SimRecvData} (d0 d1 : Bool)
    (hph : sim.simRecv sender otId = .stage2Z d j) (hZero : j = 0 → d0 = false ∧ d1 = false)
    (τ : FullTape (otCap κ) κ) :
    let r := 1 - sender
    let surv := survSide κ d.cSBits d.cRBits
    let s1 := (sim.commitSlot r (zSlot (cap κ) κ otId j) false).openSlot
      r (zCheckList (cap κ) κ otId (surv j) j d0 d1) d0
    let next := if j + 1 < majWidth κ then SimRecvPhase.stage2Z d (j + 1) else .stage2Circ d 0
    let sim' := s1.setRecv sender otId next
    let tr' := track.set sender otId (if j = 0 then track sender otId else
      { track sender otId with
        rAlign0 := Function.update (track sender otId).rAlign0 j d0
        rAlign1 := Function.update (track sender otId).rAlign1 j d1 })
    let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
    let rd := realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
      (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true j
    let zVal := recvBlockY κ rd j ^^ if rd.uBit then d1 else d0
    let rd' : RecvOTData := { rd with wireVals := Function.update rd.wireVals j zVal }
    let nextR := if j + 1 < majWidth κ then RecvOTPhase.stage2Z rd' (j + 1) else .stage2Circ rd' 0
    (ProbOracleComp.runWith (realSubOracle C) (do
      let _ ← qHCom r (.commit (zSlot (cap κ) κ otId j) zVal)
      let _ ← qHCom r (.openLin (zCheckList (cap κ) κ otId (surv j) j d0 d1))
      return (ComOTNetR.ack, real.hyb.setRecv sender otId nextR)) (real.hcom, real.fot)).map
      (fun ((rOut, hyb'), (hcom', fot')) =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    PMF.pure ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
      packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal tr' τ)) := by
  intro r surv s1 next sim' tr' real rd zVal rd' nextR
  have hR0 := hInv.recvSlot sender hr otId hot
  have hj : j < majWidth κ := by simpa [hph] using hR0.idxBounds
  have hT0 := hR0.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  have hzOff : 9 * numPairs κ + 1 + j < comOTStride κ := by
    unfold comOTStride
    omega
  have hzEq : zSlot (cap κ) κ otId j = otBase (cap κ) κ otId + (9 * numPairs κ + 1 + j) := by
    unfold zSlot
    omega
  obtain ⟨hzLt, hzGe, hzNone⟩ := by
    have h := majWireSlot_bits_none hInv hr hot (w := j) (by simp [hph])
      (by simp [hph, recvWireLim]) (by omega)
    simpa only [majWireSlot, hj, ↓reduceIte] using h
  have hUOff : 9 * numPairs κ < comOTStride κ := by
    unfold comOTStride
    omega
  have hUOcc : ((sim.simHCom.hcom.bank r).bits (uSlot (cap κ) κ otId)).isSome = true :=
    uSlot_bits_isSome hInv hr hot (by simp [hph]) (by simp [hph, recvULim])
  let l0 := zCheckList (cap κ) κ otId (surv j) j d0 d1
  have hL0NU : l0.all (· < cap κ) = false := by simp [l0, zCheckList, hzGe]
  have hAud : ∀ k < privRep κ, (track sender otId).rAudSide (pairIdx κ j k) =
      (d.cSBits (pairIdx κ j k) ^^ d.cRBits (pairIdx κ j k)) := fun k hk =>
    hT0.2.2.1 (pairIdx κ j k) (by simp [hph, SimRecvPhase.stage, pairIdx_lt hj hk])
  have hBY := realBank_blockYSlots hInv hr hot hj hph τ
  have hzValEq : zVal = (effBlockY C (cap κ) κ sender otId sim ideal (track sender otId)
      (getSlotTape τ sender otId) j ^^
      if effU sender otId ideal (track sender otId) (getSlotTape τ sender otId) then d1
        else d0) := by
    dsimp only [zVal]
    rw [realRecvData_blockY_eq hj hAud]
    rfl
  let b1 : HComState := { real.hcom.hcom.bank r with
    bits := Function.update (real.hcom.hcom.bank r).bits (zSlot (cap κ) κ otId j) (some zVal) }
  have hYNeZ : ∀ k < privRep κ, ySlot (cap κ) κ otId j k (surv j k) ≠ zSlot (cap κ) κ otId j := by
    intro k hk
    have hrot := rotIdx_lt hj hk (surv j k)
    unfold numRots at hrot
    unfold ySlot zSlot
    omega
  have hUNeZ : uSlot (cap κ) κ otId ≠ zSlot (cap κ) κ otId j := by
    unfold uSlot zSlot
    omega
  have hUGe : ¬(uSlot (cap κ) κ otId < cap κ) := by
    unfold uSlot otBase
    omega
  have hAllC : b1.allCommitted l0 = true := by
    unfold HComState.allCommitted l0 zCheckList
    simp only [List.all_cons, List.all_append, Bool.and_eq_true]
    refine ⟨by simp [b1], ?_, ?_⟩
    · simp only [blockYSlots, List.all_map, List.all_eq_true, List.mem_range]
      intro k hk
      have hC := hBY.1
      simp only [HComState.allCommitted, blockYSlots, List.all_map, List.all_eq_true,
        List.mem_range, Function.comp_apply] at hC
      have hNe := hYNeZ k hk
      dsimp only [surv] at hNe
      dsimp only [b1, real, realOf, r, surv]
      simp [Function.update_of_ne hNe, hC k hk]
    · split_ifs
      · simp [b1, Function.update_of_ne hUNeZ, real, realOf, realBank, r, hr, hUGe, hUOcc]
      · simp
  have hXorL0 : xorBits b1.bits l0 = d0 := by
    have hBY1 : xorBits b1.bits (blockYSlots (cap κ) κ otId (surv j) j) =
        effBlockY C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ sender otId) j := by
      rw [← hBY.2]
      refine xorBits_congr fun x hx => ?_
      simp only [blockYSlots, List.mem_map, List.mem_range] at hx
      rcases hx with ⟨k, hk, rfl⟩
      simp [b1, real, realOf, r, Function.update_of_ne (hYNeZ k hk)]
    have hU1 : b1.bits (uSlot (cap κ) κ otId) =
        some (effU sender otId ideal (track sender otId) (getSlotTape τ sender otId)) := by
      simp [b1, Function.update_of_ne hUNeZ, real, realOf, realBank, r, hr, hUGe, hUOcc,
        effScratchBit_uSlot C (cap κ) (otCap κ) κ sim ideal track τ sender otId]
    have hZ1 : b1.bits (zSlot (cap κ) κ otId j) = some zVal := by simp [b1]
    rw [xorBits_zCheckList hZ1 hU1 hBY1, hzValEq]
    cases effBlockY C (cap κ) κ sender otId sim ideal (track sender otId)
      (getSlotTape τ sender otId) j <;>
      cases effU sender otId ideal (track sender otId) (getSlotTape τ sender otId) <;>
      cases d0 <;> cases d1 <;> rfl
  have hSimFrame : sim'.WireCommitFrame sim sender otId (zSlot (cap κ) κ otId j) :=
    ⟨rfl, rfl, rfl, rfl, fun s' ot' hne => setRecv_ne s1 sender s' otId ot' next hne,
      fun p hpr => by simp [sim', s1, r, ComOTSimState.setRecv, ComOTSimState.openSlot,
        ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_of_ne hpr],
      by simp [sim', s1, r, ComOTSimState.setRecv, ComOTSimState.openSlot,
        ComOTSimState.commitSlot, ComOTSimState.setBank]⟩
  have hSlotNeU : ∀ ot', uSlot (cap κ) κ ot' ≠ zSlot (cap κ) κ otId j := fun ot' hEq => by
    rw [hzEq] at hEq
    unfold uSlot at hEq
    have := otBase_add_inj hUOff hzOff hEq
    omega
  have hTrNe : ∀ s' ot', s' ≠ sender ∨ ot' ≠ otId → tr' s' ot' = track s' ot' := fun s' ot' hne =>
    MidTrack.set_ne track sender s' otId ot' _ hne
  have hTrSelf : (tr' sender otId).RecvWireSame (track sender otId) := by
    dsimp only [tr', SlotTrack.RecvWireSame]
    rw [MidTrack.set_self]
    split_ifs <;> simp
  obtain ⟨_, _, hU_eq, hB_eq, hY_eq, _⟩ := eff_eq_of_recv_wire_commit τ hSimFrame hSlotNeU hTrNe
    hTrSelf
  have hZ_self_ne : ∀ j' ≠ j,
      effZ C (cap κ) κ sender otId sim' ideal (tr' sender otId) (getSlotTape τ sender otId) j' =
        effZ C (cap κ) κ sender otId sim ideal (track sender otId) (getSlotTape τ sender otId) j' :=
    fun j' hne => by
      unfold effZ effBlockY
      dsimp only
      rw [hU_eq sender otId]
      have hA0 : (tr' sender otId).rAlign0 j' = (track sender otId).rAlign0 j' ∧
          (tr' sender otId).rAlign1 j' = (track sender otId).rAlign1 j' ∧
          (tr' sender otId).rAudSide = (track sender otId).rAudSide := by
        dsimp only [tr']
        rw [MidTrack.set_self]
        split_ifs
        · exact ⟨rfl, rfl, rfl⟩
        · refine ⟨?_, ?_, rfl⟩ <;> update_simp
      rw [hA0.1, hA0.2.1, hA0.2.2]
      by_cases hj' : j' < majWidth κ
      · simp only [hj', ↓reduceIte]
        exact congrArg (· ^^ _) (xorRange_congr fun k' _ => hY_eq sender otId _)
      · simp only [hj', ↓reduceIte]
  have hZ_self_j :
      effZ C (cap κ) κ sender otId sim' ideal (tr' sender otId) (getSlotTape τ sender otId) j =
        zVal := by
    unfold effZ effBlockY
    simp only [hj, ↓reduceIte]
    rw [hU_eq sender otId, hzValEq, hTrSelf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      xorRange_congr fun k' _ => hY_eq sender otId _]
    congr 1
    by_cases hj0 : j = 0
    · subst hj0
      obtain ⟨rfl, rfl⟩ := hZero rfl
      simp [tr', MidTrack.set_self, hR0.rAlignZero.1, hR0.rAlignZero.2]
    · simp [tr', MidTrack.set_self, hj0]
  have hStep1 := realHCom_stepInput_commit_nonUser hInv hr hzLt hzGe hzNone zVal τ
  let b2 : HComState := { b1 with opened := Function.update b1.opened l0 (some d0) }
  have hStep2 : HComAndState.stepInput r (.openLin l0)
      { real.hcom with hcom := { bank := Function.update real.hcom.hcom.bank r b1 } } =
      (none, { real.hcom with hcom := { bank := Function.update real.hcom.hcom.bank r b2 } }) := by
    simp [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, hAllC, hXorL0,
      Function.update_idem, b2]
  dsimp only [r, l0, real, b1] at hStep2
  simp only [ProbOracleComp.runWith_bind, realSubOracle_qHCom hr, r, real, hStep1, hStep2,
    PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  exact congrArg (PMF.pure ∘ fun s => (_, packReal cap otCap κ C s))
    (realOf_recv_wire_commit (sim := sim) (sim' := sim') (track := track) (tr' := tr')
      hInv hr (by simp [hph]) hzGe zVal nextR (Function.update b1.opened l0 (some d0))
      real.hcom.andSlots τ hSimFrame hSlotNeU
      (by
        dsimp only [b1, real]
        rw [realBank_opened_update_nonUser hr τ hL0NU d0]
        simp [realOf, realBank, r, hr, sim', s1, l0, ComOTSimState.setRecv, ComOTSimState.openSlot,
          ComOTSimState.commitSlot, ComOTSimState.setBank])
      rfl hTrNe hTrSelf
      (fun w hw => by
        simp only [hph, recvWireLim] at hw
        exact ⟨fun _ => hZ_self_ne w (by omega), fun h => absurd (by omega) h⟩)
      (by rw [effScratchBit_zSlot C (cap κ) (otCap κ) κ sim' ideal tr' τ sender hj, hZ_self_j])
      (by
        have hSimRSelf : sim'.simRecv sender otId = next := by simp [sim', ComOTSimState.setRecv]
        simp only [realRecvPhase, hr, ↓reduceIte, hSimRSelf, next, nextR]
        have hDataEq : rd' = realRecvData C (cap κ) κ sender otId sim' ideal (tr' sender otId)
            (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true (j + 1) :=
          realRecvData_wireVals_succ (hB_eq sender otId) (hY_eq sender otId) (hU_eq sender otId)
            (fun w hw => by
              unfold effWire
              rw [evalMajWires_input κ _ (by omega), evalMajWires_input κ _ (by omega),
                hZ_self_ne w (by omega)])
            (by
              unfold effWire
              rw [evalMajWires_input κ _ hj, hZ_self_j])
        by_cases hlt : j + 1 < majWidth κ
        · simp only [hlt, ↓reduceIte, hDataEq]
        · have hEqM : j + 1 = majWidth κ := by omega
          simp only [hlt, ↓reduceIte]
          rw [hEqM] at hDataEq
          simp only [hDataEq]))

private theorem midKernel_recvStep_stage2Z {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {j : ℕ}
    (hph : sim.simRecv sender otId = .stage2Z d j) :
    let r := 1 - sender
    let sBank := sim.simHCom.hcom.bank sender
    let surv := survSide κ d.cSBits d.cRBits
    let delta := fun j' k' => d.deltaBits (pairIdx κ j' k')
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) :=
      if j = 0 then
        let s1 := (sim.commitSlot r (zSlot (cap κ) κ otId 0) false).openSlot
          r (zCheckList (cap κ) κ otId (surv 0) 0 false false) false
        let next := if 1 < majWidth κ then SimRecvPhase.stage2Z d 1 else .stage2Circ d 0
        return (.ack, s1.setRecv sender otId next)
      else
        let l0 := alignList (cap κ) κ otId surv delta false j
        let l1 := alignList (cap κ) κ otId surv delta true j
        if (!sBank.openDelivered l0 && sBank.aborted) ||
            (!sBank.openDelivered l1 && sBank.aborted) then do
          let _ ← queryNet (.inr (.abortOT sender otId r))
          return (.ack, sim.setRecv sender otId .aborted)
        else if sBank.openDelivered l0 && sBank.openDelivered l1 then
          match sBank.opened l0, sBank.opened l1 with
          | some d0, some d1 =>
            let s1 := (sim.commitSlot r (zSlot (cap κ) κ otId j) false).openSlot
              r (zCheckList (cap κ) κ otId (surv j) j d0 d1) d0
            let next :=
                if j + 1 < majWidth κ then SimRecvPhase.stage2Z d (j + 1) else .stage2Circ d 0
            return (.ack, s1.setRecv sender otId next)
          | _, _ => return (.ack, sim)
        else return (.ack, sim)
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleRecvStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((rOut, hyb'), (hcom', fot')) =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind fun ((rOut, s'), id') =>
      let tr' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.recvStep sender otId))) sim s' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ)) := by
  intro r sBank surv delta simComp
  by_cases hj0 : j = 0
  · subst hj0
    let s1 := (sim.commitSlot r (zSlot (cap κ) κ otId 0) false).openSlot
      r (zCheckList (cap κ) κ otId (surv 0) 0 false false) false
    let next := if 1 < majWidth κ then SimRecvPhase.stage2Z d 1 else .stage2Circ d 0
    refine recvStep_pure_pointwise (sim' := s1.setRecv sender otId next) (ideal' := ideal)
      (track' := track) (rOut := .ack)
      (by simp [simComp, s1, next, ProbOracleComp.runWith_pure])
      (by simp [updateTrack, hr, hot, updateTrackRecvStep, hph, MidTrack.set_self_eq])
      fun τ => ?_
    have hPh : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.recvPhase sender otId =
        .stage2Z (realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true 0) 0 := by
      simp [realOf, realRecvPhase, hr, hph]
    have hC := midKernel_recvStep_stage2Z_commit hInv hr hot false false hph (fun _ => ⟨rfl, rfl⟩) τ
    simp only [↓reduceIte, MidTrack.set_self_eq, realRecvData] at hC
    simpa [handleRecvStep, hPh, realRecvData, surv, s1, next] using hC
  · let l0 := alignList (cap κ) κ otId surv delta false j
    let l1 := alignList (cap κ) κ otId surv delta true j
    have hAlignNU : ∀ br, (alignList (cap κ) κ otId surv delta br j).all (· < cap κ) = false :=
      fun br => alignList_not_user (cap κ) κ otId surv delta br j
    have hQOp : ∀ l, l.all (· < cap κ) = false → ∀ τ,
        (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput (1 - sender) (.queryOpen
          l) =
          (if sBank.openDelivered l then (sBank.opened l).map (HComAndOutput.openedLin l)
           else if sBank.aborted then some .aborted else none,
           (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom) := fun l hnu τ =>
      realHCom_queryOpen_eq sender hnu τ
    have hNoAbOp : ∀ l (o : Option Bool),
        (o.map (HComAndOutput.openedLin l) == some .aborted) = false := fun _ o => by
      cases o <;> rfl
    by_cases hAb : ((!sBank.openDelivered l0 && sBank.aborted) ||
        (!sBank.openDelivered l1 && sBank.aborted)) = true
    · have hAbR : ((if sBank.openDelivered l0 then (sBank.opened l0).map (HComAndOutput.openedLin
        l0)
            else if sBank.aborted then some .aborted else none) == some .aborted ||
          (if sBank.openDelivered l1 then (sBank.opened l1).map (HComAndOutput.openedLin l1)
            else if sBank.aborted then some .aborted else none) == some .aborted) = true := by
        revert hAb
        cases sBank.openDelivered l0 <;> cases sBank.openDelivered l1 <;> cases sBank.aborted <;>
          simp [hNoAbOp]
      have hTrAb : updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.recvStep sender otId)))
          sim (sim.setRecv sender otId .aborted) track = track := by
        have hNotBoth : ¬(sBank.openDelivered l0 && sBank.openDelivered l1) = true := by
          revert hAb
          cases sBank.openDelivered l0 <;> cases sBank.openDelivered l1 <;> cases sBank.aborted <;>
            simp
        have hNotBoth' : (sBank.openDelivered l0 && sBank.openDelivered l1) = false :=
          Bool.eq_false_iff.mpr hNotBoth
        dsimp only [sBank, l0, l1, surv, delta] at hNotBoth'
        simp [updateTrack, hr, hot, updateTrackRecvStep, hph, hj0, hNotBoth', MidTrack.set_self_eq]
      refine recvStep_pure_pointwise (sim' := sim.setRecv sender otId .aborted)
        (ideal' := (ComOTState.stepBackdoor (.abortOT sender otId (1 - sender)) ideal).2)
        (track' := track) (rOut := .ack)
        (by
          dsimp only [simComp]
          simp only [hj0, ↓reduceIte]
          dsimp only [l0, l1] at hAb
          simp only [r, hAb, ↓reduceIte]
          exact runWith_recv_abort sender otId)
        hTrAb fun τ => ?_
      have hPh : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.recvPhase sender otId =
          .stage2Z (realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
            (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true j) j := by
        simp [realOf, realRecvPhase, hr, hph]
      have hQ0 := hQOp l0 (hAlignNU false) τ
      have hQ1 := hQOp l1 (hAlignNU true) τ
      dsimp only [l0, l1, surv, delta] at hQ0 hQ1 hAbR
      simp only [handleRecvStep, hPh, hj0, ↓reduceIte, realRecvData, ProbOracleComp.runWith_bind,
        realSubOracle_qHCom hr, hQ0, hQ1, hAbR,
        PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map, realOf_recv_abort hr otId τ]
    · have hAbF : ((!sBank.openDelivered l0 && sBank.aborted) ||
          (!sBank.openDelivered l1 && sBank.aborted)) = false := Bool.eq_false_iff.mpr hAb
      have hAbRF : ((if sBank.openDelivered l0 then (sBank.opened l0).map (HComAndOutput.openedLin
          l0)
            else if sBank.aborted then some .aborted else none) == some .aborted ||
          (if sBank.openDelivered l1 then (sBank.opened l1).map (HComAndOutput.openedLin l1)
            else if sBank.aborted then some .aborted else none) == some .aborted) = false := by
        revert hAbF
        cases sBank.openDelivered l0 <;> cases sBank.openDelivered l1 <;> cases sBank.aborted <;>
          simp [hNoAbOp]
      by_cases hDel : (sBank.openDelivered l0 && sBank.openDelivered l1) = true
      · have hD0 : sBank.openDelivered l0 = true := (Bool.and_eq_true _ _).mp hDel |>.1
        have hD1 : sBank.openDelivered l1 = true := (Bool.and_eq_true _ _).mp hDel |>.2
        obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp ((hInv.bankRel sender).openDelOpened l0 hD0)
        obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.mp ((hInv.bankRel sender).openDelOpened l1 hD1)
        let s1 := (sim.commitSlot r (zSlot (cap κ) κ otId j) false).openSlot
          r (zCheckList (cap κ) κ otId (surv j) j d0 d1) d0
        let next := if j + 1 < majWidth κ then SimRecvPhase.stage2Z d (j + 1) else .stage2Circ d 0
        let tr' := track.set sender otId
          { track sender otId with
            rAlign0 := Function.update (track sender otId).rAlign0 j d0
            rAlign1 := Function.update (track sender otId).rAlign1 j d1 }
        refine recvStep_pure_pointwise (sim' := s1.setRecv sender otId next) (ideal' := ideal)
          (track' := tr') (rOut := .ack)
          (by
            dsimp only [simComp]
            simp only [hj0, ↓reduceIte]
            dsimp only [l0, l1] at hAbF hDel hd0 hd1
            simp [sBank, hAbF, hDel, hd0, hd1, s1, next, ProbOracleComp.runWith_pure])
          (by
            dsimp only [sBank, l0, l1, surv, delta] at hDel hd0 hd1
            simp [updateTrack, hr, hot, updateTrackRecvStep, hph, hj0, hDel, hd0, hd1, tr'])
          fun τ => ?_
        let rd := realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true j
        have hPh : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.recvPhase sender otId =
            .stage2Z rd j := by
          simp [rd, realOf, realRecvPhase, hr, hph]
        have hQ0 := hQOp l0 (hAlignNU false) τ
        have hQ1 := hQOp l1 (hAlignNU true) τ
        dsimp only [sBank, l0, l1, surv, delta] at hQ0 hQ1 hAbRF hD0 hD1 hd0 hd1
        have hC := midKernel_recvStep_stage2Z_commit hInv hr hot d0 d1 hph (fun h => absurd h hj0) τ
        simp only [hj0, ↓reduceIte] at hC
        have hcS : rd.cSBits = d.cSBits := rfl
        have hcR : rd.cRBits = d.cRBits := rfl
        have hdB : rd.deltaBits = d.deltaBits := rfl
        have hUrd : rd.uBit =
            effU sender otId ideal (track sender otId) (getSlotTape τ sender otId) := rfl
        simp only [handleRecvStep, hPh, hj0, ↓reduceIte, hcS, hcR, hdB, ProbOracleComp.runWith_bind,
          realSubOracle_qHCom hr, hQ0, hQ1, hAbRF, Bool.false_eq_true, PMF.pure_bind]
        simp only [hD0, hD1, hd0, hd1, Option.map_some, ↓reduceIte]
        simpa only [r, surv, rd, hUrd, hcS, hcR, hdB] using hC
      · have hDelF : (sBank.openDelivered l0 && sBank.openDelivered l1) = false :=
          Bool.eq_false_iff.mpr hDel
        refine recvStep_pure_pointwise (sim' := sim) (ideal' := ideal)
          (track' := track) (rOut := .ack)
          (by
            dsimp only [simComp]
            simp only [hj0, ↓reduceIte]
            dsimp only [l0, l1] at hAbF hDelF
            simp [hAbF, hDelF, ProbOracleComp.runWith_pure])
          (by
            dsimp only [sBank, l0, l1, surv, delta] at hDelF
            simp [updateTrack, hr, hot, updateTrackRecvStep, hph, hj0, hDelF,
              MidTrack.set_self_eq])
          fun τ => ?_
        let rd := realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true j
        have hPh : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.recvPhase sender otId =
            .stage2Z rd j := by
          simp [rd, realOf, realRecvPhase, hr, hph]
        have hQ0 := hQOp l0 (hAlignNU false) τ
        have hQ1 := hQOp l1 (hAlignNU true) τ
        dsimp only [l0, l1, surv, delta] at hQ0 hQ1 hAbRF hAbF hDelF
        have hcS : rd.cSBits = d.cSBits := rfl
        have hcR : rd.cRBits = d.cRBits := rfl
        have hdB : rd.deltaBits = d.deltaBits := rfl
        simp only [handleRecvStep, hPh, hj0, ↓reduceIte, hcS, hcR, hdB, ProbOracleComp.runWith_bind,
          realSubOracle_qHCom hr, hQ0, hQ1, hAbRF, Bool.false_eq_true, PMF.pure_bind]
        revert hAbF hDelF
        cases h1 : sBank.openDelivered (alignList (cap κ) κ otId (survSide κ d.cSBits d.cRBits)
              (fun j' k' => d.deltaBits (pairIdx κ j' k')) false j) <;>
          cases h2 : sBank.openDelivered (alignList (cap κ) κ otId (survSide κ d.cSBits d.cRBits)
              (fun j' k' => d.deltaBits (pairIdx κ j' k')) true j) <;>
          cases h3 : sBank.aborted <;>
          intro hAbF hDelF
        all_goals first
          | (simp at hAbF
             done)
          | (simp at hDelF
             done)
          | (simp only [Bool.false_eq_true, ↓reduceIte]
             cases sBank.opened (alignList (cap κ) κ otId (survSide κ d.cSBits d.cRBits)
               (fun j' k' => d.deltaBits (pairIdx κ j' k')) false j) <;>
             cases sBank.opened (alignList (cap κ) κ otId (survSide κ d.cSBits d.cRBits)
               (fun j' k' => d.deltaBits (pairIdx κ j' k')) true j) <;>
             simp [ProbOracleComp.runWith_pure])

end Cslib.Crypto.Protocols.UC
