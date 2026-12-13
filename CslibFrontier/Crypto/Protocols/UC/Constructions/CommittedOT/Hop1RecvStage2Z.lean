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
# Hop 1 (`comOTProtocol` ↔ `midMachine`): Receiver `stage2Z` Phase

Proves exact `0`-error single-step `midKernel` intertwining for the deterministic `stage2Z` phase.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Phase 8: Deterministic `stage2Z` -/

/-- Every Stage-2 block wire slot `zSlot c κ otId j` lies in the scratch region (`≥ c`). -/
theorem zSlot_not_lt_cap (c κ otId j : ℕ) : ¬(zSlot c κ otId j < c) := by
  unfold zSlot otBase; omega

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
  have hzOff : 9 * numPairs κ + 1 + j < comOTStride κ := by unfold comOTStride; omega
  have hzEq : zSlot (cap κ) κ otId j = otBase (cap κ) κ otId + (9 * numPairs κ + 1 + j) := by
    unfold zSlot; omega
  have hzLt : zSlot (cap κ) κ otId j < cap κ + otCap κ * comOTStride κ :=
    hzEq ▸ otBase_add_lt hot hzOff
  have hzGe : ¬(zSlot (cap κ) κ otId j < cap κ) := zSlot_not_lt_cap (cap κ) κ otId j
  have hzNone : (sim.simHCom.hcom.bank r).bits (zSlot (cap κ) κ otId j) = none := by
    have hOcc := (hInv.bankRel r).honestScratchBits hr _ (by omega) hzLt false (by
      rw [hzEq, slotOTId_eq_of_offset hzOff, slotOff_eq_of_offset hzOff, fin2_sub_self]
      simp only [scratchOcc, show ¬(9 * numPairs κ + 1 + j < 4 * numPairs κ) by omega,
        show ¬(9 * numPairs κ + 1 + j < 5 * numPairs κ) by omega,
        show ¬(9 * numPairs κ + 1 + j < 9 * numPairs κ) by omega,
        show 9 * numPairs κ + 1 + j ≠ 9 * numPairs κ by omega, ↓reduceIte, hph, recvWireLim,
        show 9 * numPairs κ + 1 + j - (9 * numPairs κ + 1) = j by omega,
        lt_self_iff_false, decide_false])
    cases h : (sim.simHCom.hcom.bank r).bits _ <;> simp [h] at hOcc ⊢
  have hUOff : 9 * numPairs κ < comOTStride κ := by unfold comOTStride; omega
  have hUOcc : ((sim.simHCom.hcom.bank r).bits (uSlot (cap κ) κ otId)).isSome = true := by
    refine (hInv.bankRel r).honestScratchBits hr _ (by unfold otBase; omega)
      (otBase_add_lt hot hUOff) true ?_
    rw [slotOTId_eq_of_offset hUOff, slotOff_eq_of_offset hUOff, fin2_sub_self]
    simp only [scratchOcc, show ¬(9 * numPairs κ < 4 * numPairs κ) by omega,
      show ¬(9 * numPairs κ < 5 * numPairs κ) by omega,
      show ¬(9 * numPairs κ < 9 * numPairs κ) by omega, ↓reduceIte, hph, recvULim]
  let l0 := zCheckList (cap κ) κ otId (surv j) j d0 d1
  have hL0NU : l0.all (· < cap κ) = false := by simp [l0, zCheckList, hzGe]
  have hAud : ∀ k < privRep κ, (track sender otId).rAudSide (pairIdx κ j k) =
      (d.cSBits (pairIdx κ j k) ^^ d.cRBits (pairIdx κ j k)) := fun k hk =>
    hT0.2.2.1 (pairIdx κ j k) (by simp [hph, SimRecvPhase.stage, pairIdx_lt hj hk])
  have hBY := realBank_blockYSlots hInv hr hot hj hph τ
  have hRB_y : recvBlockY κ rd j = effBlockY C (cap κ) κ sender otId sim ideal (track sender otId)
      (getSlotTape τ sender otId) j := realRecvData_blockY_eq hj hAud
  have hzValEq : zVal = (effBlockY C (cap κ) κ sender otId sim ideal (track sender otId)
      (getSlotTape τ sender otId) j ^^
      if effU sender otId ideal (track sender otId) (getSlotTape τ sender otId) then d1
        else d0) := by
    dsimp only [zVal]; rw [hRB_y]; simp [rd, realRecvData]
  have hCap' : (real.hcom.hcom.bank r).cap = cap κ + otCap κ * comOTStride κ := by
    simp [real, realOf, realBank, r, hr, (hInv.bankRel r).simCap]
  have hzRNone : (real.hcom.hcom.bank r).bits (zSlot (cap κ) κ otId j) = none := by
    simp [real, realOf, realBank, r, hr, hzGe, hzNone]
  let b1 : HComState := { real.hcom.hcom.bank r with
    bits := Function.update (real.hcom.hcom.bank r).bits (zSlot (cap κ) κ otId j) (some zVal) }
  have hYNeZ : ∀ k < privRep κ, ySlot (cap κ) κ otId j k (surv j k) ≠ zSlot (cap κ) κ otId j := by
    intro k hk; have hrot := rotIdx_lt hj hk (surv j k); unfold numRots at hrot
    unfold ySlot zSlot; omega
  have hUNeZ : uSlot (cap κ) κ otId ≠ zSlot (cap κ) κ otId j := by unfold uSlot zSlot; omega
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
      · simp [b1, Function.update_of_ne hUNeZ, real, realOf, realBank, r, hr,
          show ¬(uSlot (cap κ) κ otId < cap κ) by unfold uSlot otBase; omega, hUOcc]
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
      simp [b1, Function.update_of_ne hUNeZ, real, realOf, realBank, r, hr,
        show ¬(uSlot (cap κ) κ otId < cap κ) by unfold uSlot otBase; omega, hUOcc,
        effScratchBit_uSlot C (cap κ) (otCap κ) κ sim ideal track τ sender otId]
    have hZ1 : b1.bits (zSlot (cap κ) κ otId j) = some zVal := by simp [b1]
    rw [xorBits_zCheckList hZ1 hU1 hBY1, hzValEq]
    generalize effBlockY C (cap κ) κ sender otId sim ideal (track sender otId)
      (getSlotTape τ sender otId) j = yB
    generalize effU sender otId ideal (track sender otId) (getSlotTape τ sender otId) = uB
    cases yB <;> cases uB <;> cases d0 <;> cases d1 <;> rfl
  have hA_eq : ∀ s' ot' r' b',
      effA C (cap κ) κ s' ot' sim' ideal (tr' s' ot') (getSlotTape τ s' ot') r' b' =
        effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') r' b' :=
          fun s' ot' r' b' => by
    have hTrS : (tr' s' ot').sCS = (track s' ot').sCS ∧ (tr' s' ot').sCR = (track s' ot').sCR ∧
        (tr' s' ot').sDelta = (track s' ot').sDelta ∧
          (tr' s' ot').sAlign0 = (track s' ot').sAlign0 ∧
        (tr' s' ot').sAlign1 = (track s' ot').sAlign1 ∧ (tr' s' ot').sDBit = (track s' ot').sDBit ∧
        (tr' s' ot').sE0 = (track s' ot').sE0 ∧ (tr' s' ot').sE1 = (track s' ot').sE1 ∧
        (tr' s' ot').sOpenedCoin = (track s' ot').sOpenedCoin ∧
        (tr' s' ot').sOpenedAlign = (track s' ot').sOpenedAlign ∧
        (tr' s' ot').sOpenedE = (track s' ot').sOpenedE ∧
          (tr' s' ot').pivot = (track s' ot').pivot := by
      by_cases hso : s' = sender ∧ ot' = otId
      · obtain ⟨hsEq, hotEq⟩ := hso; subst s'; subst ot'
        dsimp only [tr']; rw [MidTrack.set_self]; split_ifs <;>
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · dsimp only [tr']; rw [MidTrack.set_ne track sender s' otId ot' _ (not_and_or.mp hso)]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hBitsU : (sim'.simHCom.hcom.bank (1 - s')).bits (uSlot (cap κ) κ ot') =
        (sim.simHCom.hcom.bank (1 - s')).bits (uSlot (cap κ) κ ot') := by
      have hneU : uSlot (cap κ) κ ot' ≠ zSlot (cap κ) κ otId j := by
        rw [hzEq]; unfold uSlot; intro hEq
        have := otBase_add_inj hUOff hzOff hEq; omega
      by_cases hqr : 1 - s' = r
      · rw [hqr]; simp only [sim', s1, ComOTSimState.setRecv, ComOTSimState.openSlot,
          ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_self]
        exact Function.update_of_ne hneU _ _
      · simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
          ComOTSimState.setBank, Function.update_of_ne hqr]
    exact effA_congr_fields (sim₁ := sim') (sim₂ := sim) rfl hBitsU rfl rfl
      hTrS.1 hTrS.2.1 hTrS.2.2.1 hTrS.2.2.2.1 hTrS.2.2.2.2.1 hTrS.2.2.2.2.2.1
      hTrS.2.2.2.2.2.2.1 hTrS.2.2.2.2.2.2.2.1 hTrS.2.2.2.2.2.2.2.2.2.1
      hTrS.2.2.2.2.2.2.2.2.2.2.1 hTrS.2.2.2.2.2.2.2.2.2.2.2 rfl r' b'
  have hCS_eq : ∀ s' ot' p, effCS κ (tr' s' ot') (getSlotTape τ s' ot') p =
      effCS κ (track s' ot') (getSlotTape τ s' ot') p := fun s' ot' p => by
    unfold effCS
    by_cases hso : s' = sender ∧ ot' = otId
    · obtain ⟨hsEq, hotEq⟩ := hso; subst s'; subst ot'
      simp only [tr', MidTrack.set_self]; split_ifs <;> rfl
    · simp only [tr', MidTrack.set_ne track sender s' otId ot' _ (not_and_or.mp hso)]
  have hU_eq : ∀ s' ot', effU s' ot' ideal (tr' s' ot') (getSlotTape τ s' ot') =
      effU s' ot' ideal (track s' ot') (getSlotTape τ s' ot') := fun s' ot' => by
    unfold effU
    by_cases hso : s' = sender ∧ ot' = otId
    · obtain ⟨hsEq, hotEq⟩ := hso; subst s'; subst ot'
      simp only [tr', MidTrack.set_self]; split_ifs <;> rfl
    · simp only [tr', MidTrack.set_ne track sender s' otId ot' _ (not_and_or.mp hso)]
  have hB_eq : ∀ s' ot' r', effB C κ s' ot' ideal (tr' s' ot') (getSlotTape τ s' ot') r' =
      effB C κ s' ot' ideal (track s' ot') (getSlotTape τ s' ot') r' := fun s' ot' r' => by
    unfold effB; dsimp only; rw [hU_eq s' ot']
    by_cases hso : s' = sender ∧ ot' = otId
    · obtain ⟨hsEq, hotEq⟩ := hso; subst s'; subst ot'
      simp only [tr', MidTrack.set_self]; split_ifs <;> rfl
    · simp only [tr', MidTrack.set_ne track sender s' otId ot' _ (not_and_or.mp hso)]
  have hY_eq : ∀ s' ot' r',
      effY C (cap κ) κ s' ot' sim' ideal (tr' s' ot') (getSlotTape τ s' ot') r' =
        effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') r' :=
          fun s' ot' r' => by
    unfold effY; dsimp only; rw [hB_eq s' ot' r']; split_ifs <;> [rfl; exact hA_eq ..]
  have hZ_other : ∀ s' ot', s' ≠ sender ∨ ot' ≠ otId →
      effZ C (cap κ) κ s' ot' sim' ideal (tr' s' ot') (getSlotTape τ s' ot') =
        effZ C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') := fun s' ot' hne =>
    funext fun j' => by
      unfold effZ effBlockY; dsimp only
      have hTrNe : tr' s' ot' = track s' ot' := MidTrack.set_ne track sender s' otId ot' _ hne
      have hA : (tr' s' ot').rAlign0 j' = (track s' ot').rAlign0 j' ∧
          (tr' s' ot').rAlign1 j' = (track s' ot').rAlign1 j' ∧
          (tr' s' ot').rAudSide = (track s' ot').rAudSide := by
        rw [hTrNe]; exact ⟨rfl, rfl, rfl⟩
      rw [hU_eq s' ot', hA.1, hA.2.1, hA.2.2]
      by_cases hj' : j' < majWidth κ
      · simp only [hj', ↓reduceIte]
        exact congrArg (· ^^ _) (xorRange_congr fun k' _ => hY_eq s' ot' _)
      · simp only [hj', ↓reduceIte]
  have hZ_self_ne : ∀ j' ≠ j,
      effZ C (cap κ) κ sender otId sim' ideal (tr' sender otId) (getSlotTape τ sender otId) j' =
        effZ C (cap κ) κ sender otId sim ideal (track sender otId) (getSlotTape τ sender otId) j' :=
          fun j' hne => by
    unfold effZ effBlockY; dsimp only; rw [hU_eq sender otId]
    have hA0 : (tr' sender otId).rAlign0 j' = (track sender otId).rAlign0 j' ∧
        (tr' sender otId).rAlign1 j' = (track sender otId).rAlign1 j' ∧
        (tr' sender otId).rAudSide = (track sender otId).rAudSide := by
      dsimp only [tr']; rw [MidTrack.set_self]; split_ifs <;>
        simp [Function.update_of_ne hne]
    rw [hA0.1, hA0.2.1, hA0.2.2]
    by_cases hj' : j' < majWidth κ
    · simp only [hj', ↓reduceIte]
      exact congrArg (· ^^ _) (xorRange_congr fun k' _ => hY_eq sender otId _)
    · simp only [hj', ↓reduceIte]
  have hZ_self_j :
      effZ C (cap κ) κ sender otId sim' ideal (tr' sender otId) (getSlotTape τ sender otId) j =
        zVal := by
    unfold effZ effBlockY; simp only [hj, ↓reduceIte]; rw [hU_eq sender otId, hzValEq]
    have hAudS : (tr' sender otId).rAudSide = (track sender otId).rAudSide := by
      dsimp only [tr']; rw [MidTrack.set_self]; split_ifs <;> rfl
    rw [hAudS, xorRange_congr fun k' _ => hY_eq sender otId _]
    congr 1; by_cases hj0 : j = 0
    · subst hj0; obtain ⟨rfl, rfl⟩ := hZero rfl
      simp [tr', MidTrack.set_self, hR0.rAlignZero.1, hR0.rAlignZero.2]
    · simp [tr', MidTrack.set_self, hj0]
  let b2 : HComState := { b1 with opened := Function.update b1.opened l0 (some d0) }
  have hStep1 : HComAndState.stepInput r (.commit (zSlot (cap κ) κ otId j) zVal) real.hcom =
      (none, { real.hcom with
        hcom := { bank := Function.update real.hcom.hcom.bank r b1 } }) := by
    simp [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, hCap', hzLt,
      hzRNone, b1]
  have hStep2 : HComAndState.stepInput r (.openLin l0)
      { real.hcom with hcom := { bank := Function.update real.hcom.hcom.bank r b1 } } =
      (none, { real.hcom with
        hcom := { bank := Function.update real.hcom.hcom.bank r b2 } }) := by
    simp [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, hAllC, hXorL0,
      Function.update_idem, b2]
  dsimp only [r, l0] at hStep1 hStep2
  simp only [ProbOracleComp.runWith_bind, realSubOracle_qHCom hr, r, hStep1, hStep2,
    PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  have hSimBankSelf : sim'.simHCom.hcom.bank r =
      { (sim.simHCom.hcom.bank r) with
        bits := Function.update (sim.simHCom.hcom.bank r).bits (zSlot (cap κ) κ otId j) (some false)
        opened := Function.update (sim.simHCom.hcom.bank r).opened l0 (some d0) } := by
    simp [sim', s1, l0, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
      ComOTSimState.setBank]
  have hSimBankNe : ∀ p ≠ r, sim'.simHCom.hcom.bank p = sim.simHCom.hcom.bank p := fun p hpr => by
    simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
      ComOTSimState.setBank, Function.update_of_ne hpr]
  have hSimAnd : sim'.simHCom.andSlots = sim.simHCom.andSlots := rfl
  congr 1; simp only [Prod.mk.injEq, true_and]; congr 1
  dsimp only [real, realOf, ComOTHybridState.setRecv, b2]
  rw [RealFlatState.mk.injEq]; refine ⟨?_, ?_, ?_⟩
  · congr 1
    · funext s' ot'; unfold realSenderPhase realSenderData; dsimp only
      have hSimS : sim'.simSender = sim.simSender := rfl
      simp only [hSimS, hA_eq, hCS_eq]
    · funext s' ot'; by_cases hEq : s' = sender ∧ ot' = otId
      · obtain ⟨hsEq, hotEq⟩ := hEq; subst s'; subst ot'
        have hSimRSelf : sim'.simRecv sender otId = next := by simp [sim', ComOTSimState.setRecv]
        simp only [Function.update_self, realRecvPhase, hr, ↓reduceIte, hSimRSelf, next, nextR]
        have hDataEq : rd' = realRecvData C (cap κ) κ sender otId sim' ideal (tr' sender otId)
            (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true (j + 1) := by
          unfold rd' rd realRecvData; dsimp only; congr 1
          · funext r'; split_ifs <;> [exact (hB_eq ..).symm; rfl]
          · funext r'; split_ifs <;> [exact (hY_eq ..).symm; rfl]
          · exact (hU_eq ..).symm
          · funext w; by_cases hwj : w = j
            · subst hwj; simp only [Function.update_self, Nat.lt_succ_self, ↓reduceIte]
              unfold effWire; rw [evalMajWires_input κ _ hj, hZ_self_j]
            · rw [Function.update_of_ne hwj]
              by_cases hlt : w < j
              · have hw1 : w < j + 1 := by omega
                have hwm : w < majWidth κ := by omega
                simp only [hlt, hw1, ↓reduceIte]; unfold effWire
                rw [evalMajWires_input κ _ hwm, evalMajWires_input κ _ hwm, hZ_self_ne w hwj]
              · simp [hlt, show ¬(w < j + 1) by omega]
        by_cases hlt : j + 1 < majWidth κ
        · simp only [hlt, ↓reduceIte, hDataEq]
        · have hEqM : j + 1 = majWidth κ := by omega
          simp only [hlt, ↓reduceIte]
          congr 1; rw [← hEqM]; exact hDataEq
      · have hne : s' ≠ sender ∨ ot' ≠ otId := not_and_or.mp hEq
        have hUpd : Function.update (fun s ot => realRecvPhase C (cap κ) κ s ot sim ideal
              (track s ot) (getSlotTape τ s ot)) sender
            (Function.update (fun ot => realRecvPhase C (cap κ) κ sender ot sim ideal
              (track sender ot) (getSlotTape τ sender ot)) otId nextR) s' ot' =
            realRecvPhase C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') := by
          exact update₂_of_ne _ sender s' otId ot' _ hne
        rw [hUpd]; unfold realRecvPhase realRecvData effWire; dsimp only
        have hSimRNe : sim'.simRecv s' ot' = sim.simRecv s' ot' := by
          change (s1.setRecv sender otId next).simRecv s' ot' = _
          rw [setRecv_ne s1 sender s' otId ot' next hne]; rfl
        rw [hSimRNe]
        simp only [hB_eq, hY_eq, hU_eq, hZ_other s' ot' hne]
  · rw [HComAndState.mk.injEq]
    refine ⟨?_, by funext p idD; simp only [hSimAnd]⟩
    rw [HCom2State.mk.injEq]; funext p
    by_cases hpr : p = r
    · subst hpr; rw [Function.update_self]; dsimp only [b1, real, realOf]; unfold realBank
      simp only [r, hr, ↓reduceIte, hSimBankSelf, HComState.mk.injEq, true_and, and_true]
      refine ⟨funext fun id => ?_, funext fun l => ?_⟩
      · by_cases hEq : id = zSlot (cap κ) κ otId j
        · subst hEq
          simp only [Function.update_self, hzGe, ↓reduceIte, Option.isSome_some,
            effScratchBit_zSlot C (cap κ) (otCap κ) κ sim' ideal tr' τ sender hj, hZ_self_j]
        · rw [Function.update_of_ne hEq, Function.update_of_ne hEq]
          by_cases hid : id < cap κ
          · simp [hid]
          · simp only [hid, ↓reduceIte]
            by_cases hIs : ((sim.simHCom.hcom.bank (1 - sender)).bits id).isSome = true
            · simp only [hIs, ↓reduceIte, Option.some.injEq]
              have hlt := (hInv.bankRel r).simBitsLt id hIs
              have hGe : cap κ ≤ id := by omega
              unfold effScratchBit effScratchOff; dsimp only
              split_ifs with h1 h2 h3 h4 h5 h6
              · exact (hA_eq ..).symm
              · exact (hCS_eq ..).symm
              · exact (hB_eq ..).symm
              · exact (hY_eq ..).symm
              · exact (hU_eq ..).symm
              · by_cases hso : (1 - (1 - sender)) = sender ∧ slotOTId (cap κ) κ id = otId
                · rcases hso with ⟨hpEq, hotEq⟩
                  have hneJ : slotOff (cap κ) κ id - (9 * numPairs κ + 1) ≠ j := fun hJ => by
                    have hOcc := (hInv.bankRel r).honestScratchBits hr id hGe hlt false (by
                      simp only [scratchOcc, h1, h2, h3, h5, ↓reduceIte, hotEq, r, fin2_sub_self,
                        hph, recvWireLim, hJ, lt_self_iff_false, decide_false])
                    rw [show r = 1 - sender from rfl] at hOcc
                    rw [hIs] at hOcc; cases hOcc
                  rw [hpEq, hotEq]; exact (hZ_self_ne _ hneJ).symm
                · exact (congrFun (hZ_other _ _ (not_and_or.mp hso)) _).symm
              · by_cases hso : (1 - (1 - sender)) = sender ∧ slotOTId (cap κ) κ id = otId
                · rcases hso with ⟨hpEq, hotEq⟩
                  have hOcc := (hInv.bankRel r).honestScratchBits hr id hGe hlt false (by
                    simp only [scratchOcc, h1, h2, h3, h5, ↓reduceIte, hotEq, r, fin2_sub_self,
                      hph, recvWireLim,
                        show ¬(slotOff (cap κ) κ id - (9 * numPairs κ + 1) < j) by omega,
                      decide_false])
                  rw [show r = 1 - sender from rfl] at hOcc
                  rw [hIs] at hOcc; cases hOcc
                · unfold effWire; rw [hZ_other _ _ (not_and_or.mp hso)]
            · simp only [hIs, Bool.false_eq_true, ↓reduceIte]
      · by_cases hl : l.all (· < cap κ) = true
        · simp only [hl, ↓reduceIte]
          rw [Function.update_of_ne (fun h => by rw [h, hL0NU] at hl; cases hl)]
          simp only [hl, ↓reduceIte]
        · simp only [hl, Bool.false_eq_true, ↓reduceIte]
          by_cases hEq : l = l0
          · subst hEq; update_simp
          · update_simp
    · rw [Function.update_of_ne hpr]; unfold realBank; by_cases hpC : p ∈ C
      · simp [hpC, hSimBankNe p hpr]
      · have hScr_ne : ∀ id,
            effScratchBit C (cap κ) (otCap κ) κ sim' ideal tr' τ p id =
              effScratchBit C (cap κ) (otCap κ) κ sim ideal track τ p id := fun id => by
          unfold effScratchBit effScratchOff; dsimp only
          split_ifs
          · exact hA_eq ..
          · exact hCS_eq ..
          · exact hB_eq ..
          · exact hY_eq ..
          · exact hU_eq ..
          · by_cases hso : (1 - p) = sender ∧ slotOTId (cap κ) κ id = otId
            · exfalso; exact hpr (by rw [← fin2_sub_self p, hso.1])
            · exact congrFun (hZ_other _ _ (not_and_or.mp hso)) _
          · by_cases hso : (1 - p) = sender ∧ slotOTId (cap κ) κ id = otId
            · exfalso; exact hpr (by rw [← fin2_sub_self p, hso.1])
            · unfold effWire; rw [hZ_other _ _ (not_and_or.mp hso)]
        simp only [hpC, ↓reduceIte, hSimBankNe p hpr, HComState.mk.injEq, true_and, and_true]
        funext id; by_cases hid : id < cap κ
        · simp [hid]
        · simp only [hid, ↓reduceIte, hScr_ne]
  · funext dir sid; unfold realFotEntry
    have hSimFOT : sim'.simFOT = sim.simFOT := rfl
    simp only [hSimFOT, hA_eq, hB_eq]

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
    have hAlignNU : ∀ br, (alignList (cap κ) κ otId surv delta br j).all (· < cap κ) = false := by
      intro br; rw [List.all_eq_false]
      refine ⟨aSlot (cap κ) κ otId j 0 (surv j 0) (delta j 0 ^^ br), ?_, ?_⟩
      · simp only [alignList, blockASlots, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl ⟨0, privRep_pos κ, rfl⟩
      · cases delta j 0 ^^ br <;> unfold aSlot a0Slot a1Slot otBase <;> simp <;> omega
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
        (by dsimp only [simComp]; simp only [hj0, ↓reduceIte]
            dsimp only [l0, l1] at hAb; simp only [r, hAb, ↓reduceIte]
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
          (by dsimp only [simComp]; simp only [hj0, ↓reduceIte]
              dsimp only [l0, l1] at hAbF hDel hd0 hd1
              simp [sBank, hAbF, hDel, hd0, hd1, s1, next, ProbOracleComp.runWith_pure])
          (by dsimp only [sBank, l0, l1, surv, delta] at hDel hd0 hd1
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
          (by dsimp only [simComp]; simp only [hj0, ↓reduceIte]
              dsimp only [l0, l1] at hAbF hDelF
              simp [hAbF, hDelF, ProbOracleComp.runWith_pure])
          (by dsimp only [sBank, l0, l1, surv, delta] at hDelF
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
          | (exfalso; simp at hAbF; done)
          | (exfalso; simp at hDelF; done)
          | (simp only [Bool.false_eq_true, ↓reduceIte];
             cases sBank.opened (alignList (cap κ) κ otId (survSide κ d.cSBits d.cRBits)
               (fun j' k' => d.deltaBits (pairIdx κ j' k')) false j) <;>
             cases sBank.opened (alignList (cap κ) κ otId (survSide κ d.cSBits d.cRBits)
               (fun j' k' => d.deltaBits (pairIdx κ j' k')) true j) <;>
             simp [ProbOracleComp.runWith_pure])

end Cslib.Crypto.Protocols.UC
