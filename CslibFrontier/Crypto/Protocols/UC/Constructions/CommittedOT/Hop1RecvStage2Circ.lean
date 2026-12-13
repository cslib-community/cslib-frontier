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

/-!
# Hop 1 (`comOTProtocol` ↔ `midMachine`): Receiver `stage2Circ` and `stage6OpenD` Phases

Proves exact `0`-error single-step `midKernel` intertwining for `stage2Circ` and `stage6OpenD`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Phase 9: Deterministic `stage2Circ` -/

/-- The Stage-1 mask slot `uSlot c κ ot'` is disjoint from every in-range majority-circuit output
wire slot `majWireSlot c κ otId (majWidth κ + g)`. -/
theorem uSlot_ne_majWireSlot {c κ ot' otId g : ℕ} (hg : g < majCircuitMaxGates κ) :
    uSlot c κ ot' ≠ majWireSlot c κ otId (majWidth κ + g) := by
  have hOff : 9 * numPairs κ + 1 + (majWidth κ + g) < comOTStride κ := by
    unfold comOTStride; omega
  have hSlotEq : majWireSlot c κ otId (majWidth κ + g) =
      otBase c κ otId + (9 * numPairs κ + 1 + (majWidth κ + g)) := by
    unfold majWireSlot circWireSlot
    simp only [show ¬(majWidth κ + g < majWidth κ) by omega, ↓reduceIte]; omega
  rw [hSlotEq]; unfold uSlot; intro hEq
  have := otBase_add_inj (by unfold comOTStride; omega) hOff hEq; omega

private theorem midKernel_recvStep_stage2Circ {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {g : ℕ}
    (hph : sim.simRecv sender otId = .stage2Circ d g) :
    let r := 1 - sender
    let circ := majCircuit κ
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) :=
      match circ.gates[g]? with
      | none => return (.ack, sim.setRecv sender otId (.stage6OpenD d))
      | some gate =>
        let dstSlot := majWireSlot (cap κ) κ otId gate.dst
        let s1 := sim.commitSlot r dstSlot false
        let s2 := match gate with
          | .xor dst srcs const => s1.openSlot r (circXorList (cap κ) κ otId dst srcs) const
          | .and _ a b =>
            if s1.simHCom.andSlots r dstSlot = AndSlotState.idle then
              { s1 with
                simHCom := s1.simHCom.setAnd r dstSlot
                  (.pending (majWireSlot (cap κ) κ otId a) (majWireSlot (cap κ) κ otId b)) }
            else s1
        let next := if g + 1 < circ.gates.length then SimRecvPhase.stage2Circ d (g + 1)
          else .stage6OpenD d
        return (.ack, s2.setRecv sender otId next)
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
  intro r circ simComp
  have hR0 := hInv.recvSlot sender hr otId hot
  have hg : g < circ.gates.length := by simpa [hph] using hR0.idxBounds
  let gate := circ.gates[g]'hg
  have hGet : circ.gates[g]? = some gate := by simp [gate, hg]
  have hWF := (majCircuit_wf κ).2.1 g hg
  have hDstEq : gate.dst = majWidth κ + g := by
    have hNI : circ.numInputs = majWidth κ := (majCircuit_wf κ).1
    simpa [gate, circ, hNI] using hWF.1
  have hMaxG : circ.gates.length ≤ majCircuitMaxGates κ := majCircuit_gates_le κ
  have hOff : 9 * numPairs κ + 1 + (majWidth κ + g) < comOTStride κ := by
    unfold comOTStride; omega
  let dstSlot := majWireSlot (cap κ) κ otId gate.dst
  have hSlotEq : dstSlot = otBase (cap κ) κ otId + (9 * numPairs κ + 1 + (majWidth κ + g)) := by
    dsimp only [dstSlot]; rw [hDstEq]; unfold majWireSlot circWireSlot
    simp only [show ¬(majWidth κ + g < majWidth κ) by omega, ↓reduceIte]; omega
  have hDstLt : dstSlot < cap κ + otCap κ * comOTStride κ := hSlotEq ▸ otBase_add_lt hot hOff
  have hDstGe : ¬(dstSlot < cap κ) := by rw [hSlotEq]; unfold otBase; omega
  have hDstNone : (sim.simHCom.hcom.bank r).bits dstSlot = none := by
    have hOcc := (hInv.bankRel r).honestScratchBits hr dstSlot (by omega) hDstLt false (by
      rw [hSlotEq, slotOTId_eq_of_offset hOff, slotOff_eq_of_offset hOff, fin2_sub_self]
      simp only [scratchOcc,
        show ¬(9 * numPairs κ + 1 + (majWidth κ + g) < 4 * numPairs κ) by omega,
        show ¬(9 * numPairs κ + 1 + (majWidth κ + g) < 5 * numPairs κ) by omega,
        show ¬(9 * numPairs κ + 1 + (majWidth κ + g) < 9 * numPairs κ) by omega,
        show 9 * numPairs κ + 1 + (majWidth κ + g) ≠ 9 * numPairs κ by omega, ↓reduceIte, hph,
        recvWireLim, show 9 * numPairs κ + 1 + (majWidth κ + g) - (9 * numPairs κ + 1) =
          majWidth κ + g by omega, lt_self_iff_false, decide_false])
    cases h : (sim.simHCom.hcom.bank r).bits dstSlot <;> simp [h] at hOcc ⊢
  let s1 := sim.commitSlot r dstSlot false
  let s2 := match gate with
    | .xor dst srcs const => s1.openSlot r (circXorList (cap κ) κ otId dst srcs) const
    | .and _ a b =>
      if s1.simHCom.andSlots r dstSlot = AndSlotState.idle then
        { s1 with
          simHCom := s1.simHCom.setAnd r dstSlot
            (.pending (majWireSlot (cap κ) κ otId a) (majWireSlot (cap κ) κ otId b)) }
      else s1
  let next :=
      if g + 1 < circ.gates.length then SimRecvPhase.stage2Circ d (g + 1) else .stage6OpenD d
  let sim' := s2.setRecv sender otId next
  refine recvStep_pure_pointwise (sim' := sim') (ideal' := ideal) (track' := track) (rOut := .ack)
    (by dsimp only [simComp]; rw [hGet]; exact ProbOracleComp.runWith_pure _ _ _)
    (by simp [updateTrack, hr, hot, updateTrackRecvStep, hph, MidTrack.set_self_eq])
    fun τ => ?_
  let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
  let rd := realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
    (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true (majWidth κ + g)
  have hPh : real.hyb.recvPhase sender otId = .stage2Circ rd g := by
    simp [real, realOf, realRecvPhase, hr, hph, rd]
  have hValEq : evalMajGate rd.wireVals gate =
      effWire C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) (majWidth κ + g) := by
    have h1 : evalMajGate rd.wireVals gate =
        evalMajGate (effWire C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ sender otId)) gate :=
      evalMajGate_congr fun x hx => by
        have hxLt : x < majWidth κ + g := hWF.2 x hx
        simp [rd, realRecvData, hxLt]
    rw [h1, ← hDstEq]
    exact (evalMajWires_holds κ _ g hg).symm
  have hCap' : (real.hcom.hcom.bank r).cap = cap κ + otCap κ * comOTStride κ := by
    simp [real, realOf, realBank, r, hr, (hInv.bankRel r).simCap]
  have hDstRNone : (real.hcom.hcom.bank r).bits dstSlot = none := by
    simp [real, realOf, realBank, r, hr, hDstGe, hDstNone]
  let val := effWire C (cap κ) κ sender otId sim ideal (track sender otId)
    (getSlotTape τ sender otId) (majWidth κ + g)
  let b1 : HComState := { real.hcom.hcom.bank r with
    bits := Function.update (real.hcom.hcom.bank r).bits dstSlot (some val) }
  have hInputBit : ∀ w, w < majWidth κ + g →
      b1.bits (majWireSlot (cap κ) κ otId w) =
        some (effWire C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ sender otId) w) := fun w hw => by
    have hne : majWireSlot (cap κ) κ otId w ≠ dstSlot := by
      rw [hSlotEq]; unfold majWireSlot zSlot circWireSlot; split_ifs <;> omega
    dsimp only [b1]; rw [Function.update_of_ne hne]
    exact realBank_majWireSlot hInv hr hot (by simp [hph]) (by simp [hph, recvWireLim, hw])
      (by omega) τ
  have hA_eq : ∀ s' ot' r' b',
      effA C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ s' ot') r' b' =
        effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') r' b' :=
          fun s' ot' r' b' => by
    have hBitsU : (sim'.simHCom.hcom.bank (1 - s')).bits (uSlot (cap κ) κ ot') =
        (sim.simHCom.hcom.bank (1 - s')).bits (uSlot (cap κ) κ ot') := by
      have hneU : uSlot (cap κ) κ ot' ≠ dstSlot := by
        dsimp only [dstSlot]; rw [hDstEq]; exact uSlot_ne_majWireSlot (by omega)
      cases hgt : gate with
      | xor dst srcs const =>
        by_cases hqr : 1 - s' = r
        · rw [hqr]; simp only [sim', s2, s1, hgt, ComOTSimState.setRecv, ComOTSimState.openSlot,
            ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_self]
          exact Function.update_of_ne hneU _ _
        · simp [sim', s2, s1, hgt, ComOTSimState.setRecv, ComOTSimState.openSlot,
            ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_of_ne hqr]
      | and dst a b =>
        dsimp only [sim', s2]; rw [hgt]; split_ifs <;>
          (by_cases hqr : 1 - s' = r
           · rw [hqr]; simp only [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot,
               ComOTSimState.setBank, HComAndState.setAnd, Function.update_self]
             exact Function.update_of_ne hneU _ _
           · simp [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank,
               HComAndState.setAnd, Function.update_of_ne hqr])
    have hAB : sim'.simABits = sim.simABits := by
      cases hgt : gate with
      | xor _ _ _ => dsimp only [sim', s2]; rw [hgt]; rfl
      | and _ _ _ => dsimp only [sim', s2]; rw [hgt]; split_ifs <;> rfl
    exact effA_congr_fields (sim₁ := sim') (sim₂ := sim) (by rw [hAB]) hBitsU rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl r' b'
  have hFOT : sim'.simFOT = sim.simFOT := by
    cases hgt : gate with
    | xor _ _ _ => dsimp only [sim', s2]; rw [hgt]; rfl
    | and _ _ _ => dsimp only [sim', s2]; rw [hgt]; split_ifs <;> rfl
  have hY_eq : ∀ s' ot' r',
      effY C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ s' ot') r' =
        effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') r' :=
          fun s' ot' r' => by
    unfold effY; dsimp only; split_ifs <;> [rw [hFOT]; exact hA_eq ..]
  have hZ_eq : ∀ s' ot',
      effZ C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ s' ot') =
        effZ C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') := fun s' ot' =>
    funext fun j' => by
      unfold effZ effBlockY; dsimp only; by_cases hj' : j' < majWidth κ
      · simp only [hj', ↓reduceIte]; rw [xorRange_congr fun k' _ => hY_eq s' ot' _]
      · simp only [hj', ↓reduceIte]
  have hRecvEq : (real.hyb.setRecv sender otId
      (if g + 1 < circ.gates.length then
         RecvOTPhase.stage2Circ
           { rd with wireVals := Function.update rd.wireVals gate.dst val } (g + 1)
       else RecvOTPhase.stage6OpenD
         { rd with wireVals := Function.update rd.wireVals gate.dst val })) =
      (realOf C (cap κ) (otCap κ) κ sim' ideal track τ).hyb := by
    dsimp only [real, realOf, ComOTHybridState.setRecv]; congr 1
    · cases hgt : gate with
      | xor _ _ _ => dsimp only [sim', s2]; rw [hgt]; rfl
      | and _ _ _ => dsimp only [sim', s2]; rw [hgt]; split_ifs <;> rfl
    · funext s' ot'; unfold realSenderPhase realSenderData; dsimp only
      have hS : sim'.simSender = sim.simSender := by
        cases hgt : gate with
        | xor _ _ _ => dsimp only [sim', s2]; rw [hgt]; rfl
        | and _ _ _ => dsimp only [sim', s2]; rw [hgt]; split_ifs <;> rfl
      simp only [hS, hA_eq]
    · funext s' ot'; by_cases hEq : s' = sender ∧ ot' = otId
      · obtain ⟨hsEq, hotEq⟩ := hEq; subst s'; subst ot'
        have hSimR : sim'.simRecv sender otId = next := by
          simp [sim', ComOTSimState.setRecv]
        simp only [Function.update_self, realRecvPhase, hr, ↓reduceIte, hSimR, next]
        have hDEq : { rd with wireVals := Function.update rd.wireVals gate.dst val } =
            realRecvData C (cap κ) κ sender otId sim' ideal (track sender otId)
              (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true (majWidth κ + (g +
                1)) := by
          unfold rd realRecvData; dsimp only; congr 1
          · funext r'; split_ifs <;> [exact (hY_eq ..).symm; rfl]
          · funext w; by_cases hw : w = gate.dst
            · subst hw; rw [hDstEq, Function.update_self]
              simp only [show majWidth κ + g < majWidth κ + (g + 1) by omega, ↓reduceIte]
              unfold val effWire; rw [hZ_eq]
            · rw [Function.update_of_ne hw]
              by_cases hlt : w < majWidth κ + g
              · simp only [hlt, show w < majWidth κ + (g + 1) by omega, ↓reduceIte]
                unfold effWire; rw [hZ_eq]
              · simp [hlt, show ¬(w < majWidth κ + (g + 1)) by omega]
        by_cases hlt : g + 1 < circ.gates.length
        · simp only [hlt, ↓reduceIte, hDEq]
        · have hTot : majWidth κ + (g + 1) = majWidth κ + (majCircuit κ).gates.length := by
            dsimp only [circ] at hlt hg; omega
          simp only [hlt, ↓reduceIte, ← hTot, hDEq]
      · have hne : s' ≠ sender ∨ ot' ≠ otId := not_and_or.mp hEq
        have hUpd : ∀ v, Function.update (fun s ot => realRecvPhase C (cap κ) κ s ot sim ideal
              (track s ot) (getSlotTape τ s ot)) sender
            (Function.update (fun ot => realRecvPhase C (cap κ) κ sender ot sim ideal
              (track sender ot) (getSlotTape τ sender ot)) otId v) s' ot' =
            realRecvPhase C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') :=
              fun v => by
          exact update₂_of_ne _ sender s' otId ot' _ hne
        rw [hUpd]; unfold realRecvPhase realRecvData effWire; dsimp only
        have hRNe : sim'.simRecv s' ot' = sim.simRecv s' ot' := by
          change (s2.setRecv sender otId next).simRecv s' ot' = _
          rw [setRecv_ne s2 sender s' otId ot' next hne]
          cases hgt : gate with
          | xor _ _ _ => dsimp only [s2]; rw [hgt]; rfl
          | and _ _ _ => dsimp only [s2]; rw [hgt]; split_ifs <;> rfl
        simp only [hRNe, hY_eq, hZ_eq]
  have hScr_eq : ∀ p id,
      effScratchBit C (cap κ) (otCap κ) κ sim' ideal track τ p id =
        effScratchBit C (cap κ) (otCap κ) κ sim ideal track τ p id := fun p id => by
    unfold effScratchBit effScratchOff; dsimp only; split_ifs
    · exact hA_eq ..
    · rfl
    · rfl
    · exact hY_eq ..
    · rfl
    · exact congrFun (hZ_eq ..) _
    · unfold effWire; rw [hZ_eq]
  have hFotEq : real.fot = (realOf C (cap κ) (otCap κ) κ sim' ideal track τ).fot := by
    funext dir sid; dsimp only [real, realOf]; unfold realFotEntry; simp only [hFOT, hA_eq]
  have hBitsOther : ∀ p ≠ r,
      real.hcom.hcom.bank p =
        (realOf C (cap κ) (otCap κ) κ sim' ideal track τ).hcom.hcom.bank p := by
    intro p hpr; dsimp only [real, realOf]; unfold realBank
    have hBankP : sim'.simHCom.hcom.bank p = sim.simHCom.hcom.bank p := by
      cases hgt : gate with
      | xor _ _ _ =>
        simp [sim', s2, s1, hgt, ComOTSimState.setRecv, ComOTSimState.openSlot,
          ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_of_ne hpr]
      | and _ _ _ =>
        dsimp only [sim', s2]; rw [hgt]; split_ifs <;>
          simp [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank,
            HComAndState.setAnd, Function.update_of_ne hpr]
    by_cases hpC : p ∈ C
    · simp [hpC, hBankP]
    · simp only [hpC, ↓reduceIte, hBankP, HComState.mk.injEq, true_and, and_true]
      funext id; by_cases hid : id < cap κ
      · simp [hid]
      · simp only [hid, ↓reduceIte]
        cases ((sim.simHCom.hcom.bank p).bits id).isSome <;> simp [hScr_eq]
  have hBitsSelf : b1.bits =
      ((realOf C (cap κ) (otCap κ) κ sim' ideal track τ).hcom.hcom.bank r).bits := by
    have hSimBitsR : (sim'.simHCom.hcom.bank r).bits =
        Function.update (sim.simHCom.hcom.bank r).bits dstSlot (some false) := by
      cases hgt : gate with
      | xor _ _ _ =>
        simp [sim', s2, s1, hgt, ComOTSimState.setRecv, ComOTSimState.openSlot,
          ComOTSimState.commitSlot, ComOTSimState.setBank]
      | and _ _ _ =>
        dsimp only [sim', s2]; rw [hgt]; split_ifs <;>
          simp [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank,
            HComAndState.setAnd]
    funext id; dsimp only [b1, real, realOf]; unfold realBank
    simp only [r, hr, ↓reduceIte, hSimBitsR]
    by_cases hEq : id = dstSlot
    · subst hEq
      have hCircSlot : dstSlot = circWireSlot (cap κ) κ otId g := by
        rw [hSlotEq]; unfold circWireSlot; omega
      simp only [Function.update_self, hDstGe, ↓reduceIte, Option.isSome_some, Option.some.injEq]
      rw [hCircSlot, effScratchBit_circWireSlot C (cap κ) (otCap κ) κ sim' ideal track τ sender
        (by omega)]
      unfold val effWire; rw [hZ_eq]
    · rw [Function.update_of_ne hEq, Function.update_of_ne hEq]
      by_cases hid : id < cap κ
      · simp [hid]
      · simp only [hid, ↓reduceIte]
        cases ((sim.simHCom.hcom.bank r).bits id).isSome <;> simp [hScr_eq]
  have hStep1 : HComAndState.stepInput r (.commit dstSlot val) real.hcom =
      (none, { real.hcom with
        hcom := { bank := Function.update real.hcom.hcom.bank r b1 } }) := by
    simp [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, hCap', hDstLt,
      hDstRNone, b1]
  dsimp only [real] at hPh hStep1
  dsimp only [r, dstSlot, val] at hStep1
  have hGet' : (majCircuit κ).gates[g]? = some gate := hGet
  simp only [handleRecvStep, hPh, hGet', hValEq, ProbOracleComp.runWith_bind,
    realSubOracle_qHCom hr,
    hStep1, PMF.pure_bind]
  cases hgt : gate with
  | xor dst srcs const =>
    have hDstX : dst = majWidth κ + g := by rw [← hDstEq, hgt]; rfl
    have hDstSlotEq : majWireSlot (cap κ) κ otId dst = dstSlot := by
      dsimp only [dstSlot]; rw [hgt]; rfl
    let lx := circXorList (cap κ) κ otId dst srcs
    have hLxNU : lx.all (· < cap κ) = false := by
      simp [lx, circXorList, hDstSlotEq, hDstGe]
    have hSrcsLt : ∀ x ∈ srcs, x < majWidth κ + g := fun x hx =>
      hWF.2 x (by change x ∈ gate.inputs; rw [hgt]; exact hx)
    have hAllC : b1.allCommitted lx = true := by
      unfold HComState.allCommitted lx circXorList
      simp only [List.all_cons, List.all_map, Bool.and_eq_true, List.all_eq_true]
      refine ⟨by rw [hDstSlotEq]; simp [b1], fun x hx => ?_⟩
      simp [hInputBit x (hSrcsLt x hx)]
    have hXorX : xorBits b1.bits lx = const := by
      have hDstB : b1.bits (majWireSlot (cap κ) κ otId dst) =
          some (effWire C (cap κ) κ sender otId sim ideal (track sender otId)
            (getSlotTape τ sender otId) dst) := by
        rw [hDstSlotEq, hDstX]; simp [b1, val]
      rw [xorBits_circXorList hDstB (fun x hx => hInputBit x (hSrcsLt x hx))]
      have hHold := evalMajWires_holds κ (effZ C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId)) g hg
      change gateHolds (effWire C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId)) gate at hHold
      rw [hgt] at hHold
      dsimp only [gateHolds, MajGate.dst, evalMajGate] at hHold
      rw [hHold]
      generalize srcs.foldl _ false = sVal
      cases sVal <;> cases const <;> rfl
    simp only [ProbOracleComp.runWith_bind, realSubOracle_qHCom hr, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepSender, Function.update_self, PMF.pure_bind,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    congr 1; simp only [Prod.mk.injEq, true_and]; congr 1
    dsimp only [lx] at hAllC hXorX
    rw [RealFlatState.mk.injEq]; refine ⟨by rw [← hgt]; exact hRecvEq, ?_, hFotEq⟩
    simp only [hAllC, ↓reduceIte, hXorX, Function.update_idem]
    rw [HComAndState.mk.injEq]
    refine ⟨?_, by funext p idD; dsimp only [real, realOf, sim', s2, s1]; rw [hgt]; rfl⟩
    rw [HCom2State.mk.injEq]; funext p
    by_cases hpr : p = r
    · subst hpr; rw [Function.update_self]
      have hCapEq : b1.cap =
          ((realOf C (cap κ) (otCap κ) κ sim' ideal track τ).hcom.hcom.bank r).cap := by
        simp [b1, real, realOf, realBank, r, hr, sim', s2, s1, hgt, ComOTSimState.setRecv,
          ComOTSimState.openSlot, ComOTSimState.commitSlot, ComOTSimState.setBank]
      have hComDelEq : b1.comDelivered =
          ((realOf C (cap κ) (otCap κ) κ sim' ideal track τ).hcom.hcom.bank r).comDelivered := by
        simp [b1, real, realOf, realBank, r, hr, sim', s2, s1, hgt, ComOTSimState.setRecv,
          ComOTSimState.openSlot, ComOTSimState.commitSlot, ComOTSimState.setBank]
      have hOpDelEq : b1.openDelivered =
          ((realOf C (cap κ) (otCap κ) κ sim' ideal track τ).hcom.hcom.bank r).openDelivered := by
        simp [b1, real, realOf, realBank, r, hr, sim', s2, s1, hgt, ComOTSimState.setRecv,
          ComOTSimState.openSlot, ComOTSimState.commitSlot, ComOTSimState.setBank]
      have hAbEq : b1.aborted =
          ((realOf C (cap κ) (otCap κ) κ sim' ideal track τ).hcom.hcom.bank r).aborted := by
        simp [b1, real, realOf, realBank, r, hr, sim', s2, s1, hgt, ComOTSimState.setRecv,
          ComOTSimState.openSlot, ComOTSimState.commitSlot, ComOTSimState.setBank]
      have hOpEq : Function.update b1.opened lx (some const) =
          ((realOf C (cap κ) (otCap κ) κ sim' ideal track τ).hcom.hcom.bank r).opened := by
        funext l; dsimp only [b1, real, realOf]; unfold realBank
        simp only [r, hr, ↓reduceIte, sim', s2, s1, hgt, ComOTSimState.setRecv,
          ComOTSimState.openSlot, ComOTSimState.commitSlot, ComOTSimState.setBank,
          Function.update_self]
        by_cases hl : l.all (· < cap κ) = true
        · simp only [hl, ↓reduceIte]
          rw [Function.update_of_ne (fun h => by rw [h, hLxNU] at hl; cases hl)]
          simp only [hl, ↓reduceIte]
        · simp only [hl, Bool.false_eq_true, ↓reduceIte]
          by_cases hEq : l = lx
          · simp [hEq, lx]
          · rw [Function.update_of_ne hEq]; dsimp only [lx] at hEq; rw [Function.update_of_ne hEq]
            simp only [hl, Bool.false_eq_true, ↓reduceIte]
      cases hB : (realOf C (cap κ) (otCap κ) κ sim' ideal track τ).hcom.hcom.bank r
      rw [hB] at hCapEq hBitsSelf hComDelEq hOpEq hOpDelEq hAbEq
      simp only [HComState.mk.injEq]; exact ⟨hCapEq, hBitsSelf, hComDelEq, hOpEq, hOpDelEq, hAbEq⟩
    · rw [Function.update_of_ne hpr]; exact hBitsOther p hpr
  | and dst a b =>
    have hDstA : dst = majWidth κ + g := by rw [← hDstEq, hgt]; rfl
    have hDstSlotEq : majWireSlot (cap κ) κ otId dst = dstSlot := by
      dsimp only [dstSlot]; rw [hgt]; rfl
    have haLt : a < majWidth κ + g :=
        hWF.2 a (by change a ∈ gate.inputs; rw [hgt]; simp [MajGate.inputs])
    have hbLt : b < majWidth κ + g :=
        hWF.2 b (by change b ∈ gate.inputs; rw [hgt]; simp [MajGate.inputs])
    let hcom1 : HComAndState := ⟨⟨Function.update real.hcom.hcom.bank r b1⟩, real.hcom.andSlots⟩
    have hAndHolds : hcom1.andHolds r
        (majWireSlot (cap κ) κ otId a) (majWireSlot (cap κ) κ otId b) dstSlot = true := by
      unfold HComAndState.andHolds bitsAndHolds
      simp only [hcom1, Function.update_self, hInputBit a haLt, hInputBit b hbLt]
      have hDstB : b1.bits dstSlot = some val := by simp [b1]
      rw [hDstB]
      have hHold := evalMajWires_holds κ (effZ C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId)) g hg
      change gateHolds (effWire C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId)) gate at hHold
      rw [hgt] at hHold; dsimp only [gateHolds, MajGate.dst, evalMajGate] at hHold
      rw [hDstA] at hHold; simp [val, hHold]
    have hSlotAndEq : real.hcom.andSlots r dstSlot = s1.simHCom.andSlots r dstSlot := by
      simp [real, realOf, hDstGe, s1, ComOTSimState.commitSlot, ComOTSimState.setBank]
    simp only [ProbOracleComp.runWith_bind, realSubOracle_qHCom hr, HComAndState.stepInput,
      PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
    congr 1; simp only [Prod.mk.injEq, true_and]; congr 1
    have hDstAnd : majWireSlot (cap κ) κ otId (MajGate.and dst a b).dst = dstSlot := hDstSlotEq
    dsimp only [real, r, hcom1] at hSlotAndEq hAndHolds
    rw [RealFlatState.mk.injEq]; refine ⟨by rw [← hgt]; exact hRecvEq, ?_, hFotEq⟩
    simp only [hDstAnd, hAndHolds, Bool.and_true, hSlotAndEq]
    have hBankEq : ({ bank := Function.update real.hcom.hcom.bank r b1 } : HCom2State) =
        (realOf C (cap κ) (otCap κ) κ sim' ideal track τ).hcom.hcom := by
      rw [HCom2State.mk.injEq]; funext p
      by_cases hpr : p = r
      · subst hpr; rw [Function.update_self]
        have hOtherFields : (sim'.simHCom.hcom.bank r).cap = (sim.simHCom.hcom.bank r).cap ∧
            (sim'.simHCom.hcom.bank r).comDelivered = (sim.simHCom.hcom.bank r).comDelivered ∧
            (sim'.simHCom.hcom.bank r).opened = (sim.simHCom.hcom.bank r).opened ∧
            (sim'.simHCom.hcom.bank r).openDelivered = (sim.simHCom.hcom.bank r).openDelivered ∧
            (sim'.simHCom.hcom.bank r).aborted = (sim.simHCom.hcom.bank r).aborted := by
          dsimp only [sim', s2]; rw [hgt]; split_ifs <;>
            simp [s1, ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank,
              HComAndState.setAnd]
        cases hB : (realOf C (cap κ) (otCap κ) κ sim' ideal track τ).hcom.hcom.bank r with
        | mk bCap bBits bCD bOp bOD bAb =>
        rw [hB] at hBitsSelf
        have hB' : b1.cap = bCap ∧ b1.comDelivered = bCD ∧ b1.opened = bOp ∧
            b1.openDelivered = bOD ∧ b1.aborted = bAb := by
          have := congrArg (fun x => (x.cap, x.comDelivered, x.opened, x.openDelivered,
              x.aborted)) hB
          dsimp only [realOf, realBank] at this
          simp only [r, hr, ↓reduceIte, hOtherFields.1, hOtherFields.2.1, hOtherFields.2.2.1,
            hOtherFields.2.2.2.1, hOtherFields.2.2.2.2] at this
          exact ⟨by simpa [b1, real, realOf, realBank, r, hr] using (Prod.mk.inj this).1,
            by simpa [b1, real, realOf, realBank, r, hr] using (Prod.mk.inj (Prod.mk.inj this).2).1,
            by simpa [b1, real, realOf, realBank, r, hr] using
              (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj this).2).2).1,
            by simpa [b1, real, realOf, realBank, r, hr] using
              (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj this).2).2).2).1,
            by simpa [b1, real, realOf, realBank, r, hr] using
              (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj this).2).2).2).2⟩
        dsimp only [b1]
        simp only [HComState.mk.injEq]
        exact ⟨hB'.1, hBitsSelf, hB'.2.1, hB'.2.2.1, hB'.2.2.2.1, hB'.2.2.2.2⟩
      · rw [Function.update_of_ne hpr]; exact hBitsOther p hpr
    by_cases hIdle : s1.simHCom.andSlots r dstSlot = .idle
    · have hIdle' : decide (s1.simHCom.andSlots (1 - sender) dstSlot = .idle) = true :=
        decide_eq_true hIdle
      simp only [hIdle', ↓reduceIte]
      rw [HComAndState.mk.injEq]
      refine ⟨hBankEq, funext fun p => funext fun idD => ?_⟩
      dsimp only [real, realOf, HComAndState.setAnd, sim', s2]; rw [hgt]
      simp only [hIdle, ↓reduceIte]
      by_cases hEq : p = r ∧ idD = dstSlot
      · obtain ⟨hpEq, hidEq⟩ := hEq; subst p; subst idD
        simp [r, hDstGe, ComOTSimState.setRecv]
      · rcases not_and_or.mp hEq with h1 | h2
        · have h1' : p ≠ 1 - sender := h1
          simp [r, Function.update_of_ne h1', ComOTSimState.setRecv, s1,
            ComOTSimState.commitSlot, ComOTSimState.setBank]
        · by_cases hpr : p = r
          · subst hpr; simp [r, Function.update_of_ne h2, ComOTSimState.setRecv,
              s1, ComOTSimState.commitSlot, ComOTSimState.setBank]
          · have hpr' : p ≠ 1 - sender := hpr
            simp [r, Function.update_of_ne hpr', ComOTSimState.setRecv, s1,
              ComOTSimState.commitSlot, ComOTSimState.setBank]
    · have hIdle' : decide (s1.simHCom.andSlots (1 - sender) dstSlot = .idle) = false :=
        decide_eq_false hIdle
      simp only [hIdle', Bool.false_eq_true, ↓reduceIte]
      rw [HComAndState.mk.injEq]
      refine ⟨hBankEq, funext fun p => funext fun idD => ?_⟩
      dsimp only [real, realOf, sim', s2]; rw [hgt]; simp only [hIdle, ↓reduceIte]; rfl

/-! ### Phase 10: `stage6OpenD` (`L_u.uniform_bind_xor_set`) -/

private theorem midKernel_recvStep_stage6OpenD {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData}
    (hph : sim.simRecv sender otId = .stage6OpenD d) :
    let r := 1 - sender
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) := do
      let dBit ← ProbOracleComp.sample unifBool
      let s1 := sim.openSlot r (dOpenList (cap κ) κ otId d.slotC) dBit
      let d' : SimRecvData := { d with dBit := dBit }
      return (.ack, s1.setRecv sender otId (.stage6Finish d'))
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
  intro r simComp
  have hR0 := hInv.recvSlot sender hr otId hot
  have hRSub := hR0.dataSub d (by simp [hph, SimRecvPhase.data?])
  have hRVal := hR0.idealSubValid _ hRSub
  have hD0 : (track sender otId).rOpenedD = false := by simpa [hph] using hR0.rOpenedDEq
  let L := lensU (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩
  let cBit := idealChoiceBit sender otId ideal
  let ld := dOpenList (cap κ) κ otId d.slotC
  have hUGe : ¬(uSlot (cap κ) κ otId < cap κ) := by unfold uSlot otBase; omega
  have hLdNU : ld.all (· < cap κ) = false := dOpenList_not_user (cap κ) κ otId d.slotC
  have hUOcc : ((sim.simHCom.hcom.bank r).bits (uSlot (cap κ) κ otId)).isSome = true :=
    uSlot_bits_isSome hInv hr hot (by simp [hph]) (by simp [hph, recvULim])
  let simOf : Bool → ComOTSimState := fun dBit =>
    (sim.openSlot r ld dBit).setRecv sender otId (.stage6Finish { d with dBit := dBit })
  let trOf : Bool → MidTrack := fun dBit =>
    track.set sender otId { track sender otId with rOpenedD := true, rDBit := dBit }
  have hTrEq : ∀ dBit,
      updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.recvStep sender otId)))
        sim (simOf dBit) track = trOf dBit := fun dBit => by
    simp [updateTrack, hr, hot, updateTrackRecvStep, hph, simOf, trOf, r, ComOTSimState.setRecv,
      ComOTSimState.openSlot, ComOTSimState.setBank, ld]
  rw [recvStep_unifBool_rhs simOf trOf hTrEq]
  have hStep : ∀ τ : FullTape (otCap κ) κ,
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleRecvStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map (fun ((rOut, hyb'), (hcom', fot')) =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
      let dBit := L.get τ ^^ cBit
      let newPh := RecvOTPhase.stage6Finish (realRecvData C (cap κ) κ sender otId sim ideal
        (track sender otId) (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true
        (majWidth κ + (majCircuit κ).gates.length))
      let newBank := { real.hcom.hcom.bank r with
        opened := fun l => if l.all (· < cap κ) then (ideal.hcomAnd.hcom.bank r).opened l
          else ((simOf dBit).simHCom.hcom.bank r).opened l }
      PMF.pure ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C
          { real with
            hyb := real.hyb.setRecv sender otId newPh
            hcom := { real.hcom with
              hcom := { bank := Function.update real.hcom.hcom.bank r newBank } } }) := by
    intro τ real
    have hPh : real.hyb.recvPhase sender otId =
        .stage6OpenD (realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true
          (majWidth κ + (majCircuit κ).gates.length)) := by
      simp [real, realOf, realRecvPhase, hr, hph]
    have hAllC : (real.hcom.hcom.bank r).allCommitted ld = true := by
      simp [HComState.allCommitted, ld, dOpenList, real, realOf, realBank, r, hr, hUGe, hUOcc,
        hRVal.1, hRVal.2.2]
    have hXor : xorBits (real.hcom.hcom.bank r).bits ld = (L.get τ ^^ cBit) := by
      simp [xorBits, ld, dOpenList, real, realOf, realBank, r, hr, hUGe, hUOcc, hRVal.1,
        effScratchBit_uSlot C (cap κ) (otCap κ) κ sim ideal track τ sender otId,
        effU, hD0, L, lensU, getSlotTape, hot, cBit, idealChoiceBit, hRSub]
    dsimp only [r, ld] at hAllC hXor
    simp only [handleRecvStep, hPh, realRecvData, ProbOracleComp.runWith_bind,
      realSubOracle_qHCom hr, HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender,
      r, hAllC, ↓reduceIte, hXor, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
    congr 1; simp only [Prod.mk.injEq, true_and]; congr 1
    rw [RealFlatState.mk.injEq]; refine ⟨rfl, ?_, rfl⟩
    rw [HComAndState.mk.injEq]; refine ⟨?_, rfl⟩
    rw [HCom2State.mk.injEq]; funext p
    by_cases hpr : p = 1 - sender
    · subst hpr; simp only [Function.update_self, HComState.mk.injEq, true_and, and_true]
      funext l
      by_cases hl : l.all (· < cap κ) = true
      · simp only [hl, ↓reduceIte]
        rw [Function.update_of_ne (fun h =>
          by rw [h] at hl; dsimp only [ld] at hLdNU; rw [hLdNU] at hl; cases hl)]
        simp only [real, realOf, realBank, hr, hl, ↓reduceIte]
      · simp only [r, hl, Bool.false_eq_true, ↓reduceIte, simOf, ComOTSimState.setRecv,
          ComOTSimState.openSlot, ComOTSimState.setBank, Function.update_self]
        by_cases hEq : l = dOpenList (cap κ) κ otId d.slotC
        · simp [hEq, ld]
        · rw [Function.update_of_ne hEq]
          dsimp only [ld]
          rw [Function.update_of_ne hEq]
          simp only [real, realOf, realBank, hr, hl, Bool.false_eq_true, ↓reduceIte]
    · simp [Function.update_of_ne hpr]
  have hMain : ∀ (dBit : Bool) (τ : FullTape (otCap κ) κ),
      let τ₂ := L.set τ (dBit ^^ cBit)
      let real₂ := realOf C (cap κ) (otCap κ) κ sim ideal track τ₂
      let newPh := RecvOTPhase.stage6Finish (realRecvData C (cap κ) κ sender otId sim ideal
        (track sender otId) (getSlotTape τ₂ sender otId) d (numRots κ) (numRots κ) true
        (majWidth κ + (majCircuit κ).gates.length))
      let newBank := { real₂.hcom.hcom.bank r with
        opened := fun l => if l.all (· < cap κ) then (ideal.hcomAnd.hcom.bank r).opened l
          else ((simOf dBit).simHCom.hcom.bank r).opened l }
      realOf C (cap κ) (otCap κ) κ (simOf dBit) ideal (trOf dBit) τ =
        { real₂ with
          hyb := real₂.hyb.setRecv sender otId newPh
          hcom := { real₂.hcom with
            hcom := { bank := Function.update real₂.hcom.hcom.bank r newBank } } } := by
    intro dBit τ τ₂ real₂ newPh newBank
    have hEffU : ∀ s' ot',
        effU s' ot' ideal (trOf dBit s' ot') (getSlotTape τ s' ot') =
          effU s' ot' ideal (track s' ot') (getSlotTape τ₂ s' ot') := fun s' ot' => by
      by_cases hso : s' = sender ∧ ot' = otId
      · obtain ⟨hsEq, hotEq⟩ := hso; subst s'; subst ot'
        simp [effU, trOf, MidTrack.set_self, hD0, τ₂, L, lensU, getSlotTape, hot,
          updateSlotTape_self,
          cBit]
      · have hl : getSlotTape τ₂ s' ot' = getSlotTape τ s' ot' := by
          dsimp only [τ₂, L, lensU]; exact getSlotTape_update_of_ne τ (by tauto) _
        dsimp only [trOf]; rw [hl, MidTrack.set_ne track sender s' otId ot' _ (not_and_or.mp hso)]
    have hOther : ∀ s' ot',
        (getSlotTape τ s' ot').a = (getSlotTape τ₂ s' ot').a ∧
        (getSlotTape τ s' ot').cS = (getSlotTape τ₂ s' ot').cS := fun s' ot' => by
      by_cases hso : s' = sender ∧ ot' = otId
      · obtain ⟨hsEq, hotEq⟩ := hso; subst s'; subst ot'
        simp [τ₂, L, lensU, getSlotTape, hot, updateSlotTape_self]
      · have hl : getSlotTape τ₂ s' ot' = getSlotTape τ s' ot' := by
          dsimp only [τ₂, L, lensU]; exact getSlotTape_update_of_ne τ (by tauto) _
        rw [hl]; exact ⟨rfl, rfl⟩
    have hBTape : ∀ s' ot', (getSlotTape τ s' ot').b = (getSlotTape τ₂ s' ot').b := fun s' ot' => by
      by_cases hso : s' = sender ∧ ot' = otId
      · obtain ⟨hsEq, hotEq⟩ := hso; subst s'; subst ot'
        simp [τ₂, L, lensU, getSlotTape, hot, updateSlotTape_self]
      · have hl : getSlotTape τ₂ s' ot' = getSlotTape τ s' ot' := by
          dsimp only [τ₂, L, lensU]; exact getSlotTape_update_of_ne τ (by tauto) _
        rw [hl]
    have hTrSend : ∀ s' ot',
        (trOf dBit s' ot').sCS = (track s' ot').sCS ∧ (trOf dBit s' ot').sCR = (track s' ot').sCR ∧
        (trOf dBit s' ot').sDelta = (track s' ot').sDelta ∧
        (trOf dBit s' ot').sAlign0 = (track s' ot').sAlign0 ∧
        (trOf dBit s' ot').sAlign1 = (track s' ot').sAlign1 ∧
        (trOf dBit s' ot').sDBit = (track s' ot').sDBit ∧
        (trOf dBit s' ot').sE0 = (track s' ot').sE0 ∧ (trOf dBit s' ot').sE1 = (track s' ot').sE1 ∧
        (trOf dBit s' ot').sOpenedCoin = (track s' ot').sOpenedCoin ∧
        (trOf dBit s' ot').sOpenedAlign = (track s' ot').sOpenedAlign ∧
        (trOf dBit s' ot').sOpenedE = (track s' ot').sOpenedE ∧
        (trOf dBit s' ot').pivot = (track s' ot').pivot := fun s' ot' => by
      by_cases hso : s' = sender ∧ ot' = otId
      · obtain ⟨hsEq, hotEq⟩ := hso; subst s'; subst ot'; simp [trOf, MidTrack.set_self]
      · dsimp only [trOf]; rw [MidTrack.set_ne track sender s' otId ot' _ (not_and_or.mp hso)]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hEffB : ∀ s' ot' r',
        effB C κ s' ot' ideal (trOf dBit s' ot') (getSlotTape τ s' ot') r' =
          effB C κ s' ot' ideal (track s' ot') (getSlotTape τ₂ s' ot') r' := fun s' ot' r' => by
      unfold effB; dsimp only; rw [hEffU s' ot', hBTape s' ot']
      by_cases hso : s' = sender ∧ ot' = otId
      · obtain ⟨hsEq, hotEq⟩ := hso; subst s'; subst ot'; simp [trOf, MidTrack.set_self]
      · simp only [trOf, MidTrack.set_ne track sender s' otId ot' _ (not_and_or.mp hso)]
    have hSimBits : ∀ q, ((simOf dBit).simHCom.hcom.bank q).bits =
        (sim.simHCom.hcom.bank q).bits := fun q => by
      by_cases hqr : q = r <;> simp [simOf, ComOTSimState.setRecv, ComOTSimState.openSlot,
        ComOTSimState.setBank, hqr]
    have hEffY : ∀ s' ot' r',
        effY C (cap κ) κ s' ot' (simOf dBit) ideal (trOf dBit s' ot') (getSlotTape τ s' ot') r' =
          effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ₂ s' ot') r' :=
      fun s' ot' r' => effY_congr_recv_open (sim' := simOf dBit) (sim := sim) rfl
        (hSimBits (1 - s')) (hTrSend s' ot') (hOther s' ot').1 (fun _ _ _ => rfl) r'
        (hEffB s' ot' r')
    have hEffZ : ∀ s' ot',
        effZ C (cap κ) κ s' ot' (simOf dBit) ideal (trOf dBit s' ot') (getSlotTape τ s' ot') =
          effZ C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ₂ s' ot') := fun s' ot' =>
      effZ_congr_recv_open (hEffU s' ot')
        (by by_cases hso : s' = sender ∧ ot' = otId
            · obtain ⟨hsEq, hotEq⟩ := hso; subst s'; subst ot'; simp [trOf, MidTrack.set_self]
            · dsimp only [trOf]; rw [MidTrack.set_ne track sender s' otId ot' _ (not_and_or.mp hso)]
              exact ⟨rfl, rfl, rfl⟩)
        (hEffY s' ot')
    have hPhEq : realRecvPhase C (cap κ) κ sender otId (simOf dBit) ideal
        (trOf dBit sender otId) (getSlotTape τ sender otId) = newPh := by
      have hSimR : (simOf dBit).simRecv sender otId = .stage6Finish { d with dBit := dBit } := by
        simp [simOf, ComOTSimState.setRecv]
      unfold newPh realRecvPhase realRecvData effWire
      simp only [hr, ↓reduceIte, hSimR]
      congr 1; congr 1
      · funext r'; split_ifs <;> [exact hEffB ..; rfl]
      · funext r'; split_ifs <;> [exact hEffY ..; rfl]
      · exact hEffU sender otId
      · funext w; split_ifs
        · rw [hEffZ sender otId]
        · rfl
    rw [← hPhEq]
    exact realOf_recv_open_phase (sim := sim) (sim' := simOf dBit) (ideal := ideal)
      (ideal' := ideal) (track := track) (track' := trOf dBit) hr rfl rfl rfl rfl
      (fun s' ot' hne => setRecv_ne _ sender s' otId ot' _ hne)
      (fun q hqr => by
        simp [r, simOf, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank,
          Function.update_of_ne hqr])
      (by simp [r, simOf, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank])
      rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩)
      (fun s' ot' hne => MidTrack.set_ne track sender s' otId ot' _ hne)
      (hTrSend sender otId) τ τ₂ hEffB hEffU hEffZ hOther
  calc (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind _
      = (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
          let dBit := L.get τ ^^ cBit
          let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
          let newPh := RecvOTPhase.stage6Finish (realRecvData C (cap κ) κ sender otId sim ideal
            (track sender otId) (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true
            (majWidth κ + (majCircuit κ).gates.length))
          let newBank := { real.hcom.hcom.bank r with
            opened := fun l => if l.all (· < cap κ) then (ideal.hcomAnd.hcom.bank r).opened l
              else ((simOf dBit).simHCom.hcom.bank r).opened l }
          ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C
              { real with
                hyb := real.hyb.setRecv sender otId newPh
                hcom := { real.hcom with
                  hcom := { bank := Function.update real.hcom.hcom.bank r newBank } } }) := by
        rw [← PMF.bind_pure_comp]
        exact congrArg (PMF.bind _ ·) (funext fun τ => hStep τ)
    _ = unifBool.eval.bind fun dBit =>
          (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
            let τ₂ := L.set τ (dBit ^^ cBit)
            let real₂ := realOf C (cap κ) (otCap κ) κ sim ideal track τ₂
            let newPh := RecvOTPhase.stage6Finish (realRecvData C (cap κ) κ sender otId sim ideal
              (track sender otId) (getSlotTape τ₂ sender otId) d (numRots κ) (numRots κ) true
              (majWidth κ + (majCircuit κ).gates.length))
            let newBank := { real₂.hcom.hcom.bank r with
              opened := fun l => if l.all (· < cap κ) then (ideal.hcomAnd.hcom.bank r).opened l
                else ((simOf dBit).simHCom.hcom.bank r).opened l }
            ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
              packReal cap otCap κ C
                { real₂ with
                  hyb := real₂.hyb.setRecv sender otId newPh
                  hcom := { real₂.hcom with
                    hcom := { bank := Function.update real₂.hcom.hcom.bank r newBank } } }) :=
        L.uniform_bind_xor_set (fun _ => cBit) (fun _ _ => rfl) fun dBit τ =>
          let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
          let newPh := RecvOTPhase.stage6Finish (realRecvData C (cap κ) κ sender otId sim ideal
            (track sender otId) (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true
            (majWidth κ + (majCircuit κ).gates.length))
          let newBank := { real.hcom.hcom.bank r with
            opened := fun l => if l.all (· < cap κ) then (ideal.hcomAnd.hcom.bank r).opened l
              else ((simOf dBit).simHCom.hcom.bank r).opened l }
          ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C
              { real with
                hyb := real.hyb.setRecv sender otId newPh
                hcom := { real.hcom with
                  hcom := { bank := Function.update real.hcom.hcom.bank r newBank } } })
    _ = unifBool.eval.bind fun dBit =>
          (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
            ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
              packReal cap otCap κ C
                (realOf C (cap κ) (otCap κ) κ (simOf dBit) ideal (trOf dBit) τ)) :=
        congrArg (unifBool.eval.bind ·) (funext fun dBit =>
          congrArg (PMF.map · _) (funext fun τ =>
            congrArg (fun s => ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
              packReal cap otCap κ C s)) (hMain dBit τ).symm))

end Cslib.Crypto.Protocols.UC
