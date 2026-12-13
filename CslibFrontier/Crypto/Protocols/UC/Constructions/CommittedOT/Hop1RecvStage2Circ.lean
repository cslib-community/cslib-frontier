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
# Hop 1 (`comOTProtocol` ↔ `comOTMidMachine`): Receiver `stage2Circ` and `stage6OpenD` Phases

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
    unfold comOTStride
    omega
  have hSlotEq : majWireSlot c κ otId (majWidth κ + g) =
      otBase c κ otId + (9 * numPairs κ + 1 + (majWidth κ + g)) := by
    unfold majWireSlot circWireSlot
    simp only [show ¬(majWidth κ + g < majWidth κ) by omega, ↓reduceIte]
    omega
  rw [hSlotEq]
  unfold uSlot
  intro hEq
  have := otBase_add_inj (by unfold comOTStride; omega) hOff hEq
  omega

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
  have hg : g < circ.gates.length := by
    simpa [hph] using (hInv.recvSlot sender hr otId hot).idxBounds
  let gate := circ.gates[g]'hg
  have hGet : circ.gates[g]? = some gate := by simp [gate, hg]
  have hWF := (majCircuit_wf κ).2.1 g hg
  have hWF2 : ∀ x ∈ gate.inputs, x < majWidth κ + g := hWF.2
  have hDstEq : gate.dst = majWidth κ + g := by simpa [gate, circ, (majCircuit_wf κ).1] using hWF.1
  have hMaxG : circ.gates.length ≤ majCircuitMaxGates κ := majCircuit_gates_le κ
  let dstSlot := majWireSlot (cap κ) κ otId gate.dst
  have hCircSlot : majWireSlot (cap κ) κ otId gate.dst = circWireSlot (cap κ) κ otId g := by
    simp [hDstEq, majWireSlot, show ¬(majWidth κ + g < majWidth κ) by omega]
  have hMW := majWireSlot_bits_none hInv hr hot (w := majWidth κ + g) (by simp [hph])
    (by simp [hph, recvWireLim]) (by omega)
  rw [← hDstEq] at hMW
  obtain ⟨hDstLt, hDstGe, hDstNone⟩ := hMW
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
    (by
      dsimp only [simComp]
      rw [hGet]
      exact ProbOracleComp.runWith_pure _ _ _)
    (by simp [updateTrack, hr, hot, updateTrackRecvStep, hph, MidTrack.set_self_eq])
    fun τ => ?_
  let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
  let rd := realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
    (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true (majWidth κ + g)
  have hPh : real.hyb.recvPhase sender otId = .stage2Circ rd g := by
    simp [real, realOf, realRecvPhase, hr, hph, rd]
  let val := effWire C (cap κ) κ sender otId sim ideal (track sender otId)
    (getSlotTape τ sender otId) (majWidth κ + g)
  have hHold : gateHolds (effWire C (cap κ) κ sender otId sim ideal (track sender otId)
      (getSlotTape τ sender otId)) gate := evalMajWires_holds κ _ g hg
  have hValEq : evalMajGate rd.wireVals gate = val := by
    rw [evalMajGate_congr (w₂ := effWire C (cap κ) κ sender otId sim ideal (track sender otId)
      (getSlotTape τ sender otId)) fun x hx => by simp [rd, realRecvData, hWF2 x hx]]
    simpa only [val, ← hDstEq] using hHold.symm
  let b1 : HComState := { real.hcom.hcom.bank r with
    bits := Function.update (real.hcom.hcom.bank r).bits dstSlot (some val) }
  have hInputBit : ∀ w < majWidth κ + g,
      b1.bits (majWireSlot (cap κ) κ otId w) =
        some (effWire C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ sender otId) w) := fun w hw => by
    have hne : majWireSlot (cap κ) κ otId w ≠ dstSlot := by
      dsimp only [dstSlot]
      rw [hCircSlot]
      unfold majWireSlot zSlot circWireSlot
      split_ifs <;> omega
    simpa only [b1, real, realOf, r, Function.update_of_ne hne] using
      realBank_majWireSlot hInv hr hot (by simp [hph]) (by simp [hph, recvWireLim, hw])
        (by omega) τ
  have hSimFrame : sim'.WireCommitFrame sim sender otId dstSlot := by
    dsimp only [ComOTSimState.WireCommitFrame]
    cases hgt : gate <;> dsimp only [sim', s2] <;> rw [hgt] <;> split_ifs <;>
      exact ⟨rfl, rfl, rfl, rfl, fun s' ot' hne => setRecv_ne _ sender s' otId ot' next hne,
        fun p hpr => by simp [s1, r, ComOTSimState.setRecv, ComOTSimState.openSlot,
          ComOTSimState.commitSlot, ComOTSimState.setBank, HComAndState.setAnd,
          Function.update_of_ne hpr],
        by simp [s1, r, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
          ComOTSimState.setBank, HComAndState.setAnd]⟩
  have hSlotNeU (ot' : ℕ) : uSlot (cap κ) κ ot' ≠ dstSlot := by
    simpa only [dstSlot, hDstEq] using uSlot_ne_majWireSlot (c := cap κ) (ot' := ot')
      (otId := otId) (g := g) (by omega)
  obtain ⟨_, _, _, _, hY_eq, _⟩ := eff_eq_of_recv_wire_commit (track := track) (tr' := track)
    τ hSimFrame hSlotNeU (fun _ _ _ => rfl) (SlotTrack.RecvWireSame.refl _)
  have hZ_self := effZ_congr_recv_open (tr' := track sender otId) (tr := track sender otId)
    rfl ⟨rfl, rfl, rfl⟩ (hY_eq sender otId)
  have hWire_self (w : ℕ) := congrFun (congrArg (evalMajWires (majCircuit κ)) hZ_self) w
  let nextR := if g + 1 < circ.gates.length then
      RecvOTPhase.stage2Circ { rd with wireVals := Function.update rd.wireVals gate.dst val }
        (g + 1)
    else RecvOTPhase.stage6OpenD { rd with wireVals := Function.update rd.wireVals gate.dst val }
  have hFinish (op' : List ℕ → Option Bool) (andSlots' : Fin 2 → ℕ → AndSlotState)
      (hOpEq : op' = ((realOf C (cap κ) (otCap κ) κ sim' ideal track τ).hcom.hcom.bank r).opened)
      (hAndEq : andSlots' = (realOf C (cap κ) (otCap κ) κ sim' ideal track τ).hcom.andSlots) :=
    congrArg (PMF.pure ∘ fun s => ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C s))
      (realOf_recv_wire_commit (sim := sim) (sim' := sim') (track := track) (tr' := track)
        hInv hr (by simp [hph]) hDstGe val nextR op' andSlots' τ hSimFrame hSlotNeU hOpEq hAndEq
        (fun _ _ _ => rfl) (SlotTrack.RecvWireSame.refl _)
        (fun w _ => ⟨fun _ => congrFun hZ_self w, fun _ => hWire_self w⟩)
        (by
          rw [hCircSlot, effScratchBit_circWireSlot C (cap κ) (otCap κ) κ sim' ideal track τ
            sender (by omega)]
          exact hWire_self (majWidth κ + g))
        (by
          simp only [realRecvPhase, hr, ↓reduceIte,
            show sim'.simRecv sender otId = next by simp [sim', ComOTSimState.setRecv], next, nextR]
          have hDEq : { rd with wireVals := Function.update rd.wireVals gate.dst val } =
              realRecvData C (cap κ) κ sender otId sim' ideal (track sender otId)
                (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true
                (majWidth κ + (g + 1)) := by
            rw [hDstEq, show majWidth κ + (g + 1) = (majWidth κ + g) + 1 by omega]
            exact realRecvData_wireVals_succ (fun _ => rfl) (hY_eq sender otId) rfl
              (fun w _ => hWire_self w) (hWire_self (majWidth κ + g))
          by_cases hlt : g + 1 < circ.gates.length
          · simp only [hlt, ↓reduceIte, hDEq]
          · have hTot : (majCircuit κ).gates.length = g + 1 := by
              change circ.gates.length = g + 1
              omega
            simp only [hlt, ↓reduceIte, hTot, hDEq]))
  have hStep1 := realHCom_stepInput_commit_nonUser hInv hr hDstLt hDstGe hDstNone val τ
  dsimp only [dstSlot, real, circ] at hStep1 hPh hGet
  simp only [handleRecvStep, hPh, hGet, hValEq, ProbOracleComp.runWith_bind,
    realSubOracle_qHCom hr, hStep1, PMF.pure_bind]
  cases hgt : gate with
  | xor dst srcs const =>
    have hDstX : dst = majWidth κ + g := (congrArg MajGate.dst hgt.symm).trans hDstEq
    have hDstSlotEq : majWireSlot (cap κ) κ otId dst = dstSlot :=
      congrArg (fun x => majWireSlot (cap κ) κ otId x.dst) hgt.symm
    let lx := circXorList (cap κ) κ otId dst srcs
    have hSrcsLt (x : ℕ) (hx : x ∈ srcs) : x < majWidth κ + g :=
      hWF2 x (by simp [hgt, MajGate.inputs, hx])
    have hAllC : b1.allCommitted lx = true := by
      unfold HComState.allCommitted lx circXorList
      simp only [List.all_cons, List.all_map, Bool.and_eq_true, List.all_eq_true, hDstSlotEq]
      exact ⟨by simp [b1], fun x hx => by simp [hInputBit x (hSrcsLt x hx)]⟩
    have hXorX : xorBits b1.bits lx = const := by
      rw [xorBits_circXorList (by simp [b1, val, dstSlot, hDstEq, hDstX])
        (fun x hx => hInputBit x (hSrcsLt x hx))]
      rw [hgt] at hHold
      dsimp only [gateHolds, MajGate.dst, evalMajGate] at hHold
      rw [hHold]
      cases srcs.foldl _ false <;> cases const <;> rfl
    dsimp only [lx, b1, real, r, dstSlot] at hAllC hXorX
    simp only [ProbOracleComp.runWith_bind, realSubOracle_qHCom hr, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepSender, Function.update_self, Function.update_idem,
      PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
    rw [← hgt]
    simp only [hAllC, ↓reduceIte, hXorX]
    exact hFinish (Function.update b1.opened lx (some const)) real.hcom.andSlots
      (by
        dsimp only [b1, real]
        rw [realBank_opened_update_nonUser hr τ
          (by simp [lx, circXorList, hDstSlotEq, dstSlot, hDstGe]) const]
        simp [realOf, realBank, r, hr, sim', s2, s1, hgt, lx, ComOTSimState.setRecv,
          ComOTSimState.openSlot, ComOTSimState.commitSlot, ComOTSimState.setBank])
      (funext fun _ => funext fun _ => by
        dsimp only [real, realOf, sim', s2, s1]
        rw [hgt]
        rfl)
  | and dst a b =>
    have haLt : a < majWidth κ + g := hWF2 a (by simp [hgt, MajGate.inputs])
    have hbLt : b < majWidth κ + g := hWF2 b (by simp [hgt, MajGate.inputs])
    have hAndHolds : (⟨⟨Function.update real.hcom.hcom.bank r b1⟩,
        real.hcom.andSlots⟩ : HComAndState).andHolds r
        (majWireSlot (cap κ) κ otId a) (majWireSlot (cap κ) κ otId b) dstSlot = true := by
      unfold HComAndState.andHolds bitsAndHolds
      simp only [Function.update_self, hInputBit a haLt, hInputBit b hbLt,
        show b1.bits dstSlot = some val by simp [b1]]
      have hDstA : dst = majWidth κ + g := (congrArg MajGate.dst hgt.symm).trans hDstEq
      rw [hgt] at hHold
      simpa [val, ← hDstA, gateHolds, MajGate.dst, evalMajGate] using hHold
    have hSlotAndEq : real.hcom.andSlots r dstSlot = s1.simHCom.andSlots r dstSlot := by
      simp [real, realOf, dstSlot, hDstGe, s1, ComOTSimState.commitSlot, ComOTSimState.setBank]
    dsimp only [b1, real, r, dstSlot] at hSlotAndEq hAndHolds
    simp only [ProbOracleComp.runWith_bind, realSubOracle_qHCom hr, HComAndState.stepInput,
      PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
    rw [← hgt]
    simp only [hAndHolds, Bool.and_true, hSlotAndEq, decide_eq_true_eq]
    have hOpAnd : b1.opened =
        ((realOf C (cap κ) (otCap κ) κ sim' ideal track τ).hcom.hcom.bank r).opened := by
      dsimp only [b1, real, realOf, sim', s2]
      rw [hgt]
      split_ifs <;> simp [realBank, r, hr, s1, ComOTSimState.setRecv, ComOTSimState.commitSlot,
        ComOTSimState.setBank, HComAndState.setAnd]
    by_cases hIdle : s1.simHCom.andSlots (1 - sender) (majWireSlot (cap κ) κ otId gate.dst) = .idle
    · simp only [hIdle, ↓reduceIte, HComAndState.setAnd]
      exact hFinish b1.opened _ hOpAnd (funext fun p => funext fun idD => by
        dsimp only [real, realOf, sim', s2]
        rw [hgt]
        simp only [show s1.simHCom.andSlots r dstSlot = .idle from hIdle, ↓reduceIte,
          HComAndState.setAnd]
        by_cases hEq : p = r ∧ idD = dstSlot
        · obtain ⟨rfl, rfl⟩ := hEq
          have hGe' : ¬majWireSlot (cap κ) κ otId (MajGate.and dst a b).dst < cap κ := by
            simpa only [dstSlot, hgt] using hDstGe
          simp [r, dstSlot, hgt, hGe', ComOTSimState.setRecv]
        · have hne : p ≠ 1 - sender ∨
              idD ≠ majWireSlot (cap κ) κ otId (MajGate.and dst a b).dst := by
            simpa only [r, dstSlot, hgt] using not_and_or.mp hEq
          simp [update₂_of_ne _ _ p _ idD _ hne, update₂_of_ne _ _ p _ idD _ (not_and_or.mp hEq),
            ComOTSimState.setRecv, s1, ComOTSimState.commitSlot, ComOTSimState.setBank])
    · simp only [hIdle, ↓reduceIte]
      exact hFinish b1.opened real.hcom.andSlots hOpAnd (funext fun p => funext fun idD => by
        dsimp only [real, realOf, sim', s2]
        rw [hgt]
        simp only [show s1.simHCom.andSlots r dstSlot ≠ .idle from hIdle, ↓reduceIte]
        simp [ComOTSimState.setRecv, s1, ComOTSimState.commitSlot, ComOTSimState.setBank])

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
  have hUGe : ¬(uSlot (cap κ) κ otId < cap κ) := by
    unfold uSlot otBase
    omega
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
  let stepState : Bool → FullTape (otCap κ) κ → RealFlatState := fun dBit τ =>
    let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
    let newPh := RecvOTPhase.stage6Finish (realRecvData C (cap κ) κ sender otId sim ideal
      (track sender otId) (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true
      (majWidth κ + (majCircuit κ).gates.length))
    let newBank := { real.hcom.hcom.bank r with
      opened := fun l => if l.all (· < cap κ) then (ideal.hcomAnd.hcom.bank r).opened l
        else ((simOf dBit).simHCom.hcom.bank r).opened l }
    { real with
      hyb := real.hyb.setRecv sender otId newPh
      hcom := { real.hcom with
        hcom := { bank := Function.update real.hcom.hcom.bank r newBank } } }
  have hStep : ∀ τ : FullTape (otCap κ) κ,
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleRecvStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map (fun ((rOut, hyb'), (hcom', fot')) =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
      PMF.pure ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C (stepState (L.get τ ^^ cBit) τ)) := by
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
      hAllC, ↓reduceIte, hXor, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
    refine congrArg (PMF.pure ∘ fun s => (_, packReal cap otCap κ C s)) ?_
    dsimp only [stepState]
    rw [RealFlatState.mk.injEq]
    refine ⟨rfl, ?_, rfl⟩
    rw [HComAndState.mk.injEq]
    refine ⟨?_, rfl⟩
    rw [HCom2State.mk.injEq]
    funext p
    by_cases hpr : p = r
    · subst hpr
      simp only [real, r, Function.update_self, HComState.mk.injEq, true_and, and_true]
      have hOp := realBank_opened_update_nonUser (C := C) (cap := cap) (otCap := otCap) (κ := κ)
        (sim := sim) (ideal := ideal) (track := track) hr τ hLdNU (L.get τ ^^ cBit)
      dsimp only [ld] at hOp ⊢
      rw [hOp]
      simp [simOf, ld, r, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank]
    · simp [real, r, Function.update_of_ne (show p ≠ 1 - sender from hpr)]
  have hMain : ∀ (dBit : Bool) (τ : FullTape (otCap κ) κ),
      realOf C (cap κ) (otCap κ) κ (simOf dBit) ideal (trOf dBit) τ =
        stepState dBit (L.set τ (dBit ^^ cBit)) := by
    intro dBit τ
    let τ₂ := L.set τ (dBit ^^ cBit)
    have hTapeNe : ∀ s' ot', s' ≠ sender ∨ ot' ≠ otId → getSlotTape τ₂ s' ot' =
        getSlotTape τ s' ot' := fun _ _ hne => by
      dsimp only [τ₂, L, lensU]
      exact getSlotTape_update_of_ne τ hne _
    have hEffU : ∀ s' ot',
        effU s' ot' ideal (trOf dBit s' ot') (getSlotTape τ s' ot') =
          effU s' ot' ideal (track s' ot') (getSlotTape τ₂ s' ot') := fun s' ot' => by
      by_cases hso : s' = sender ∧ ot' = otId
      · rcases hso with ⟨rfl, rfl⟩
        simp [effU, trOf, MidTrack.set_self, hD0, τ₂, L, lensU, getSlotTape, hot,
          updateSlotTape_self, cBit]
      · dsimp only [trOf]
        rw [hTapeNe s' ot' (not_and_or.mp hso),
          MidTrack.set_ne track sender s' otId ot' _ (not_and_or.mp hso)]
    have hOther : ∀ s' ot',
        (getSlotTape τ s' ot').a = (getSlotTape τ₂ s' ot').a ∧
        (getSlotTape τ s' ot').cS = (getSlotTape τ₂ s' ot').cS := fun s' ot' => by
      by_cases hso : s' = sender ∧ ot' = otId
      · rcases hso with ⟨rfl, rfl⟩
        simp [τ₂, L, lensU, getSlotTape, hot, updateSlotTape_self]
      · rw [hTapeNe s' ot' (not_and_or.mp hso)]
        exact ⟨rfl, rfl⟩
    have hEffB : ∀ s' ot' r',
        effB C κ s' ot' ideal (trOf dBit s' ot') (getSlotTape τ s' ot') r' =
          effB C κ s' ot' ideal (track s' ot') (getSlotTape τ₂ s' ot') r' := fun s' ot' r' => by
      unfold effB
      dsimp only
      rw [hEffU s' ot']
      by_cases hso : s' = sender ∧ ot' = otId
      · rcases hso with ⟨rfl, rfl⟩
        simp [trOf, MidTrack.set_self, τ₂, L, lensU, getSlotTape, hot, updateSlotTape_self]
      · rw [hTapeNe s' ot' (not_and_or.mp hso)]
        simp only [trOf, MidTrack.set_ne track sender s' otId ot' _ (not_and_or.mp hso)]
    have hSimBits : ∀ q, ((simOf dBit).simHCom.hcom.bank q).bits =
        (sim.simHCom.hcom.bank q).bits := fun q => by
      by_cases hqr : q = r <;> simp [simOf, ComOTSimState.setRecv, ComOTSimState.openSlot,
        ComOTSimState.setBank, hqr]
    have hEffY : ∀ s' ot' r',
        effY C (cap κ) κ s' ot' (simOf dBit) ideal (trOf dBit s' ot') (getSlotTape τ s' ot') r' =
          effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ₂ s' ot') r' :=
      fun s' ot' r' => effY_congr_recv_open (sim' := simOf dBit) (sim := sim) rfl
        (hSimBits (1 - s'))
        (by
          by_cases hso : s' = sender ∧ ot' = otId
          · rcases hso with ⟨rfl, rfl⟩
            simp [trOf, MidTrack.set_self]
          · rw [show trOf dBit s' ot' = track s' ot' from MidTrack.set_ne track sender s' otId ot' _
              (not_and_or.mp hso)]
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (hOther s' ot').1 (fun _ _ _ => rfl) r' (hEffB s' ot' r')
    have hEffZ : ∀ s' ot',
        effZ C (cap κ) κ s' ot' (simOf dBit) ideal (trOf dBit s' ot') (getSlotTape τ s' ot') =
          effZ C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ₂ s' ot') := fun s' ot' =>
      effZ_congr_recv_open (hEffU s' ot')
        (by
          by_cases hso : s' = sender ∧ ot' = otId
          · rcases hso with ⟨rfl, rfl⟩
            simp [trOf, MidTrack.set_self]
          · rw [show trOf dBit s' ot' = track s' ot' from MidTrack.set_ne track sender s' otId ot' _
              (not_and_or.mp hso)]
            exact ⟨rfl, rfl, rfl⟩)
        (hEffY s' ot')
    have hPhEq : realRecvPhase C (cap κ) κ sender otId (simOf dBit) ideal
        (trOf dBit sender otId) (getSlotTape τ sender otId) =
        RecvOTPhase.stage6Finish (realRecvData C (cap κ) κ sender otId sim ideal
          (track sender otId) (getSlotTape τ₂ sender otId) d (numRots κ) (numRots κ) true
          (majWidth κ + (majCircuit κ).gates.length)) := by
      unfold realRecvPhase realRecvData effWire
      simp only [hr, ↓reduceIte,
        show (simOf dBit).simRecv sender otId = .stage6Finish { d with dBit := dBit } by
          simp [simOf, ComOTSimState.setRecv]]
      congr 1
      congr 1
      · funext r'
        split_ifs <;> [exact hEffB ..; rfl]
      · funext r'
        split_ifs <;> [exact hEffY ..; rfl]
      · exact hEffU sender otId
      · funext w
        split_ifs <;> [rw [hEffZ sender otId]; rfl]
    dsimp only [stepState]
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
      (by simp [trOf, MidTrack.set_self]) τ τ₂ hEffB hEffU hEffZ hOther
  calc (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind _
      = (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
          ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C (stepState (L.get τ ^^ cBit) τ)) := by
        rw [← PMF.bind_pure_comp]
        exact congrArg (PMF.bind _ ·) (funext fun τ => hStep τ)
    _ = unifBool.eval.bind fun dBit =>
          (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
            ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
              packReal cap otCap κ C (stepState dBit (L.set τ (dBit ^^ cBit)))) :=
        L.uniform_bind_xor_set (fun _ => cBit) (fun _ _ => rfl) fun dBit τ =>
          ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C (stepState dBit τ))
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
